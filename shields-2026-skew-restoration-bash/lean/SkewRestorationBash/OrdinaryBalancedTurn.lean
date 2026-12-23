/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedEnergy

/-!
# The physical half-turn in the ordinary balanced energy

The original proper flags turn in the padded ambient interval. The reflected
local inverse uses the cap-product turn of the two genuine own gauges, as in
`eq:two-cap-energy-EBC` and `rs:balanced-calibration`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

variable {w N a : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField
local notation "Hraw" => Shields.toeplitzLower physicalLetters (w + 1)

private theorem balanced_frame_turn_smul (g h : (PowerSeries CohField)ˣ)
    (a : CohField) (A : Mat) :
    ordinaryCapFrameTurn g h (a • A) = a • ordinaryCapFrameTurn g h A := by
  have he : ordinaryCapTurn (a • A) = a • ordinaryCapTurn A := rfl
  simp only [ordinaryCapFrameTurn, he, mul_smul_comm, smul_mul_assoc]

private theorem balanced_turn_pole_tensor (g h : (PowerSeries CohField)ˣ) :
    let ρ := coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))
    let U := Matrix.vecMulVec (Pi.single 0 1 : Seat → CohField) ρ
    ordinaryCapFrameTurn g h U = U := by
  intro ρ U
  let E : Seat → CohField := Pi.single 0 1
  let L : Seat → CohField := Pi.single (Fin.last w) 1
  let p : PowerSeries CohField := ↑(h * g)
  let G := capSeriesGauge w (h * g)
  have hp : ((g : PowerSeries CohField) * (h : PowerSeries CohField)) = p := by
    dsimp only [p, Units.val_mul]
    exact mul_comm _ _
  have hcol : (G : Mat) *ᵥ E = coframeColumn w p := by
    change Shields.toeplitzLower (fun k => (PowerSeries.coeff k) p) (w + 1) *ᵥ E = _
    exact toeplitz_lower_mulVec_first _ w
  have hrow : L ᵥ* (G : Mat) = ρ := by
    rw [show L = Pi.single (Fin.last w) 1 from rfl, Matrix.single_one_vecMul]
    funext j
    change Shields.toeplitzLower (fun k => (PowerSeries.coeff k) p) (w + 1) (Fin.last w) j =
      (PowerSeries.coeff j.rev.val) ((g : PowerSeries CohField) * (h : PowerSeries CohField))
    rw [hp, Shields.toeplitzLower_apply, Fin.val_last,
      ite_eq_left (Nat.lt_succ_iff.mp j.isLt)]
    simp only [Fin.val_rev]
    exact congrArg (fun t => PowerSeries.coeff t p) (by omega)
  have ht : ordinaryCapTurn U = Matrix.vecMulVec (coframeColumn w p) L := by
    apply Matrix.ext
    intro i j
    change E j.rev * ρ i.rev = (coframeColumn w p) i * L j
    have hE : E j.rev = L j := by
      by_cases hj : j = Fin.last w
      · rw [hj]
        simp [E, L]
      · have hj' : j.rev ≠ 0 := by
          intro h
          apply hj
          simpa only [Fin.rev_rev, Fin.rev_zero] using congrArg Fin.rev h
        simp [E, L, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj']
    rw [hE, show ρ i.rev = (coframeColumn w p) i from by simp [ρ, coframeRow, hp], mul_comm]
  change (↑G⁻¹ : Mat) * ordinaryCapTurn U * (G : Mat) = _
  rw [ht, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← hcol, Matrix.mulVec_mulVec,
    Units.inv_mul, Matrix.one_mulVec, hrow]

/-- The actual cap-product turn preserves the live correction. A reflected window
with the same balanced bit therefore gives the negative reflected defect. -/
theorem balanced_reflect_native_defect (g h : (PowerSeries CohField)ˣ)
    (χ bit : CohField) (P Q Z Zo X Y : Mat) :
    let ψ := ordinaryCapFrameTurn g h
    let ρ := coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField))
    let U := χ⁻¹ • Matrix.vecMulVec (Pi.single 0 1 : Seat → CohField) ρ
    P = Z + X - bit • U → Q = Zo - Y - bit • U → P = ψ Q → ψ Zo = Z → X = -ψ Y := by
  intro ψ ρ U hP hQ hPQ hZ
  have hU : ψ U = U := by
    change ordinaryCapFrameTurn g h (χ⁻¹ • Matrix.vecMulVec (Pi.single 0 1) ρ) = _
    rw [balanced_frame_turn_smul, balanced_turn_pole_tensor]
  calc
    _ = P - Z + bit • U := by rw [hP]; abel
    _ = _ := by
      rw [hPQ, hQ]
      dsimp only [ψ] at hZ hU ⊢
      rw [balanced_frame_turn_sub, balanced_frame_turn_sub, balanced_frame_turn_smul, hZ, hU]
      abel


private theorem balanced_turn_toeplitz (f : ℕ → CohField) :
    ordinaryCapTurn (Shields.toeplitzLower f (w + 1)) = Shields.toeplitzLower f (w + 1) := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower f (w + 1) j.rev i.rev = Shields.toeplitzLower f (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hj := j.isLt
  have hi := i.isLt
  have ho : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have hs : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  simp only [ho, hs]

private theorem balanced_turn_embedded {I J : Type*} [Fintype I] [Fintype J]
    (r : I ↪ Seat) (c : J ↪ Seat) (B : Matrix J I CohField) :
    ordinaryCapTurn (embeddedNegativeInverse r c B) =
      embeddedNegativeInverse (c.trans Fin.revPerm.toEmbedding) (r.trans Fin.revPerm.toEmbedding)
        B.transpose := by
  let R := (1 : Mat).submatrix r id
  let C := (1 : Mat).submatrix c id
  let R' := (1 : Mat).submatrix (r.trans Fin.revPerm.toEmbedding) id
  let C' := (1 : Mat).submatrix (c.trans Fin.revPerm.toEmbedding) id
  change (-(C.transpose * B * R)).transpose.submatrix Fin.revPerm Fin.revPerm =
    -(R'.transpose * B.transpose * C')
  rw [Matrix.transpose_neg, Matrix.submatrix_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  change -((R.transpose * (B.transpose * C)).submatrix Fin.revPerm Fin.revPerm) = _
  have houter : (R.transpose * (B.transpose * C)).submatrix Fin.revPerm Fin.revPerm =
      R.transpose.submatrix Fin.revPerm id * (B.transpose * C).submatrix id Fin.revPerm :=
    (Matrix.submatrix_mul R.transpose (B.transpose * C) Fin.revPerm id Fin.revPerm
      Function.bijective_id).symm
  have hinner : (B.transpose * C).submatrix id Fin.revPerm =
      B.transpose * C.submatrix id Fin.revPerm :=
    (Matrix.submatrix_mul B.transpose C id id Fin.revPerm Function.bijective_id).symm
  rw [houter, hinner]
  have hr : R.transpose.submatrix Fin.revPerm id = R'.transpose := by
    apply Matrix.ext
    intro i j
    change (1 : Mat) (r j) i.rev = (1 : Mat) (r j).rev i
    have he : r j = i.rev ↔ (r j).rev = i := by
      constructor
      · intro h; rw [h, Fin.rev_rev]
      · intro h; rw [← h, Fin.rev_rev]
    simp only [Matrix.one_apply, he]
  have hc : C.submatrix id Fin.revPerm = C' := by
    apply Matrix.ext
    intro i j
    change (1 : Mat) (c i) j.rev = (1 : Mat) (c i).rev j
    have he : c i = j.rev ↔ (c i).rev = j := by
      constructor
      · intro h; rw [h, Fin.rev_rev]
      · intro h; rw [← h, Fin.rev_rev]
    simp only [Matrix.one_apply, he]
  rw [hr, hc]
  change -(R'.transpose * (B.transpose * C')) = _
  exact congrArg (fun Q : Mat => -Q) (Matrix.mul_assoc R'.transpose B.transpose C').symm

/-- The actual half-turn of the padded physical inverse follows from turning the
two literal proper flag lists, including their separate absences at both ends. -/
theorem balanced_whole_raw_reflection_of_flags (A B : PhysicalCoframeCap w)
    (hr : Set.range B.rowEmbedding = Set.range (A.colEmbedding.trans Fin.revPerm.toEmbedding))
    (hc : Set.range B.colEmbedding = Set.range (A.rowEmbedding.trans Fin.revPerm.toEmbedding)) :
    ordinaryCapTurn A.negativeInverse = B.negativeInverse := by
  let r := A.colEmbedding.trans Fin.revPerm.toEmbedding
  let c := A.rowEmbedding.trans Fin.revPerm.toEmbedding
  have hRaw : (Hraw : Mat).submatrix r c =
      ((Hraw : Mat).submatrix A.rowEmbedding A.colEmbedding).transpose := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun Q : Mat => Q (A.rowEmbedding j) (A.colEmbedding i))
      (balanced_turn_toeplitz physicalLetters)
  have hInv : (Hraw : Mat).submatrix r c * A.inverse.transpose = 1 := by
    have he : A.inverse * (Hraw : Mat).submatrix A.rowEmbedding A.colEmbedding = 1 :=
      A.inverse_mul_raw
    rw [hRaw, ← Matrix.transpose_mul, he, Matrix.transpose_one]
  change ordinaryCapTurn (embeddedNegativeInverse A.rowEmbedding A.colEmbedding A.inverse) =
    embeddedNegativeInverse B.rowEmbedding B.colEmbedding B.inverse
  rw [balanced_turn_embedded A.rowEmbedding A.colEmbedding A.inverse]
  exact (embedded_inverse_eq_of_flag_ranges B.rowEmbedding B.colEmbedding r c Hraw B.inverse
    A.inverse.transpose B.inverse_mul_raw hInv hr hc).symm

open SkewGluing in
/-- The proper flags of the original rotated profile are exactly the reflected
opposite flags on the true padded ambient interval. -/
theorem balanced_padded_raw_reflection {n k : ℕ} (P : Profile k)
    (h : P.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ordinaryCapTurn (paddedWholeCoframeCap P h).negativeInverse =
      (paddedWholeCoframeCap P.rotate ((profile_rotate_top P).trans h)).negativeInverse := by
  let hr := (profile_rotate_top P).trans h
  let A := paddedWholeCoframeCap P h
  let B := paddedWholeCoframeCap P.rotate hr
  let r : Fin k ↪ Fin (n + 1 + 1) := (wholeProperRows P h).trans Fin.castSuccEmb
  let c : Fin k ↪ Fin (n + 1 + 1) := (wholeProperCols P h).trans Fin.castSuccEmb
  let r' : Fin k ↪ Fin (n + 1 + 1) := (wholeProperRows P.rotate hr).trans Fin.castSuccEmb
  let c' : Fin k ↪ Fin (n + 1 + 1) := (wholeProperCols P.rotate hr).trans Fin.castSuccEmb
  have hR : Set.range A.rowEmbedding = Set.range r := by
    dsimp only [A, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).1
  have hC : Set.range A.colEmbedding = Set.range c := by
    dsimp only [A, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).2.1
  have hR' : Set.range B.rowEmbedding = Set.range r' := by
    dsimp only [B, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).1
  have hC' : Set.range B.colEmbedding = Set.range c' := by
    dsimp only [B, paddedWholeCoframeCap]
    exact (physical_coframe_cap_of_embeddings_preserves _ _ _ _ _ _ _).2.1
  have eR (i : Fin k) : r' i = (c i.rev).rev := by
    apply Fin.ext
    have hi : ((r' i).val : ℤ) = P.xi 0 - wholeProperColFlags P i.rev := by
      change ((wholeProperRows P.rotate hr i).val : ℤ) = _
      have hm := whole_proper_row_int P.rotate hr i
      simpa only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply, P.xi_rotate,
        Fin.rev_succ] using hm
    have hj : ((c i.rev).val : ℤ) = wholeProperColFlags P i.rev := whole_proper_col_int P h _
    have hj' := (c i.rev).isLt
    rw [h, ← hj] at hi
    rw [Fin.val_rev]
    omega
  have eC (i : Fin k) : c' i = (r i.rev).rev := by
    apply Fin.ext
    have hi : ((c' i).val : ℤ) = P.xi 0 - wholeProperRowFlags P i.rev := by
      change ((wholeProperCols P.rotate hr i).val : ℤ) = _
      have hm := whole_proper_col_int P.rotate hr i
      simpa only [wholeProperRowFlags, wholeProperColFlags, Function.comp_apply, P.zeta_rotate,
        Fin.rev_castSucc] using hm
    have hj : ((r i.rev).val : ℤ) = wholeProperRowFlags P i.rev := whole_proper_row_int P h _
    have hj' := (r i.rev).isLt
    rw [h, ← hj] at hi
    rw [Fin.val_rev]
    omega
  have hflags {I : Type} (p : I ↪ Fin (n + 1 + 1))
      (x y : Fin k ↪ Fin (n + 1 + 1)) (e : ∀ i, y i = (x i.rev).rev)
      (hxy : Set.range p = Set.range x) :
      Set.range y = Set.range (p.trans Fin.revPerm.toEmbedding) := by
    ext i
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨l, hl⟩ : x j.rev ∈ Set.range p := hxy.symm ▸ Set.mem_range_self _
      exact ⟨l, by change (p l).rev = y j; rw [hl, e]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨l, hl⟩ : p j ∈ Set.range x := hxy ▸ Set.mem_range_self _
      exact ⟨l.rev, by change y l.rev = (p j).rev; rw [e, Fin.rev_rev, hl]⟩
  calc
    _ = B.negativeInverse := balanced_whole_raw_reflection_of_flags A B
      (hR'.trans (hflags A.colEmbedding c r' eR hC))
      (hC'.trans (hflags A.rowEmbedding r c' eC hR))

/-- Restriction and the physical half-turn commute on reflected windows, including
the first and the true last band. The extra coordinate is not removed. -/
theorem balanced_window_turn {N a b : ℕ} (Q : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField)
    (hA : a + (w + 1) ≤ N + 1) (hB : b + (w + 1) ≤ N + 1)
    (h : a + b + w = N) :
    (ordinaryCapTurn Q).submatrix (strideWindow hB) (strideWindow hB) =
      ordinaryCapTurn (Q.submatrix (strideWindow hA) (strideWindow hA)) := by
  apply Matrix.ext
  intro i j
  have he (k : Seat) : (strideWindow hB k).rev = strideWindow hA k.rev := by
    apply Fin.ext
    change (strideWindow hB k).rev.val = a + k.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    change N + 1 - (b + k.val + 1) = a + (w + 1 - (k.val + 1))
    have hk := k.isLt
    omega
  change Q (strideWindow hB j).rev (strideWindow hB i).rev =
    Q (strideWindow hA j.rev) (strideWindow hA i.rev)
  rw [he, he]

private theorem balanced_window_own_gauge (B : PhysicalCoframeCap N) (h : a + (w + 1) ≤ N + 1)
    (g : (PowerSeries CohField)ˣ) (hc : ∀ i ≤ w, B.coefficients i = (PowerSeries.coeff i) g)
    (hL : ordinarySeatCut B.negativeInverse a)
    (hR : ordinarySeatCut B.negativeInverse (a + (w + 1))) :
    B.normalized.submatrix (strideWindow h) (strideWindow h) =
      normalizedInverse (capSeriesGauge w g)
        (B.negativeInverse.submatrix (strideWindow h) (strideWindow h)) := by
  have h0 : B.coefficients 0 = 1 :=
    embedded_creation_coefficient_zero B.rowEmbedding B.colEmbedding B.inverse
      B.colEmbedding_ne_zero
  have hg : toeplitzGaugeUnit (w + 1) h0 = capSeriesGauge w g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower B.coefficients (w + 1) i j =
      Shields.toeplitzLower (fun k => (PowerSeries.coeff k) g) (w + 1) i j
    have hik : i.val - j.val ≤ w := (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
    simp only [Shields.toeplitzLower_apply, hc _ hik]
  change (normalizedInverse (toeplitzGaugeUnit (N + 1) h0) B.negativeInverse).submatrix
      (strideWindow h) (strideWindow h) = _
  rw [ordinary_normalized_window B.negativeInverse h B.coefficients h0 hL hR, hg]

/-- The two reflected physical window reads use the two true own gauges and
the cap-product turn. The terminal window is retained in the same inclusive space. -/
theorem balanced_reflected_physical_window {b : ℕ} (A B : PhysicalCoframeCap N)
    (hA : a + (w + 1) ≤ N + 1) (hB : b + (w + 1) ≤ N + 1) (hab : a + b + w = N)
    (r : Set.range B.rowEmbedding = Set.range (A.colEmbedding.trans Fin.revPerm.toEmbedding))
    (c : Set.range B.colEmbedding = Set.range (A.rowEmbedding.trans Fin.revPerm.toEmbedding))
    (g h : (PowerSeries CohField)ˣ)
    (hg : ∀ i ≤ w, A.coefficients i = (PowerSeries.coeff i) g)
    (hh : ∀ i ≤ w, B.coefficients i = (PowerSeries.coeff i) h)
    (al : ordinarySeatCut A.negativeInverse a)
    (ar : ordinarySeatCut A.negativeInverse (a + (w + 1)))
    (bl : ordinarySeatCut B.negativeInverse b)
    (br : ordinarySeatCut B.negativeInverse (b + (w + 1))) :
    ordinaryCapFrameTurn h g (A.normalized.submatrix (strideWindow hA) (strideWindow hA)) =
      B.normalized.submatrix (strideWindow hB) (strideWindow hB) := by
  rw [balanced_window_own_gauge A hA g hg al ar, balanced_window_own_gauge B hB h hh bl br,
    ordinary_cap_frame_turn_normalized]
  rw [← balanced_window_turn A.negativeInverse hA hB hab,
    balanced_whole_raw_reflection_of_flags A B r c]

end SkewRestorationBash
