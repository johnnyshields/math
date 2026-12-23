/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/LivePoleInventory.lean (dependency closure of the cell admission)
import SkewRestorationClock.CommonCut
import SkewRestorationClock.InclusiveCapProduct
import SkewRestorationClock.PhysicalPoleTensor

/-!
# The live pole inventory of a reflected head pair

The normalized upper corner is the actual inverse
corner. A spanning head gives the negative reciprocal of its own monic Schur
complement; a missing boundary flag or a square cut gives zero. Clearing
the common pole before evaluation distinguishes the actual matching heads from
heads having another monic pole. No gauge is evaluated at a nonregular entry.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationClock

section Corners

variable {w : ℕ} {R K : Type*} [CommRing R] [Field K]
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- The physical series multiplier, viewed in the original coefficient field. -/
noncomputable def liveGauge (w : ℕ) (e : R →+* K) (g : (PowerSeries R)ˣ) :
    (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ :=
  Units.map e.mapMatrix.toMonoidHom (Units.map (powerSeriesToeplitz w).toMonoidHom g)

/-- The unit lower triangular conjugation fixes the actual upper extreme entry. -/
theorem normalized_live_corner (e : R →+* K) (g : (PowerSeries R)ˣ)
    (hg : PowerSeries.constantCoeff (g : PowerSeries R) = 1) (P : Mat K) :
    normalizedInverse (liveGauge w e g) P 0 (Fin.last w) = P 0 (Fin.last w) := by
  let A : Mat K := (powerSeriesToeplitz w (↑g⁻¹ : PowerSeries R)).map e
  let B : Mat K := (powerSeriesToeplitz w (g : PowerSeries R)).map e
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PowerSeries R) = 1 := by
    simpa only [map_mul, map_one, hg, mul_one] using
      congrArg (fun p : PowerSeries R => PowerSeries.constantCoeff p) (Units.inv_mul g)
  have ha (i : Fin (w + 1)) : A 0 i = if i = 0 then 1 else 0 := by
    change e (Shields.toeplitzLower (fun j => PowerSeries.coeff j (↑g⁻¹ : PowerSeries R))
      (w + 1) 0 i) = _
    by_cases h : i = 0
    · subst i
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hi]
    · have hn : ¬ i.val ≤ 0 := fun h' => h (Fin.ext (Nat.le_zero.mp h'))
      simp [h, hn]
  have hb (i : Fin (w + 1)) : B i (Fin.last w) = if i = Fin.last w then 1 else 0 := by
    change e (Shields.toeplitzLower (fun j => PowerSeries.coeff j (g : PowerSeries R))
      (w + 1) i (Fin.last w)) = _
    by_cases h : i = Fin.last w
    · subst i
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
    · have hn : ¬ w ≤ i.val := by
        intro hl
        exact h (Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega))
      simp [h, hn]
  change (A * P * B) 0 (Fin.last w) = _
  calc
    _ = (A * P) 0 (Fin.last w) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
      · simp [hb]
      · intro i _ hi'
        simp [hb, hi']
      · simp
    _ = _ := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
      · simp [ha]
      · intro i _ hi'
        simp [ha, hi']
      · simp

/-- An absent output or input flag makes the corresponding embedded inverse entry zero. -/
theorem embedded_entry_zero {S I C : Type*} [CommRing S] [Fintype I] [Fintype C]
    (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1)) (B : Matrix C I S)
    (i j : Fin (w + 1)) (h : i ∉ Set.range cols ∨ j ∉ Set.range rows) :
    embeddedNegativeInverse rows cols B i j = 0 := by
  change (-(((1 : Mat S).submatrix cols id).transpose * B *
    (1 : Mat S).submatrix rows id)) i j = 0
  rcases h with hi | hj
  · have he (c : C) : ((1 : Mat S).submatrix cols id).transpose i c = 0 :=
      Matrix.one_apply_ne (fun h => hi ⟨c, h⟩)
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, zero_mul, Finset.sum_const_zero, neg_zero]
  · have he (r : I) : ((1 : Mat S).submatrix rows id) r j = 0 :=
      Matrix.one_apply_ne (fun h => hj ⟨r, h⟩)
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, mul_zero, Finset.sum_const_zero, neg_zero]

/-- On retained flags, the embedded negative inverse reads the negative of the supplied inverse. -/
theorem embedded_entry_at_flags {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1)) (B : Matrix C I K) (c : C) (r : I) :
    embeddedNegativeInverse rows cols B (cols c) (rows r) = -B c r := by
  classical
  change (-(((1 : Mat K).submatrix cols id).transpose * B *
    (1 : Mat K).submatrix rows id)) (cols c) (rows r) = _
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · change -((1 : Mat K) (cols c) (cols c) * B c r *
        (1 : Mat K) (rows r) (rows r)) = -B c r
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one]
    · intro k _ hk
      have hn : cols k ≠ cols c := fun h => hk (cols.injective h)
      simp [hn]
    · simp
  · intro i _ hi
    have hn : rows i ≠ rows r := fun h => hi (rows.injective h)
    simp [hn]
  · simp

/-- A head lacking one spanning flag has no extreme corner, before or after normalization. -/
theorem absent_live_corner {I C : Type*} [Fintype I] [Fintype C]
    (e : R →+* K) (g : (PowerSeries R)ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries R) = 1)
    (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1)) (B : Matrix C I K)
    (h : 0 ∉ Set.range cols ∨ Fin.last w ∉ Set.range rows) :
    normalizedInverse (liveGauge w e g) (embeddedNegativeInverse rows cols B) 0 (Fin.last w) = 0 :=
  (normalized_live_corner e g hg _).trans (embedded_entry_zero rows cols B _ _ h)

/-- When both extreme flags survive but a true square cut separates them, the upper
crossing of the complete inverse is still zero. -/
theorem split_live_corner {I : Type*} [Fintype I] [DecidableEq I]
    (e : R →+* K) (g : (PowerSeries R)ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries R) = 1)
    (a : ℕ → K) (rows cols : I ↪ Fin (w + 1)) (L : ℕ) (hL : 0 < L) (hLw : L ≤ w)
    (hcut : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
    (hA : IsUnit ((Shields.toeplitzLower a (w + 1)).submatrix rows cols)) :
    normalizedInverse (liveGauge w e g) (embeddedNegativeInverse rows cols
      ((Shields.toeplitzLower a (w + 1)).submatrix rows cols)⁻¹) 0 (Fin.last w) = 0 := by
  let H := Shields.toeplitzLower a (w + 1)
  let A := H.submatrix rows cols
  rw [normalized_live_corner e g hg]
  by_cases hc : 0 ∈ Set.range cols
  · by_cases hr : Fin.last w ∈ Set.range rows
    · obtain ⟨c, hcz⟩ := hc
      obtain ⟨r, hrw⟩ := hr
      rw [← hcz, ← hrw, embedded_entry_at_flags]
      let aZ := SkewCoframeRigidity.Coframe.letterOf a
      have ha : cutRawMatrix aZ (fun i => (rows i).val) (fun i => (cols i).val) = A := by
        ext i j
        change SkewCoframeRigidity.Coframe.letterOf a (((rows i).val : ℤ) - (cols j).val) =
          Shields.toeplitzLower a (w + 1) (rows i) (cols j)
        rw [Shields.toeplitzLower_apply]
        by_cases h : (cols j).val ≤ (rows i).val
        · have hn : 0 ≤ ((rows i).val : ℤ) - (cols j).val := by omega
          have he : (((rows i).val : ℤ) - (cols j).val).toNat =
              (rows i).val - (cols j).val := by omega
          rw [SkewCoframeRigidity.Coframe.letterOf_of_nonneg a hn, he, ite_eq_left h]
        · have hn : ((rows i).val : ℤ) - (cols j).val < 0 := by omega
          rw [SkewCoframeRigidity.Coframe.letterOf_of_neg a hn, ite_eq_right h]
      have hregular : IsUnit (cutRawMatrix aZ (fun i => (rows i).val) (fun i => (cols i).val)) :=
        ha.symm ▸ hA
      have hinv := full_inverse_reindexed_at_cut aZ
        (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg a h)
        (fun i => (rows i).val) (fun i => (cols i).val) L hcut hregular
      dsimp only at hinv
      rw [ha] at hinv
      have hce : (rows c).val < L := (hcut c).mpr (by simpa only [hcz, Fin.val_zero] using hL)
      have hre : ¬ (rows r).val < L := by simp only [hrw, Fin.val_last, not_lt]; exact hLw
      have he := congrArg (fun M : Matrix _ _ K => M (Sum.inl ⟨c, hce⟩) (Sum.inr ⟨r, hre⟩)) hinv
      have hzero : A⁻¹ c r = 0 := he
      rw [hzero, neg_zero]
    · exact embedded_entry_zero rows cols _ _ _ (Or.inr hr)
  · exact embedded_entry_zero rows cols _ _ _ (Or.inl hc)

end Corners

section Affine

open Polynomial
variable {L K : Type*} [Field L] [Field K]

/-- All lower letters are kept fixed; only the actual top letter is the monic variable. -/
noncomputable def affineHeadRaw (w : ℕ) (a : ℕ → L) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) L[X] :=
  Shields.toeplitzLower (fun j => if j = w then X else C (a j)) (w + 1)

private theorem lower_toeplitz_map {w : ℕ} (a : ℕ → L) :
    (Shields.toeplitzLower a (w + 1)).map (C : L →+* L[X]) =
      Shields.toeplitzLower (fun j => C (a j)) (w + 1) := by
  ext i j
  by_cases h : j.val ≤ i.val <;> simp [h]

/-- The root of the actual bordered Schur complement, computed entirely from the
proper matrix and its two lower-raw boundary lists. -/
noncomputable def liveSchurRoot {w : ℕ} {I : Type*} [Fintype I]
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I L) : L :=
  let H := Shields.toeplitzLower a (w + 1)
  (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) ⬝ᵥ
    (B *ᵥ (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))))

/-- The actual proper inverse extends as a constant matrix in the top raw, and the
full Schur scalar is monic in that raw with root `liveSchurRoot`. -/
theorem affine_head_data {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    let H := affineHeadRaw w a
    let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
    let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
    H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B.map (C : L →+* L[X]) = 1 ∧
      anchorSchur (B.map (C : L →+* L[X])) b v (H (rows (Sum.inr ())) (cols (Sum.inr ()))) =
        X - C (liveSchurRoot a rows cols B) := by
  let H := affineHeadRaw w a
  let H₀ := Shields.toeplitzLower a (w + 1)
  let A := H₀.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  let b₀ := fun i => H₀ (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v₀ := fun j => H₀ (rows (Sum.inr ())) (cols (Sum.inl j))
  have hblock : H.submatrix rows cols = anchorBorder (A.map (C : L →+* L[X]))
      (C ∘ b₀) (C ∘ v₀) X := by
    have he := physical_anchor_replace_top_raw w (fun j => C (a j)) (X : L[X]) rows cols hr hc
    dsimp only at he
    rw [← lower_toeplitz_map (w := w) a] at he
    exact he
  have ha : H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) = A.map (C : L →+* L[X]) := by
    apply Matrix.ext
    intro i j
    exact congrArg
      (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) L[X] => M (Sum.inl i) (Sum.inl j)) hblock
  have hb : (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))) = C ∘ b₀ := by
    funext i
    exact congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) L[X] => M (Sum.inl i) (Sum.inr ())) hblock
  have hv : (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) = C ∘ v₀ := by
    funext j
    exact congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) L[X] => M (Sum.inr ()) (Sum.inl j)) hblock
  have hh : H (rows (Sum.inr ())) (cols (Sum.inr ())) = X :=
    congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) L[X] => M (Sum.inr ()) (Sum.inr ())) hblock
  have hbv : B.map (C : L →+* L[X]) *ᵥ (C ∘ b₀) = C ∘ (B *ᵥ b₀) := by
    funext j
    exact (RingHom.map_mulVec (C : L →+* L[X]) B b₀ j).symm
  constructor
  · change H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B.map (C : L →+* L[X]) = 1
    rw [ha]
    change (C : L →+* L[X]).mapMatrix A * (C : L →+* L[X]).mapMatrix B = 1
    rw [← map_mul, show A * B = 1 from hAB, map_one]
  · change anchorSchur (B.map (C : L →+* L[X]))
      (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ())))
      (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j)))
      (H (rows (Sum.inr ())) (cols (Sum.inr ()))) = X - C (liveSchurRoot a rows cols B)
    rw [anchorSchur, hb, hv, hh, hbv, ← RingHom.map_dotProduct]
    rfl

private theorem eval_monic_ne_zero (e : L[X] →+* K) (he : Function.Injective e) (β : L) :
    e (X - C β) ≠ 0 := by
  apply (map_ne_zero_iff e he).mpr
  intro h
  have h1 := congrArg (fun p : L[X] => p.coeff 1) h
  simp at h1

/-- The physical upper corner of a spanning head is exactly the negative reciprocal
of its own affine monic pole, including when the proper board is empty. -/
theorem spanning_live_corner {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e)
    (g : (PowerSeries L[X])ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L[X]) = 1)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    normalizedInverse (liveGauge w e g) (embeddedNegativeInverse rows cols
      (((affineHeadRaw w a).submatrix rows cols).map e)⁻¹) 0 (Fin.last w) =
        -(e (X - C (liveSchurRoot a rows cols B)))⁻¹ := by
  obtain ⟨hAB', hχ⟩ := affine_head_data a rows cols hr hc B hAB
  let H := affineHeadRaw w a
  let D := B.map (C : L →+* L[X])
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  let χ := anchorSchur D b v (H (rows (Sum.inr ())) (cols (Sum.inr ())))
  have heχ : e χ ≠ 0 := by rw [show χ = _ from hχ]; exact eval_monic_ne_zero e he _
  have hinv := embedded_negative_anchor_inverse e H rows cols D hAB' heχ
  have hemb : embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) D 0 (Fin.last w) = 0 := by
    apply embedded_entry_zero
    left
    rintro ⟨i, hi⟩
    have hn := cols.injective (hi.trans hc.symm)
    cases hn
  have hleft : placedAnchorOutput cols D b 0 = 1 := hc ▸ placed_anchor_output_boundary cols D b
  have hright : placedAnchorInput rows D v (Fin.last w) = 1 :=
    hr ▸ placed_anchor_input_boundary rows D v
  rw [normalized_live_corner e g hg]
  change embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹ 0 (Fin.last w) = _
  rw [hinv]
  change e (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) D 0 (Fin.last w)) -
    (e χ)⁻¹ * e (placedAnchorOutput cols D b 0 * placedAnchorInput rows D v (Fin.last w)) = _
  rw [hemb, hleft, hright, mul_one, map_zero, map_one, mul_one, zero_sub]
  exact congrArg (fun x : L[X] => -(e x)⁻¹) hχ

/-- A specialization kills the actual full bordered determinant exactly when it
kills that head's monic Schur scalar. -/
theorem affine_head_det_map_eq_zero_iff {S I : Type*} [Field S]
    [Fintype I] [DecidableEq I] {w : ℕ} (f : L[X] →+* S)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1) :
    f ((affineHeadRaw w a).submatrix rows cols).det = 0 ↔
      f (X - C (liveSchurRoot a rows cols B)) = 0 := by
  obtain ⟨hAB', hχ⟩ := affine_head_data a rows cols hr hc B hAB
  let H := affineHeadRaw w a
  let A := H.submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  let h := H (rows (Sum.inr ())) (cols (Sum.inr ()))
  have hb : H.submatrix rows cols = anchorBorder A b v h := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl
  change f (H.submatrix rows cols).det = 0 ↔ _
  rw [hb]
  exact (anchor_schur_vanish_iff_det f A (B.map (C : L →+* L[X])) b v h hAB').symm.trans
    (by rw [show anchorSchur (B.map (C : L →+* L[X])) b v h = _ from hχ])

/-- At an allocated same-pole spanning head the cleared *full* normalized matrix,
not only its corner, specializes to the signed tensor supplied to polarization. -/
theorem spanning_live_pole_tensor {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (g : (PowerSeries L[X])ˣ) (hg : PowerSeries.constantCoeff (g : PowerSeries L[X]) = 1)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (B : Matrix I I L)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl) * B = 1)
    (hroot : liveSchurRoot a rows cols B = α) :
    let H := affineHeadRaw w a
    let D := B.map (C : L →+* L[X])
    let r := windowSeries (placedAnchorOutput cols D (fun i =>
      H (rows (Sum.inl i)) (cols (Sum.inr ()))))
    let l := windowSeries (fun j => placedAnchorInput rows D (fun i =>
      H (rows (Sum.inr ())) (cols (Sum.inl i))) j.rev)
    let ρ := evalRingHom α
    ∃ (M : Matrix (Fin (w + 1)) (Fin (w + 1)) L[X]) (u v : PowerSeries L),
      M.map e = e (X - C α) • normalizedInverse (liveGauge w e g)
        (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹) ∧
      M.map ρ = -coframeTensor w u v ∧
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      u * v = PowerSeries.map ρ (r * l) := by
  let H := affineHeadRaw w a
  let ρ := evalRingHom α
  obtain ⟨hAB', hχ⟩ := affine_head_data a rows cols hr hc B hAB
  have hdet : e (H.submatrix rows cols).det ≠ 0 := by
    intro h
    exact eval_monic_ne_zero e he _
      ((affine_head_det_map_eq_zero_iff e a rows cols hr hc B hAB).mp h)
  have hres : ρ (H.submatrix rows cols).det = 0 := by
    apply (affine_head_det_map_eq_zero_iff ρ a rows cols hr hc B hAB).mpr
    change (X - C (liveSchurRoot a rows cols B)).eval α = 0
    simp [hroot]
  obtain ⟨M, hMe, hMρ, hu, hv, hp⟩ := physical_anchor_normalized_residue w e ρ H rows cols
    hr hc (B.map (C : L →+* L[X])) hAB' g hg hdet hres
  refine ⟨M, _, _, ?_, hMρ, hu, hv, hp⟩
  exact hMe.trans (congrArg (fun x : L[X] => e x • normalizedInverse (liveGauge w e g)
    (embeddedNegativeInverse rows cols ((H.submatrix rows cols).map e)⁻¹))
    (hχ.trans (congrArg (fun z => X - C z) hroot)))

end Affine

section Inventory

open Polynomial
variable {L K : Type*} [Field L] [CharZero L] [Field K]

/-- A head is observed at its own monic spanning pole, or has no spanning corner. -/
noncomputable def observedLiveCorner (e : L[X] →+* K) : Option L → K
  | none => 0
  | some β => -(e (X - C β))⁻¹

/-- The count of this physical pole, in a single head. -/
noncomputable def liveOccurrence (α : L) (β : Option L) : ℕ := by
  classical
  exact if β = some α then 1 else 0

/-- A regular fraction representing the upper corner after multiplication by the
selected monic pole. Both the fraction and its evaluation are certified. -/
def HasLiveCornerResidue (e : L[X] →+* K) (α : L) (z : K) (res : L) : Prop :=
  ∃ n d : L[X], d.eval α ≠ 0 ∧ e n = e d * (e (X - C α) * z) ∧
    n.eval α = d.eval α * res

/-- A matching spanning head contributes `-1`; a different pole or absent corner
contributes zero. -/
theorem residue_observed_live_corner (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (β : Option L) :
    HasLiveCornerResidue e α (observedLiveCorner e β) (-(liveOccurrence α β : L)) := by
  classical
  cases β with
  | none => exact ⟨0, 1, by simp, by simp [observedLiveCorner], by simp [liveOccurrence]⟩
  | some β =>
      by_cases h : β = α
      · subst β
        refine ⟨-1, 1, by simp, ?_, by simp [liveOccurrence]⟩
        simp only [map_neg, map_one, one_mul, observedLiveCorner, mul_neg]
        rw [mul_inv_cancel₀ (eval_monic_ne_zero e he α)]
      · refine ⟨-(X - C α), X - C β, ?_, ?_, ?_⟩
        · simpa using (sub_ne_zero.mpr (Ne.symm h) : α - β ≠ 0)
        · simp only [map_neg, observedLiveCorner, mul_neg]
          rw [mul_left_comm (e (X - C β)), mul_inv_cancel₀ (eval_monic_ne_zero e he β), mul_one]
        · simp [liveOccurrence, h]

omit [CharZero L] in
private theorem live_residue_add (e : L[X] →+* K) (α : L) {z₁ z₂ : K} {r₁ r₂ : L}
    (h₁ : HasLiveCornerResidue e α z₁ r₁) (h₂ : HasLiveCornerResidue e α z₂ r₂) :
    HasLiveCornerResidue e α (z₁ + z₂) (r₁ + r₂) := by
  obtain ⟨n₁, d₁, hd₁, hn₁, hr₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hn₂, hr₂⟩ := h₂
  refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hd₁ hd₂
  · simp only [map_add, map_mul, hn₁, hn₂]
    ring
  · simp only [eval_add, eval_mul, hr₁, hr₂]
    ring

omit [CharZero L] in
private theorem live_residue_unique (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    {z : K} {r₁ r₂ : L}
    (h₁ : HasLiveCornerResidue e α z r₁) (h₂ : HasLiveCornerResidue e α z r₂) : r₁ = r₂ := by
  obtain ⟨n₁, d₁, hd₁, hn₁, hr₁⟩ := h₁
  obtain ⟨n₂, d₂, hd₂, hn₂, hr₂⟩ := h₂
  have ht : n₁ * d₂ = n₂ * d₁ := he (by simp only [map_mul, hn₁, hn₂]; ring)
  have hh := congrArg (fun p : L[X] => p.eval α) ht
  simp only [eval_mul, hr₁, hr₂] at hh
  apply mul_left_cancel₀ (mul_ne_zero hd₁ hd₂)
  calc
    _ = (d₁.eval α * r₁) * d₂.eval α := by ring
    _ = (d₂.eval α * r₂) * d₁.eval α := hh
    _ = _ := by ring

/-- The four corner observations are produced by the physical spanning, absent or
split cases. The original complete paired sum then fixes the multiplicity of the
selected pole, independently of which actual reading owns it. -/
theorem paired_live_pole_inventory {w : ℕ} (e : L[X] →+* K) (he : Function.Injective e) (α : L)
    (F₁ F₂ H₁ H₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (f₁ f₂ h₁ h₂ : Option L)
    (hf₁ : F₁ 0 (Fin.last w) = observedLiveCorner e f₁)
    (hf₂ : F₂ 0 (Fin.last w) = observedLiveCorner e f₂)
    (hh₁ : H₁ 0 (Fin.last w) = observedLiveCorner e h₁)
    (hh₂ : H₂ 0 (Fin.last w) = observedLiveCorner e h₂) (hpair : F₁ + F₂ = H₁ + H₂) :
    liveOccurrence α h₁ + liveOccurrence α h₂ = liveOccurrence α f₁ + liveOccurrence α f₂ := by
  have hs := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) K => A 0 (Fin.last w)) hpair
  simp only [Matrix.add_apply, hf₁, hf₂, hh₁, hh₂] at hs
  have hf := live_residue_add e α (residue_observed_live_corner e he α f₁)
    (residue_observed_live_corner e he α f₂)
  have hh := live_residue_add e α (residue_observed_live_corner e he α h₁)
    (residue_observed_live_corner e he α h₂)
  rw [hs] at hf
  have hz := live_residue_unique e he α hh hf
  apply (Nat.cast_inj (R := L)).mp
  rw [Nat.cast_add, Nat.cast_add]
  exact neg_injective (by simpa only [neg_add] using hz)

omit [Field L] [CharZero L] in
/-- A single occurrence chooses exactly one of the two physical readings. -/
theorem live_pair_count_one_iff (α : L) (β γ : Option L) :
    liveOccurrence α β + liveOccurrence α γ = 1 ↔
      (β = some α ∧ γ ≠ some α) ∨ (β ≠ some α ∧ γ = some α) := by
  classical
  by_cases hβ : β = some α <;> by_cases hγ : γ = some α <;> simp [liveOccurrence, hβ, hγ]

omit [Field L] [CharZero L] in
/-- Two occurrences force the selected pole in both physical readings. -/
theorem live_pair_count_two_iff (α : L) (β γ : Option L) :
    liveOccurrence α β + liveOccurrence α γ = 2 ↔ β = some α ∧ γ = some α := by
  classical
  by_cases hβ : β = some α <;> by_cases hγ : γ = some α <;> simp [liveOccurrence, hβ, hγ]

end Inventory

section PhysicalField

open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters
  physicalCoframeLetters_zero)
open Polynomial

/-- Fixed unit and lower physical letters, before the fresh marked-width raw is adjoined. -/
noncomputable def livePhysicalLowerLetters (w : ℕ) (j : ℕ) : markedCapLowerField w :=
  markedCapLowerRaw w (j : ℤ)

/-- Evaluating `X` at the actual top physical letter gives the original complete
raw band, not a matrix with an independently changed corner. -/
theorem affine_head_raw_maps_to_physical (w : ℕ) :
    (affineHeadRaw w (livePhysicalLowerLetters w)).map (markedCapRawEval w) =
      Shields.toeplitzLower physicalCoframeLetters (w + 1) := by
  ext i j
  simp only [affineHeadRaw, Matrix.map_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [ite_eq_left hij]
    let k := i.val - j.val
    change markedCapRawEval w (if k = w then X else C (livePhysicalLowerLetters w k)) =
      physicalCoframeLetters k
    by_cases hkw : k = w
    · rw [ite_eq_left hkw, hkw]
      exact Polynomial.aeval_X _
    · rw [ite_eq_right hkw]
      change (Polynomial.aeval (R := markedCapLowerField w) (physicalCoframeLetters w))
        (C (livePhysicalLowerLetters w k)) = physicalCoframeLetters k
      rw [Polynomial.aeval_C]
      change (livePhysicalLowerLetters w k : PhysicalCoframeField) = physicalCoframeLetters k
      have hk : k < w := by
        have hi := i.isLt
        dsimp only [k] at hkw ⊢
        omega
      by_cases h0 : k = 0
      · simp [h0, livePhysicalLowerLetters, markedCapLowerRaw, physicalCoframeLetters_zero]
      · have hpos : 0 < k := Nat.pos_of_ne_zero h0
        have hlt : (k : ℤ) < w := by omega
        simp [livePhysicalLowerLetters, markedCapLowerRaw, hpos, hlt]
  · simp only [ite_eq_right hij, map_zero]

/-- The inventory extracted from the original normalized pair in the physical field. -/
theorem physical_live_pole_inventory {w : ℕ} (hw : 0 < w) (α : markedCapLowerField w)
    (F₁ F₂ H₁ H₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
    (f₁ f₂ h₁ h₂ : Option (markedCapLowerField w))
    (hf₁ : F₁ 0 (Fin.last w) = observedLiveCorner (markedCapRawEval w) f₁)
    (hf₂ : F₂ 0 (Fin.last w) = observedLiveCorner (markedCapRawEval w) f₂)
    (hh₁ : H₁ 0 (Fin.last w) = observedLiveCorner (markedCapRawEval w) h₁)
    (hh₂ : H₂ 0 (Fin.last w) = observedLiveCorner (markedCapRawEval w) h₂)
    (hpair : F₁ + F₂ = H₁ + H₂) :
    liveOccurrence α h₁ + liveOccurrence α h₂ = liveOccurrence α f₁ + liveOccurrence α f₂ :=
  paired_live_pole_inventory (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α
    F₁ F₂ H₁ H₂ f₁ f₂ h₁ h₂ hf₁ hf₂ hh₁ hh₂ hpair

end PhysicalField

end SkewRestorationClock
