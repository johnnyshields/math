/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryAsymmetricPrivateGeometry

/-!
# Reflection of the original asymmetric driver

At an interior driver the complete marked windows exchange their actual
row and column flags under reflection. This gives the raw inverse turn and
then the opposed scalar constants; it does not compare the two cap gauges.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

variable {n w : ℕ}

local notation "GMat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField
local notation "WMat" => Matrix (Fin (w + 1)) (Fin (w + 1)) CohField

private noncomputable def driverRaw (S : NoTailRead n) : GMat :=
  let P := (cellProfile S.diagram).2
  embeddedNegativeInverse (wholeProperRows P S.top) (wholeProperCols P S.top) (wholeProperInverse P)

private theorem driver_square_flags (S : NoTailRead n) {a : ℕ}
    (ha : HasPhysicalSquareCutBefore S.diagram a) :
    HasSquareCutBefore
      (fun i => (wholeProperRows (cellProfile S.diagram).2 S.top i).val)
      (fun i => (wholeProperCols (cellProfile S.diagram).2 S.top i).val) a := by
  let P := (cellProfile S.diagram).2
  let D := profileBetaDiagram P
  intro i
  have hr := rowPos_cast D i
  have hc := colPos_cast D i
  change (rowPos D i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos D i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hr' : (wholeProperRows P S.top i).val = rowPos D i := by
    exact_mod_cast (whole_proper_row_int P S.top i).trans hr.symm
  have hc' : (wholeProperCols P S.top i).val = colPos D i := by
    exact_mod_cast (whole_proper_col_int P S.top i).trans hc.symm
  change (wholeProperRows P S.top i).val < a ↔ (wholeProperCols P S.top i).val < a
  rw [hr', hc']
  exact ha i

/-- At an interior physical coordinate the proper row and column embeddings
read the actual closed beta flags, without either exterior flag. -/
theorem driver_proper_flags (S : NoTailRead n) (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
      (x.val : ℤ) ∈ betaX S.diagram) ∧
    (x ∈ Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
      (x.val : ℤ) ∈ betaY S.diagram) := by
  let P := (cellProfile S.diagram).2
  constructor
  · constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (whole_proper_row_int P S.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        change P.xi 0 = (x.val : ℤ) at hi
        rw [S.top] at hi
        have := x.isLt
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_row_int P S.top j).trans hj)⟩
  · constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr
        ⟨i.castSucc, Finset.mem_univ _, (whole_proper_col_int P S.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        change P.zeta (Fin.last _) = (x.val : ℤ) at hi
        rw [P.zeta_last] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_col_int P S.top j).trans hj)⟩

private theorem raw_reflect_apply (i j : Fin (w + 1)) :
    physicalRawMatrix (w + 1) j.rev i.rev = physicalRawMatrix (w + 1) i j := by
  rw [physical_raw_matrix_apply, physical_raw_matrix_apply]
  have hi := i.isLt
  have hj := j.isLt
  congr 1
  simp only [Fin.val_rev]
  omega

private theorem reversed_range {I : Type*} (e : I ↪ Fin (w + 1)) (x : Fin (w + 1)) :
    x ∈ Set.range (e.trans Fin.revPerm.toEmbedding) ↔ x.rev ∈ Set.range e := by
  constructor
  · rintro ⟨i, hi⟩
    change (e i).rev = x at hi
    exact ⟨i, by rw [← hi, Fin.rev_rev]⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Fin.rev hi |>.trans (Fin.rev_rev x)⟩

private theorem embedded_raw_turn {I C : Type*} [Fintype I] [Fintype C]
    (r : I ↪ Fin (w + 1)) (c : C ↪ Fin (w + 1)) (B : Matrix C I CohField) :
    ordinaryCapTurn (embeddedNegativeInverse r c B) =
      embeddedNegativeInverse (c.trans Fin.revPerm.toEmbedding) (r.trans Fin.revPerm.toEmbedding)
        B.transpose := by
  apply Matrix.ext
  intro x y
  let r' := c.trans Fin.revPerm.toEmbedding
  let c' := r.trans Fin.revPerm.toEmbedding
  change embeddedNegativeInverse r c B y.rev x.rev = embeddedNegativeInverse r' c' B.transpose x y
  by_cases hx : x.rev ∈ Set.range r
  · by_cases hy : y.rev ∈ Set.range c
    · obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      have hxi : c' i = x := by change (r i).rev = x; rw [hi, Fin.rev_rev]
      have hyj : r' j = y := by change (c j).rev = y; rw [hj, Fin.rev_rev]
      have h := embedded_entry_at_flags r c B j i
      rw [hi, hj] at h
      have h' := embedded_entry_at_flags r' c' B.transpose i j
      rw [hxi, hyj] at h'
      exact h.trans h'.symm
    · have hy' : y ∉ Set.range r' := fun h => hy ((reversed_range c y).mp h)
      rw [embedded_entry_zero r c B y.rev x.rev (Or.inl hy),
        embedded_entry_zero r' c' B.transpose x y (Or.inr hy')]
  · rw [embedded_entry_zero r c B y.rev x.rev (Or.inr hx),
      embedded_entry_zero r' c' B.transpose x y (Or.inl (fun h => hx ((reversed_range r x).mp h)))]

private theorem reflected_local_inverse {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (r c : I ↪ Fin (w + 1)) (B : Matrix I I CohField)
    (r' c' : J ↪ Fin (w + 1)) (B' : Matrix J J CohField)
    (hL : (physicalRawMatrix (w + 1)).submatrix r c * B = 1)
    (hR : (physicalRawMatrix (w + 1)).submatrix r' c' * B' = 1)
    (hRows : ∀ x, x ∈ Set.range r' ↔ x.rev ∈ Set.range c)
    (hCols : ∀ x, x ∈ Set.range c' ↔ x.rev ∈ Set.range r) :
    embeddedNegativeInverse r' c' B' = ordinaryCapTurn (embeddedNegativeInverse r c B) := by
  let rt := c.trans Fin.revPerm.toEmbedding
  let ct := r.trans Fin.revPerm.toEmbedding
  let H := physicalRawMatrix (w + 1)
  have hA : H.submatrix rt ct = (H.submatrix r c).transpose := by
    apply Matrix.ext
    intro i j
    exact raw_reflect_apply (r j) (c i)
  have hT : B.transpose * H.submatrix rt ct = 1 := by
    rw [hA, ← Matrix.transpose_mul, show H.submatrix r c * B = 1 from hL, Matrix.transpose_one]
  rw [embedded_raw_turn]
  exact (embedded_inverse_eq_of_flag_ranges rt ct r' c' H B.transpose B' hT hR
    (Set.ext fun x => (reversed_range c x).trans (hRows x).symm)
    (Set.ext fun x => (reversed_range r x).trans (hCols x).symm)).symm

/-- Reflection of the complete raw inverse on two genuine interior marked
windows. Their translated flag sets are forced by the original whole turn.
No native head allocation at either window is assumed. -/
private theorem driver_window_raw_turn {D : Diagram} (hD : IsConnectedSkew D)
    (h0 : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h1 : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {a b : ℕ} (ha : a + (w + 1) ≤ n + 1) (hb : b + (w + 1) ≤ n + 1)
    (_ha₀ : 0 < a) (_hb₀ : 0 < b) (hSum : a + b + w = n + 1)
    (haL : HasPhysicalSquareCutBefore D a) (haR : HasPhysicalSquareCutBefore D (a + (w + 1)))
    (hbL : HasPhysicalSquareCutBefore (rotate D) b)
    (hbR : HasPhysicalSquareCutBefore (rotate D) (b + (w + 1))) :
    (driverRaw ⟨rotate D, h1⟩).submatrix (strideWindow hb) (strideWindow hb) =
      ordinaryCapTurn ((driverRaw ⟨D, h0⟩).submatrix (strideWindow ha) (strideWindow ha)) := by
  let S : NoTailRead n := ⟨D, h0⟩
  let V : NoTailRead n := ⟨rotate D, h1⟩
  let P := (cellProfile D).2
  let Q := (cellProfile (rotate D)).2
  obtain ⟨_, r, c, B, hB, _, hR, hC, hP⟩ := empty_window_native ha
    (wholeProperRows P h0) (wholeProperCols P h0) (wholeProperInverse P)
    (whole_proper_inverse_laws P h0).1 (whole_proper_inverse_laws P h0).2
    (driver_square_flags S haL) (driver_square_flags S haR)
  obtain ⟨_, r', c', B', hB', _, hR', hC', hQ⟩ := empty_window_native hb
    (wholeProperRows Q h1) (wholeProperCols Q h1) (wholeProperInverse Q)
    (whole_proper_inverse_laws Q h1).1 (whole_proper_inverse_laws Q h1).2
    (driver_square_flags V hbL) (driver_square_flags V hbR)
  have hSpan : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (span_eq_xi_zero hD).trans h0
  have hCoord (i : Fin (w + 1)) :
      (span D : ℤ) - (strideWindow hb i).val = ((strideWindow ha i.rev).val : ℤ) := by
    have hi := i.isLt
    change (span D : ℤ) - ((b + i.val : ℕ) : ℤ) = ((a + i.rev.val : ℕ) : ℤ)
    rw [hSpan, ← hSum, Fin.val_rev]
    omega
  have hRead (i : Fin (w + 1)) := driver_proper_flags S (strideWindow ha i.rev)
    (by change 0 < a + i.rev.val; omega)
  have hTurn (i : Fin (w + 1)) := driver_proper_flags V (strideWindow hb i)
    (by change 0 < b + i.val; omega)
  have hrow (i : Fin (w + 1)) : i ∈ Set.range r' ↔ i.rev ∈ Set.range c := by
    refine (hR' i).trans ((hTurn i).1.trans ?_)
    rw [mem_betaX_rotate hD, hCoord]
    exact (hRead i).2.symm.trans ((hC i.rev).symm)
  have hcol (i : Fin (w + 1)) : i ∈ Set.range c' ↔ i.rev ∈ Set.range r := by
    refine (hC' i).trans ((hTurn i).2.trans ?_)
    rw [mem_betaY_rotate hD, hCoord]
    exact (hRead i).1.symm.trans ((hR i.rev).symm)
  change (driverRaw V).submatrix _ _ = ordinaryCapTurn ((driverRaw S).submatrix _ _)
  change (driverRaw V).submatrix _ _ = _ at hQ
  change (driverRaw S).submatrix _ _ = _ at hP
  rw [hQ, hP]
  exact reflected_local_inverse r c B r' c' B' hB hB' hrow hcol

private theorem actual_connection_raw_corner (S : NoTailRead n) {a : ℕ}
    (h : a + (w + 1) ≤ n + 1) (hL : HasPhysicalSquareCutBefore S.diagram a)
    (hR : HasPhysicalSquareCutBefore S.diagram (a + (w + 1))) :
    noTailConnection S a w 0 =
      ((driverRaw S).submatrix (strideWindow h) (strideWindow h)) 0 (Fin.last w) := by
  let P := (cellProfile S.diagram).2
  let r := wholeProperRows P S.top
  let c := wholeProperCols P S.top
  let B := wholeProperInverse P
  let V := driverRaw S
  let g := columnCoefficients (creationColumn V (physicalRawMatrix (n + 1)) (Pi.single 0 1))
  have hg : g 0 = 1 := embedded_creation_coefficient_zero r c B (whole_proper_cols_ne_zero P S.top)
  have hA : a < n + 1 := by omega
  have hW : a + w < n + 1 := by omega
  let u : Fin (n + 1) := ⟨a + w, hW⟩
  have hConn : noTailConnection S a w 0 =
      columnCoefficients (S.Q *ᵥ Pi.single u 1) (a + 0) := dite_eq_left hW
  have hx : strideWindow h (0 : Fin (w + 1)) = ⟨a, hA⟩ := Fin.ext (Nat.add_zero a)
  have hy : strideWindow h (Fin.last w) = u := Fin.ext rfl
  rw [hConn, add_zero, ordinary_stride_driver_constant S.Q u hA, Matrix.submatrix_apply, hx, hy]
  change normalizedInverse (toeplitzGaugeUnit (n + 1) hg) V ⟨a, hA⟩ u = V ⟨a, hA⟩ u
  apply ordinary_max_crossing_slot
  have hcL := ordinary_raw_cut_of_square_flags r c B (whole_proper_inverse_laws P S.top).2 a
    (driver_square_flags S hL)
  have hcR := ordinary_raw_cut_of_square_flags r c B (whole_proper_inverse_laws P S.top).2
    (a + (w + 1)) (driver_square_flags S hR)
  intro i j hi hj hstrict
  have hi' : i.val ≤ a := Fin.le_def.mp hi
  have hj' : a + w ≤ j.val := Fin.le_def.mp hj
  rcases hstrict with hi | hj
  · exact hcL i j (Fin.lt_def.mp hi) (by omega)
  · have hj'' : a + w < j.val := Fin.lt_def.mp hj
    exact hcR i j (by omega) (by omega)

/-- The two real driver scalars are exchanged at reflected positions; the
proof uses actual square cuts and exact raw reflection, not native head flags. -/
theorem ordinary_actual_driver_turn {D : Diagram} (hD : IsConnectedSkew D)
    (h0 : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h1 : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {a b : ℕ} (ha : a + (w + 1) ≤ n + 1) (hb : b + (w + 1) ≤ n + 1)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hSum : a + b + w = n + 1)
    (haL : HasPhysicalSquareCutBefore D a) (haR : HasPhysicalSquareCutBefore D (a + (w + 1)))
    (hbL : HasPhysicalSquareCutBefore (rotate D) b)
    (hbR : HasPhysicalSquareCutBefore (rotate D) (b + (w + 1))) :
    noTailConnection ⟨rotate D, h1⟩ b w 0 = noTailConnection ⟨D, h0⟩ a w 0 := by
  have he := driver_window_raw_turn hD h0 h1 ha hb ha₀ hb₀ hSum haL haR hbL hbR
  rw [actual_connection_raw_corner ⟨rotate D, h1⟩ hb hbL hbR,
    actual_connection_raw_corner ⟨D, h0⟩ ha haL haR, he]
  change ((driverRaw ⟨D, h0⟩).submatrix (strideWindow ha) (strideWindow ha))
    (Fin.last w).rev (0 : Fin (w + 1)).rev = _
  rw [Fin.rev_last, Fin.rev_zero]

/-- The opposed full-width coefficients of the two actual endpoint tests.
Both cuts in each turn are supplied by the original positive marked grid. -/
theorem ordinary_actual_endpoint_driver_turn {D : Diagram} (hD : IsConnectedSkew D)
    (h0 : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h1 : (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {M p : ℕ} (hM : 2 ≤ M) (hp : 0 < p) (hSize : n + 1 = M * p + w)
    (hF : OrdinaryRibbonGridCuts D M p w) (hT : OrdinaryRibbonGridCuts (rotate D) M p w) :
    noTailConnection ⟨D, h0⟩ ((M - 1) * p) w 0 -
        noTailConnection ⟨rotate D, h1⟩ ((M - 1) * p) w 0 =
      -(noTailConnection ⟨D, h0⟩ p w 0 - noTailConnection ⟨rotate D, h1⟩ p w 0) := by
  have hb : 0 < (M - 1) * p := Nat.mul_pos (by omega) hp
  have hsum : p + (M - 1) * p + w = n + 1 := by
    calc
      _ = (1 + (M - 1)) * p + w := by rw [Nat.add_mul, one_mul]
      _ = _ := by rw [show 1 + (M - 1) = M by omega, ← hSize]
  have hL : p + (w + 1) ≤ n + 1 := by omega
  have hR : (M - 1) * p + (w + 1) ≤ n + 1 := by omega
  have he₁ := ordinary_actual_driver_turn hD h0 h1 hL hR hp hb hsum
    (by simpa only [one_mul] using hF.1 1 (by decide) (by omega))
    (by simpa only [one_mul, Nat.add_assoc] using hF.2 1 (by omega))
    (hT.1 (M - 1) (by omega) (by omega))
    (by simpa only [Nat.add_assoc] using hT.2 (M - 1) (by omega))
  have he₂ := ordinary_actual_driver_turn hD h0 h1 hR hL hb hp (by omega)
    (hF.1 (M - 1) (by omega) (by omega))
    (by simpa only [Nat.add_assoc] using hF.2 (M - 1) (by omega))
    (by simpa only [one_mul] using hT.1 1 (by decide) (by omega))
    (by simpa only [one_mul, Nat.add_assoc] using hT.2 1 (by omega))
  rw [he₁, ← he₂, neg_sub]

end SkewRestorationClock
