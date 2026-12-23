/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryStrideProjection

/-!
# Positive physical stride on an isolated unit seat

In `rs:cap-log-gradients`, each detached seat keeps both genuine square cuts.
Its raw diagonal is either minus one (the actual retained unit) or zero
(vacancy), and the own lower Toeplitz gauge does not change that diagonal.
A stride of length `t` differentiates at the positive physical index `t * p`,
not at an independent `h₀`. The local residual shift is the identity on the
one-seat window. The reverse cut transport from the mate to the source is not
assumed to follow from a diagonal comparison.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

section Cuts

variable {N : ℕ} {K : Type*} [CommRing K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- A genuine cut before the given coordinate, with lower crossings retained. -/
def ordinarySeatCut (P : Mat) (s : ℕ) : Prop :=
  ∀ i j : Fin N, i.val < s → s ≤ j.val → P i j = 0

/-- Both genuine cuts of a detached private coordinate. -/
structure OrdinarySeatCuts (P : Mat) (a : Fin N) : Prop where
  before : ordinarySeatCut P a.val
  after : ordinarySeatCut P (a.val + 1)

private theorem seat_cut_mul (P Q : Mat) (s : ℕ)
    (hp : ordinarySeatCut P s) (hq : ordinarySeatCut Q s) : ordinarySeatCut (P * Q) s := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < s
  · rw [hq k j hk hj, mul_zero]
  · rw [hp i k hi (Nat.le_of_not_gt hk), zero_mul]

private theorem toeplitz_seat_cut (a : ℕ → K) (s : ℕ) :
    ordinarySeatCut (Shields.toeplitzLower a N) s := by
  intro i j hi hj
  have h : ¬ j.val ≤ i.val := by omega
  rw [Shields.toeplitzLower_apply, ite_eq_right h]

/-- A true raw cut is preserved by the full own Toeplitz conjugation. -/
theorem ordinary_seat_cut_normalize (P : Mat) (s : ℕ) (a : ℕ → K) (ha : a 0 = 1)
    (hP : ordinarySeatCut P s) :
    ordinarySeatCut (normalizedInverse (toeplitzGaugeUnit N ha) P) s := by
  change ordinarySeatCut (Shields.toeplitzLower (Shields.recipCoeff a) N * P *
    Shields.toeplitzLower a N) s
  exact seat_cut_mul _ _ s (seat_cut_mul _ _ s (toeplitz_seat_cut _ s) hP)
    (toeplitz_seat_cut _ s)

/-- The actual normalized diagonal at a doubly cut seat is the raw diagonal.
No assertion is made about its lower off-diagonal entries. -/
theorem ordinary_seat_normalized_diagonal (P : Mat) (z : Fin N) (hP : OrdinarySeatCuts P z)
    (a : ℕ → K) (ha : a 0 = 1) : normalizedInverse (toeplitzGaugeUnit N ha) P z z = P z z := by
  let L := Shields.toeplitzLower (Shields.recipCoeff a) N
  let G := Shields.toeplitzLower a N
  change (L * P * G) z z = _
  have hLP : ordinarySeatCut (L * P) (z.val + 1) :=
    seat_cut_mul _ _ _ (toeplitz_seat_cut _ _) hP.after
  have hdiag : (L * P) z z = P z z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [L]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · rw [hP.before i z (Fin.lt_def.mp hlt) le_rfl, mul_zero]
      · have hz : ¬ i.val ≤ z.val := not_le_of_gt (Fin.lt_def.mp hgt)
        simp [L, hz]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · simp [G, ha, hdiag]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have hz : ¬ z.val ≤ i.val := not_le_of_gt (Fin.lt_def.mp hlt)
      simp [G, hz]
    · rw [hLP z i (Nat.lt_succ_self _) (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)), zero_mul]
  · simp

end Cuts

section PhysicalDiagonal

variable {N : ℕ} {K : Type*} [Field K] {I C : Type*} [Fintype I] [Fintype C]
local notation "Mat" => Matrix (Fin N) (Fin N) K
local notation "Sel" => fun e => Matrix.submatrix (1 : Mat) e id
local notation "Inc" => fun e => Matrix.submatrix (1 : Mat) id e

private theorem seat_embed_eq (r : I ↪ Fin N) (c : C ↪ Fin N) (A : Matrix C I K) :
    embeddedNegativeInverse r c A = -(Inc c * A * Sel r) := by
  change -(Matrix.transpose (Sel c) * A * Sel r) = _
  rw [Matrix.transpose_submatrix, Matrix.transpose_one]

private theorem seat_selected_left {J L : Type*} (e : J → Fin N) (A : Matrix (Fin N) L K) :
    Sel e * A = A.submatrix e id := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.one_submatrix_mul e (Equiv.refl (Fin N)) A

private theorem seat_selected_right {J L : Type*} (A : Matrix L (Fin N) K) (e : J → Fin N) :
    A * Inc e = A.submatrix id e := by
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
    Matrix.mul_submatrix_one (Equiv.refl (Fin N)) e A

private theorem seat_raw_retained_row [DecidableEq I]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (H : Mat) (A : Matrix C I K)
    (hA : H.submatrix r c * A = 1) (i : I) (z : Fin N) :
    (H * embeddedNegativeInverse r c A) (r i) z = -(1 : Mat) (r i) z := by
  have h : Sel r * (H * embeddedNegativeInverse r c A) = -Sel r := by
    rw [seat_embed_eq, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc
      _ = ((Sel r * H * Inc c) * A) * Sel r := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [seat_selected_left, seat_selected_right,
        Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp, hA, Matrix.one_mul]
  rw [seat_selected_left] at h
  exact congrArg (fun Q : Matrix I (Fin N) K => Q i z) h

/-- A unit diagonal comes from the actual retained raw equation; a vacancy comes
from absence of its output flag. These are the only possibilities asserted here. -/
theorem ordinary_seat_raw_bit [DecidableEq I]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (H : Mat) (A : Matrix C I K)
    (hA : H.submatrix r c * A = 1) (z : Fin N)
    (hLower : ∀ i, z.val < i.val → H z i = 0) (hUnit : H z z = 1)
    (hBefore : ordinarySeatCut (embeddedNegativeInverse r c A) z.val)
    (u : K) (hseat : (u = 0 ∧ z ∉ Set.range c) ∨
      (u = 1 ∧ z ∈ Set.range r ∧ z ∈ Set.range c)) :
    embeddedNegativeInverse r c A z z = -u := by
  rcases hseat with ⟨rfl, hvac⟩ | ⟨rfl, hr, _⟩
  · rw [seat_embed_eq, Matrix.mul_assoc, Matrix.neg_apply, Matrix.mul_apply]
    have hzero (i : C) : (Inc c : Matrix (Fin N) C K) z i = 0 :=
      Matrix.one_apply_ne (fun he => hvac ⟨i, he.symm⟩)
    apply congrArg Neg.neg
    refine Finset.sum_eq_zero fun i _ => ?_
    change (Inc c : Matrix (Fin N) C K) z i * (A * Sel r) i z = 0
    rw [hzero i, zero_mul]
  · obtain ⟨i, hi⟩ := hr
    have he := seat_raw_retained_row r c H A hA i z
    rw [hi, Matrix.mul_apply, Finset.sum_eq_single z, hUnit, one_mul, Matrix.one_apply_eq] at he
    · exact he
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · rw [hBefore k z (Fin.lt_def.mp hlt) le_rfl, mul_zero]
      · rw [hLower k (Fin.lt_def.mp hgt), zero_mul]
    · simp

/-- The actual physical unit/vacancy diagonal in its true own gauge.
The outside column is not identified with a missing private flag. -/
theorem ordinary_seat_normalized_bit [DecidableEq I]
    (r : I ↪ Fin N) (c : C ↪ Fin N) (H : Mat) (A : Matrix C I K)
    (hA : H.submatrix r c * A = 1) (z : Fin N)
    (hLower : ∀ i, z.val < i.val → H z i = 0) (hUnit : H z z = 1)
    (hCuts : OrdinarySeatCuts (embeddedNegativeInverse r c A) z)
    (a : ℕ → K) (ha : a 0 = 1) (u : K)
    (hseat : (u = 0 ∧ z ∉ Set.range c) ∨
      (u = 1 ∧ z ∈ Set.range r ∧ z ∈ Set.range c)) :
    normalizedInverse (toeplitzGaugeUnit N ha) (embeddedNegativeInverse r c A) z z = -u := by
  rw [ordinary_seat_normalized_diagonal _ z hCuts a ha]
  exact ordinary_seat_raw_bit r c H A hA z hLower hUnit hCuts.before u hseat

end PhysicalDiagonal

open SkewCoframeRigidity.Coframe (CohField) in
/-- The physical realization of the detached diagonal uses the fixed unit in
the actual tied Toeplitz alphabet. -/
theorem ordinary_unit_diagonal_of_embedded {N : ℕ} {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I]
    (rows : I ↪ Fin (N + 1)) (cols : C ↪ Fin (N + 1)) (A : Matrix C I CohField)
    (hcols : ∀ c, cols c ≠ 0) (z : Fin (N + 1))
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * A = 1)
    (hCuts : OrdinarySeatCuts (embeddedNegativeInverse rows cols A) z) (u : CohField)
    (hseat : (u = 0 ∧ z ∉ Set.range cols) ∨
      (u = 1 ∧ z ∈ Set.range rows ∧ z ∈ Set.range cols)) :
    let P := embeddedNegativeInverse rows cols A
    let g := creationColumn P (physicalRawMatrix (N + 1)) (Pi.single 0 1)
    let Q := normalizedInverse
      (toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
        (embedded_creation_coefficient_zero rows cols A hcols)) P
    Q z z = -u := by
  dsimp only
  apply ordinary_seat_normalized_bit rows cols (physicalRawMatrix (N + 1)) A hAB z
    _ _ hCuts _ (embedded_creation_coefficient_zero rows cols A hcols) u hseat
  · intro i hi
    simp [physicalRawMatrix, not_le_of_gt hi]
  · simp [physicalRawMatrix, physicalLetters]

section ScalarEdge

variable {N : ℕ} {K : Type*} [CommRing K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- The original exact normalized-derivative expression with its actual moving
column at the physical raw `driver`. -/
def ordinaryUnitMotion (Q : Mat) (driver : Fin N) : Mat :=
  let W := Shields.toeplitzLower (columnCoefficients (Q *ᵥ Pi.single driver 1)) N
  Q * ordinaryStrideShift K N driver.val * Q + Q * W - W * Q

/-- The exact physical projection to one seat. Both moving contributions survive.
The driver is the actual physical stride index, and its diagonal is the moving
constant, not an independent scalar. -/
theorem ordinary_unit_motion_at_seat (Q : Mat) (a b driver : Fin N)
    (hab : b.val = a.val + driver.val)
    (ha : OrdinarySeatCuts Q a) (hb : OrdinarySeatCuts Q b)
    (hd : ordinarySeatCut Q driver.val) :
    ordinaryUnitMotion Q driver b a =
      Q b b * Q a a + Q b b * Q driver driver - Q driver driver * Q a a := by
  have hLa : a.val + 1 ≤ N := Nat.succ_le_of_lt a.isLt
  have hRb : a.val + driver.val + 1 ≤ N := by rw [← hab]; exact Nat.succ_le_of_lt b.isLt
  have hwinA (i : Fin 1) : strideWindow hLa i = a := by
    apply Fin.ext
    change a.val + i.val = a.val
    simp
  have hwinB (i : Fin 1) : strideWindow hRb i = b := by
    apply Fin.ext
    have hi : i.val = 0 := by have := i.isLt; omega
    change a.val + driver.val + i.val = b.val
    rw [hi, add_zero, hab]
  have hproj := ordinary_stride_project_driver Q driver 0 hLa hRb (Nat.add_zero _).symm
    (fun k j hk => by rw [hwinA]; exact ha.before k a hk le_rfl)
    (fun i k hk => by
      rw [hwinB]
      exact hb.after b k (Nat.lt_succ_self _) (by simpa only [hab] using hk))
    (fun k hk => hd k driver hk le_rfl)
  have he := congrArg (fun M : Matrix (Fin 1) (Fin 1) K => M 0 0) hproj
  change ordinaryUnitMotion Q driver (strideWindow hRb 0) (strideWindow hLa 0) = _ at he
  rw [hwinA, hwinB] at he
  have hc := ordinary_stride_driver_constant Q driver driver.isLt
  have hshift : ordinaryStrideShift K 1 0 0 0 = 1 := by simp [ordinaryStrideShift]
  have hconn : Shields.toeplitzLower
      (fun r => columnCoefficients (Q *ᵥ Pi.single driver 1) (driver.val + r)) 1 0 0 =
      Q driver driver := by
    simp only [Shields.toeplitzLower_apply, Fin.val_zero, le_refl, ite_true, Nat.sub_self,
      Nat.add_zero]
    exact hc
  simpa only [pathEdge, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.submatrix_apply, Fin.sum_univ_one, hwinA, hwinB, hshift, mul_one, hconn] using he

/-- Read one physical derivative entry of the complete original paired sum.
The equality is used in the tied raw field before evaluating at the seat. -/
theorem ordinary_unit_motion_pair {S : Type*} [CommSemiring S] [Algebra S K]
    (d : Derivation S K K) (Hm Hp Fm Fp : Mat) (a b driver : Fin N)
    (hWhole : Hm + Hp = Fm + Fp)
    (hdM : matrixDerivative d Hm = ordinaryUnitMotion Hm driver)
    (hdP : matrixDerivative d Hp = ordinaryUnitMotion Hp driver)
    (fdM : matrixDerivative d Fm = ordinaryUnitMotion Fm driver)
    (fdP : matrixDerivative d Fp = ordinaryUnitMotion Fp driver) :
    ordinaryUnitMotion Hm driver b a + ordinaryUnitMotion Hp driver b a =
      ordinaryUnitMotion Fm driver b a + ordinaryUnitMotion Fp driver b a := by
  have h := congrArg (fun X : Mat => d (X b a)) hWhole
  simp only [Matrix.add_apply, map_add] at h
  change (matrixDerivative d Hm) b a + (matrixDerivative d Hp) b a =
    (matrixDerivative d Fm) b a + (matrixDerivative d Fp) b a at h
  rw [hdM, hdP, fdM, fdP] at h
  exact h

/-- Substitution of the actual four unit/vacancy diagonals into the projected
original. The constant source bits have sum one. -/
theorem ordinary_unit_scalar_edge (Hm Hp Fm Fp : Mat) (a b driver : Fin N)
    (hab : b.val = a.val + driver.val)
    (hmA : OrdinarySeatCuts Hm a) (hmB : OrdinarySeatCuts Hm b)
    (hpA : OrdinarySeatCuts Hp a) (hpB : OrdinarySeatCuts Hp b)
    (fmA : OrdinarySeatCuts Fm a) (fmB : OrdinarySeatCuts Fm b)
    (fpA : OrdinarySeatCuts Fp a) (fpB : OrdinarySeatCuts Fp b)
    (hmD : ordinarySeatCut Hm driver.val) (hpD : ordinarySeatCut Hp driver.val)
    (fmD : ordinarySeatCut Fm driver.val) (fpD : ordinarySeatCut Fp driver.val)
    (ua ub sm sp : K) (hsm : sm = 0 ∨ sm = 1) (hsp : sp = 0 ∨ sp = 1)
    (hsum : sm + sp = 1)
    (hm0 : Hm a a = -ua) (hm1 : Hm b b = -ub)
    (hp0 : Hp a a = -(1 - ua)) (hp1 : Hp b b = -(1 - ub))
    (fm0 : Fm a a = -sm) (fm1 : Fm b b = -sm)
    (fp0 : Fp a a = -sp) (fp1 : Fp b b = -sp)
    (hpair : ordinaryUnitMotion Hm driver b a + ordinaryUnitMotion Hp driver b a =
      ordinaryUnitMotion Fm driver b a + ordinaryUnitMotion Fp driver b a) :
    1 = ub * ua + (1 - ub) * (1 - ua) -
      (Hm driver driver - Hp driver driver) * (ub - ua) := by
  have hsm' : sm * sm = sm := by rcases hsm with rfl | rfl <;> simp
  have hsp' : sp * sp = sp := by rcases hsp with rfl | rfl <;> simp
  rw [ordinary_unit_motion_at_seat Hm a b driver hab hmA hmB hmD,
    ordinary_unit_motion_at_seat Hp a b driver hab hpA hpB hpD,
    ordinary_unit_motion_at_seat Fm a b driver hab fmA fmB fmD,
    ordinary_unit_motion_at_seat Fp a b driver hab fpA fpB fpD,
    hm0, hm1, hp0, hp1, fm0, fm1, fp0, fp1] at hpair
  linear_combination -hpair - hsm' - hsp' - hsum

end ScalarEdge

open SkewCoframeRigidity.Coframe (CohField) in
/-- The motion receipt for one actual whole normalized inverse. At the unit-seat
application the retained `driver` has physical index `t * p > 0`. -/
theorem ordinary_unit_motion_of_embedded_derivative {N : ℕ} {I C : Type*}
    [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (rows : I ↪ Fin (N + 1)) (cols : C ↪ Fin (N + 1)) (A : Matrix C I CohField)
    (hcols : ∀ c, cols c ≠ 0) (driver : Fin (N + 1)) (hpos : 0 < driver.val)
    (hAB : (physicalRawMatrix (N + 1)).submatrix rows cols * A = 1)
    (hBA : A * (physicalRawMatrix (N + 1)).submatrix rows cols = 1) :
    let P := embeddedNegativeInverse rows cols A
    let g := creationColumn P (physicalRawMatrix (N + 1)) (Pi.single 0 1)
    let Q := normalizedInverse
      (toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
        (embedded_creation_coefficient_zero rows cols A hcols)) P
    matrixDerivative (rawLetterDerivation driver.val) Q = ordinaryUnitMotion Q driver := by
  have h := (physical_embedded_inverse_identities rows cols A hcols driver hpos hAB hBA).2.2.1
  have hs : physicalShift (N + 1) driver.val = ordinaryStrideShift CohField (N + 1) driver.val := by
    apply Matrix.ext
    intro i j
    exact physical_shift_apply driver.val i j
  simpa only [hs, ordinaryUnitMotion, add_sub_assoc] using h

section OriginalPath

variable {N M : ℕ} {K : Type*} [Field K] [CharZero K]
local notation "Mat" => Matrix (Fin N) (Fin N) K

/-- Varying an actual binary seat while the paired occupancy is stationary forces
that occupancy to be one. This is distinct from a test of an aggregate count. -/
theorem ordinary_unit_source_count_one (u v : Fin M → K) (total : K)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ i, v i = 0 ∨ v i = 1)
    (hSame : ∀ i, u i + v i = total) (hVar : ∃ i j, u i ≠ u j) :
    total = 1 ∧ ∀ i, v i = 1 - u i := by
  obtain ⟨i, j, hne⟩ := hVar
  have hzeroOne : (∃ k, u k = 0) ∧ (∃ k, u k = 1) := by
    rcases hu i with hi | hi <;> rcases hu j with hj | hj
    · exact (hne (hi.trans hj.symm)).elim
    · exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · exact ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    · exact (hne (hi.trans hj.symm)).elim
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hzeroOne
  have hA := hSame a
  have hB := hSame b
  rw [ha] at hA
  rw [hb] at hB
  have ht : total = 1 := by
    rcases hv a with h | h
    · rw [h, zero_add] at hA
      rcases hv b with h | h
      · rw [h, add_zero] at hB
        exact (one_ne_zero (hB.trans hA.symm)).elim
      · rw [h, one_add_one_eq_two] at hB
        exact (two_ne_zero (hB.trans hA.symm)).elim
    · rw [h] at hA
      simpa only [zero_add] using hA.symm
  exact ⟨ht, fun i => by have h := hSame i; rw [ht] at h; linear_combination h⟩

/-- Exact original data at a detached seat of an ordinary private word.
The two source cut streams are inputs from reverse cut transport, not
inferred from a possible equality of the scalar diagonals. -/
structure OrdinaryUnitPath (N M : ℕ) (K : Type*) [Field K] where
  period : ℕ
  period_pos : 0 < period
  offset : ℕ
  seat : Fin M → Fin N
  driver : Fin M → Fin N
  coord : ∀ i, (seat i).val = i.val * period + offset
  driver_coord : ∀ t, (driver t).val = t.val * period
  Hm : Matrix (Fin N) (Fin N) K
  Hp : Matrix (Fin N) (Fin N) K
  Fm : Matrix (Fin N) (Fin N) K
  Fp : Matrix (Fin N) (Fin N) K
  bitM : Fin M → K
  bitP : Fin M → K
  bitFM : K
  bitFP : K
  bitM_binary : ∀ i, bitM i = 0 ∨ bitM i = 1
  bitP_binary : ∀ i, bitP i = 0 ∨ bitP i = 1
  bitFM_binary : bitFM = 0 ∨ bitFM = 1
  bitFP_binary : bitFP = 0 ∨ bitFP = 1
  seatHm : ∀ i, OrdinarySeatCuts Hm (seat i)
  seatHp : ∀ i, OrdinarySeatCuts Hp (seat i)
  seatFm : ∀ i, OrdinarySeatCuts Fm (seat i)
  seatFp : ∀ i, OrdinarySeatCuts Fp (seat i)
  diagHm : ∀ i, Hm (seat i) (seat i) = -(bitM i)
  diagHp : ∀ i, Hp (seat i) (seat i) = -(bitP i)
  diagFm : ∀ i, Fm (seat i) (seat i) = -bitFM
  diagFp : ∀ i, Fp (seat i) (seat i) = -bitFP
  whole : Hm + Hp = Fm + Fp

/-- The exact, physically indexed moving bias of the mate. -/
def OrdinaryUnitPath.bias (B : OrdinaryUnitPath N M K) (t : Fin M) : K :=
  B.Hm (B.driver t) (B.driver t) - B.Hp (B.driver t) (B.driver t)

omit [CharZero K] in
/-- Reading the actual marked windows identifies the physical unit bias with
the difference of the two genuine normalized head entries at zero. -/
theorem OrdinaryUnitPath.bias_of_matched_heads {w am bm ap bp : ℕ}
    (B : OrdinaryUnitPath N M K) (t : Fin M) (h : (B.driver t).val + (w + 1) ≤ N)
    (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp) (f : MvPolynomial ℕ+ ℤ →+* K)
    (hm : B.Hm.submatrix (strideWindow h) (strideWindow h) = Lm.normalizedHead f)
    (hp : B.Hp.submatrix (strideWindow h) (strideWindow h) = Lp.normalizedHead f) :
    Lm.normalizedHead f 0 0 - Lp.normalizedHead f 0 0 = B.bias t := by
  have hz : strideWindow h (0 : Fin (w + 1)) = B.driver t := by
    apply Fin.ext
    change (B.driver t).val + 0 = (B.driver t).val
    exact Nat.add_zero _
  rw [← hm, ← hp]
  simp only [Matrix.submatrix_apply, hz, OrdinaryUnitPath.bias]

/-- Exact original derivative receipts at the genuine positive raw drivers.
The driver cuts supply the zero prefixes of the moving columns; they are
not cut assertions inside an occupied positive component. -/
structure OrdinaryUnitDriverReceipt {S : Type*} [CommSemiring S] [Algebra S K]
    (B : OrdinaryUnitPath N M K) (deriv : Fin N → Derivation S K K) where
  cutHm : ∀ t, 0 < (B.driver t).val → ordinarySeatCut B.Hm (B.driver t).val
  cutHp : ∀ t, 0 < (B.driver t).val → ordinarySeatCut B.Hp (B.driver t).val
  cutFm : ∀ t, 0 < (B.driver t).val → ordinarySeatCut B.Fm (B.driver t).val
  cutFp : ∀ t, 0 < (B.driver t).val → ordinarySeatCut B.Fp (B.driver t).val
  dHm : ∀ t, 0 < (B.driver t).val →
    matrixDerivative (deriv (B.driver t)) B.Hm = ordinaryUnitMotion B.Hm (B.driver t)
  dHp : ∀ t, 0 < (B.driver t).val →
    matrixDerivative (deriv (B.driver t)) B.Hp = ordinaryUnitMotion B.Hp (B.driver t)
  dFm : ∀ t, 0 < (B.driver t).val →
    matrixDerivative (deriv (B.driver t)) B.Fm = ordinaryUnitMotion B.Fm (B.driver t)
  dFp : ∀ t, 0 < (B.driver t).val →
    matrixDerivative (deriv (B.driver t)) B.Fp = ordinaryUnitMotion B.Fp (B.driver t)

/-- The genuine stride-one and longer scalar equations, derived from the complete
original paired matrix and actual motions. A separate `h₀` derivative is not used. -/
theorem OrdinaryUnitPath.scalar_edges {S : Type*} [CommSemiring S] [Algebra S K]
    (B : OrdinaryUnitPath N M K) (deriv : Fin N → Derivation S K K)
    (D : OrdinaryUnitDriverReceipt B deriv) (hVar : ∃ i j, B.bitM i ≠ B.bitM j)
    (i j : Fin M) (hij : i < j) :
    let t : Fin M := ⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩
    1 = B.bitM j * B.bitM i + (1 - B.bitM j) * (1 - B.bitM i) -
      B.bias t * (B.bitM j - B.bitM i) := by
  let t : Fin M := ⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩
  change 1 = B.bitM j * B.bitM i + (1 - B.bitM j) * (1 - B.bitM i) -
    B.bias t * (B.bitM j - B.bitM i)
  have htotal (k : Fin M) : B.bitM k + B.bitP k = B.bitFM + B.bitFP := by
    have hh := congrArg (fun A : Mat => A (B.seat k) (B.seat k)) B.whole
    simp only [Matrix.add_apply, B.diagHm, B.diagHp, B.diagFm, B.diagFp] at hh
    linear_combination -hh
  obtain ⟨hs, hcom⟩ := ordinary_unit_source_count_one B.bitM B.bitP _
    B.bitM_binary B.bitP_binary htotal hVar
  have ht : 0 < t.val := Nat.sub_pos_of_lt (Fin.lt_def.mp hij)
  have hpos : 0 < (B.driver t).val := by
    rw [B.driver_coord]
    exact Nat.mul_pos ht B.period_pos
  have he : j.val = i.val + t.val := by
    have hh := Fin.lt_def.mp hij
    change j.val = i.val + (j.val - i.val)
    omega
  have hab : (B.seat j).val = (B.seat i).val + (B.driver t).val := by
    rw [B.coord, B.coord, B.driver_coord]
    calc
      _ = (i.val + t.val) * B.period + B.offset :=
        congrArg (fun k => k * B.period + B.offset) he
      _ = _ := by ring
  have hd := ordinary_unit_motion_pair (deriv (B.driver t)) B.Hm B.Hp B.Fm B.Fp
    (B.seat i) (B.seat j) (B.driver t) B.whole
    (D.dHm t hpos) (D.dHp t hpos) (D.dFm t hpos) (D.dFp t hpos)
  exact ordinary_unit_scalar_edge B.Hm B.Hp B.Fm B.Fp
    (B.seat i) (B.seat j) (B.driver t) hab
    (B.seatHm i) (B.seatHm j) (B.seatHp i) (B.seatHp j)
    (B.seatFm i) (B.seatFm j) (B.seatFp i) (B.seatFp j)
    (D.cutHm t hpos) (D.cutHp t hpos) (D.cutFm t hpos) (D.cutFp t hpos)
    (B.bitM i) (B.bitM j) B.bitFM B.bitFP B.bitFM_binary B.bitFP_binary hs
    (B.diagHm i) (B.diagHm j) (by rw [← hcom i]; exact B.diagHp i)
    (by rw [← hcom j]; exact B.diagHp j) (B.diagFm i) (B.diagFm j)
    (B.diagFp i) (B.diagFp j) hd

/-- The isolated physical data supply the strain premise of `BinaryStrides`
and the HH parity consumer. `c` needs to agree with the true driver only
on the existing positive strides. -/
theorem OrdinaryUnitPath.strain {S : Type*} [CommSemiring S] [Algebra S K]
    (B : OrdinaryUnitPath N M K) (deriv : Fin N → Derivation S K K)
    (D : OrdinaryUnitDriverReceipt B deriv) (hVar : ∃ i j, B.bitM i ≠ B.bitM j)
    (c : ℕ → K) (hc : ∀ t : Fin M, 0 < t.val → c t.val = B.bias t) :
    ∀ i j, i < j → (B.bitM j - B.bitM i) ^ 2 =
      -c (j.val - i.val) * (B.bitM j - B.bitM i) := by
  intro i j hij
  let t : Fin M := ⟨j.val - i.val, (Nat.sub_le _ _).trans_lt j.isLt⟩
  change (B.bitM j - B.bitM i) ^ 2 = -c t.val * (B.bitM j - B.bitM i)
  rw [hc t (Nat.sub_pos_of_lt (Fin.lt_def.mp hij))]
  exact binary_strain_of_complementary_edge _ _ _ (B.bitM_binary i) (B.bitM_binary j)
    (B.scalar_edges deriv D hVar i j hij)

/-- Full HH parity consumer for a detached seat with actual positive raw
motion receipts. The binary strain is derived, not assumed. The positive
column projections and the common native frame remain separate inputs. -/
theorem OrdinaryUnitPath.hh_stationary {S : Type*} [CommSemiring S] [Algebra S K]
    {w m n am bm ap bp : ℕ} {F : Type*} [Field F] [CharP F 2]
    [LinearOrder K] [IsStrictOrderedRing K]
    (B : OrdinaryUnitPath N M K) (deriv : Fin N → Derivation S K K)
    (D : OrdinaryUnitDriverReceipt B deriv)
    (f : MvPolynomial ℕ+ ℤ →+* K) (hf : Function.Injective f)
    (red : MvPolynomial ℕ+ (ZMod 2) →+* F) (hred : Function.Injective red)
    (Sm Sp : BiasLocalRead w m n) (Lm : BiasLocalRead w am bm) (Lp : BiasLocalRead w ap bp)
    (t : Fin M) (ht : 0 < t.val)
    (count : Fin M → K) (hdir : Monotone count ∨ Antitone count)
    (hcount : (∃ i j, B.bitM i ≠ B.bitM j) → ∃ i j, count i ≠ count j)
    (hproject : ∀ (q : Fin (w + 1)), q ≠ 0 → ∀ i j : Fin M,
      j.val - i.val = t.val →
      (Lm.normalizedHead f 0 q - Lp.normalizedHead f 0 q) * (count j - count i) = 0)
    (hsame : ∀ i, Lm.normalizedHead f 0 i + Lp.normalizedHead f 0 i =
      Sm.normalizedHead f 0 i + Sp.normalizedHead f 0 i)
    (hrm : Set.range Sm.cap.rows ⊆ Set.range Sm.head.rows)
    (hrp : Set.range Sp.cap.rows ⊆ Set.range Sp.head.rows)
    (hcm : ∀ i ∈ Set.range Sm.head.cols, i ≠ 0 → i ∈ Set.range Sm.cap.cols)
    (hcp : ∀ i ∈ Set.range Sp.head.cols, i ≠ 0 → i ∈ Set.range Sp.cap.cols)
    (hunit : Lm.normalizedHead f 0 0 - Lp.normalizedHead f 0 0 = B.bias t) :
    ∀ i j, B.bitM i = B.bitM j := by
  intro i j
  by_contra hne
  let c (k : ℕ) : K := if hk : k < M then B.bias ⟨k, hk⟩ else 0
  have hc (k : Fin M) : c k.val = B.bias k := by simp [c, k.isLt]
  have hstrain := B.strain deriv D ⟨i, j, hne⟩ c (fun k _ => hc k)
  exact hne (ordinary_hh_no_variation_from_stride_receipts f hf red hred Sm Sp Lm Lp
    B.bitM c B.bitM_binary hstrain ht t.isLt count hdir hcount hproject hsame
    hrm hrp hcm hcp (hunit.trans (hc t).symm) i j)

end OriginalPath

end SkewRestorationBash
