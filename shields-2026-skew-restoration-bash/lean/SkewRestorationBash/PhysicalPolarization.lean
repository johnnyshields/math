/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Tactic.Abel
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.NativePower
import SkewRestorationBash.PathEnergy

/-!
# Polarized physical insertions

The two difference matrices in `a25mixed:polarized` come from four actual caps
with equal complete inverse sums. The mixed term is obtained by differentiating
that sum once in a positive raw (the second logarithmic coframe observation on
a test column). The zero shift is recovered from the static contraction and
the fixed raw column, not from a derivative in an independent unit.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)
noncomputable local instance (priority := 1100) physicalPolarizationIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

noncomputable section

variable {n : ℕ}
local notation "Idx" => Fin (n + 1)
local notation "Vec" => Idx → CohField
local notation "Mat" => Matrix Idx Idx CohField
local notation "H" => physicalRawMatrix (n + 1)

/-- The derivative of the complete weighted sum uses a single tied physical raw. -/
theorem weighted_physical_q_derivative {ι : Type*} (s : Finset ι) (weight : ι → ℕ)
    (caps : ι → PhysicalCoframeCap n) (t : Idx) (ht : t ≠ 0) :
    matrixDerivative (rawLetterDerivation t.val) (∑ i ∈ s, weight i • (caps i).normalized) =
      ∑ i ∈ s, weight i • physicalShiftDefect t (caps i).normalized := by
  rw [← matrix_derivative_add_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, matrix_derivative_add_apply, (physical_cap_identities (caps i) t ht).1]

/-- Differentiate the complete weighted original sum, then test on a retained
basis column. The tested column may have the same index as the derivative. -/
theorem weighted_physical_log_second_eq {ι ι' : Type*}
    (s : Finset ι) (s' : Finset ι') (a : ι → ℕ) (b : ι' → ℕ)
    (C : ι → PhysicalCoframeCap n) (D : ι' → PhysicalCoframeCap n)
    (hQ : (∑ i ∈ s, a i • (C i).normalized) = ∑ j ∈ s', b j • (D j).normalized)
    (t u : Idx) (ht : t ≠ 0) :
    (∑ i ∈ s, a i • physicalShiftDefect t (C i).normalized) *ᵥ truncatedMonomial u =
      (∑ j ∈ s', b j • physicalShiftDefect t (D j).normalized) *ᵥ truncatedMonomial u := by
  have h := congrArg (matrixDerivative (rawLetterDerivation t.val)) hQ
  rw [weighted_physical_q_derivative s a C t ht,
    weighted_physical_q_derivative s' b D t ht] at h
  exact congrArg (· *ᵥ truncatedMonomial u) h

/-- Differentiating the normalized basis response is a second logarithmic
coframe observation when the tested input is itself a positive raw. -/
theorem physical_log_response_derivative (B : PhysicalCoframeCap n)
    (t u : Idx) (ht : t ≠ 0) :
    columnDerivative (rawLetterDerivation t.val) (B.normalized *ᵥ truncatedMonomial u) =
      physicalShiftDefect t B.normalized *ᵥ truncatedMonomial u := by
  have hu : columnDerivative (rawLetterDerivation t.val) (truncatedMonomial u) = 0 :=
    column_derivative_basis _ u
  rw [column_derivative_mulVec, hu, Matrix.mulVec_zero, add_zero,
    (physical_cap_identities B t ht).1]

/-- The positive-raw derivative is the same-index specialization of the path
expression. No adjacent-block support is assumed or supplied by this equality. -/
theorem physical_q_derivative_eq_self_path_edge (B : PhysicalCoframeCap n)
    (t : Idx) (ht : t ≠ 0) :
    matrixDerivative (rawLetterDerivation t.val) B.normalized =
      pathEdge (physicalShift (n + 1) t.val) (B.connection t) B.normalized B.normalized := by
  rw [(physical_cap_identities B t ht).1, shift_defect_eq, column_multiplier_apply]
  unfold PhysicalCoframeCap.connection pathEdge truncatedMonomial
  abel

/-- The two physical insertions and the two moving commutators in their actual
operator order (`a25mixed:polarized-shifts`). -/
def physicalMixedShift (t : Idx) (E F : Mat) : Mat :=
  shiftDefectBilin t E F + shiftDefectBilin t F E

/-- The complete mixed insertion, before projection or trace. -/
theorem physical_mixed_shift_eq (t : Idx) (E F : Mat) :
    physicalMixedShift t E F = E * physicalShift (n + 1) t.val * F +
      F * physicalShift (n + 1) t.val * E +
      (E * columnMultiplier (F *ᵥ truncatedMonomial t) -
        columnMultiplier (F *ᵥ truncatedMonomial t) * E) +
      (F * columnMultiplier (E *ᵥ truncatedMonomial t) -
        columnMultiplier (E *ᵥ truncatedMonomial t) * F) := by
  change (E * physicalShift (n + 1) t.val * F +
      (E * columnMultiplier (F *ᵥ truncatedMonomial t) -
        columnMultiplier (F *ᵥ truncatedMonomial t) * E)) +
    (F * physicalShift (n + 1) t.val * E +
      (F * columnMultiplier (E *ᵥ truncatedMonomial t) -
        columnMultiplier (E *ᵥ truncatedMonomial t) * F)) = _
  abel

private theorem mixed_shift_eq_difference (t : Idx) (E F : Mat) :
    physicalMixedShift t E F = physicalShiftDefect t (E + F) -
      physicalShiftDefect t E - physicalShiftDefect t F := by
  simp only [physicalMixedShift, physicalShiftDefect, LinearMap.map_add, LinearMap.add_apply]
  abel

private theorem rectangle_polarization (B : Mat →ₗ[CohField] Mat →ₗ[CohField] Mat)
    (A E F : Mat) :
    B A A + B (A - E - F) (A - E - F) - (B (A - E) (A - E) + B (A - F) (A - F)) =
      B E F + B F E := by
  simp only [LinearMap.map_sub, LinearMap.sub_apply]
  abel

private theorem cap_contract (B : PhysicalCoframeCap n) :
    B.normalized * H * B.normalized = -B.normalized := by
  cases n with
  | zero =>
    have hraw : physicalRawMatrix 1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      funext i
      have h : i = 0 := Subsingleton.elim i _
      subst i
      simp [physicalRawMatrix, physicalLetters]
    have hz := B.normalized_raw_zero
    rw [hraw] at hz
    have hQ : B.normalized = 0 :=
      matrix_eq_zero_of_mulVec_and_basis_columns _ (Pi.single 0 1) 0 (by simp) hz
        (fun i hi => False.elim (hi (Fin.ext (by have := i.isLt; omega))))
    simp [hQ]
  | succ m =>
    let t : Fin (m + 1 + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩
    have ht : t ≠ 0 := by
      intro he
      have h := congrArg Fin.val he
      change 1 = 0 at h
      omega
    exact (physical_cap_identities B t ht).2.1

private theorem cap_annihilates_raw (B : PhysicalCoframeCap n) :
    B.normalized *ᵥ physicalRawColumn n = 0 := by
  have he : physicalRawMatrix (n + 1) *ᵥ Pi.single 0 1 = physicalRawColumn n :=
    toeplitz_lower_mulVec_first physicalLetters n
  simpa only [he] using B.normalized_raw_zero

private theorem shift_sum_contract_polarized (E F : Mat)
    (hE : E *ᵥ physicalRawColumn n = 0) (hF : F *ᵥ physicalRawColumn n = 0) :
    (∑ t : Idx, physicalRawColumn n t • physicalMixedShift t E F) = E * H * F + F * H * E := by
  have hEF : (E + F) *ᵥ physicalRawColumn n = 0 := by
    rw [Matrix.add_mulVec, hE, hF, add_zero]
  simp only [mixed_shift_eq_difference, smul_sub, Finset.sum_sub_distrib]
  rw [sum_raw_shift_defect (E + F) hEF, sum_raw_shift_defect E hE, sum_raw_shift_defect F hF]
  simp only [Matrix.add_mul, Matrix.mul_add]
  abel

private theorem zero_mixed_shift_of_positive (E F : Mat) (hE : E *ᵥ physicalRawColumn n = 0)
    (hF : F *ᵥ physicalRawColumn n = 0) (hcontract : E * H * F + F * H * E = 0)
    (hpos : ∀ t : Idx, t ≠ 0 → physicalMixedShift t E F = 0) :
    physicalMixedShift (0 : Idx) E F = 0 := by
  have hw := (shift_sum_contract_polarized E F hE hF).trans hcontract
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)] at hw
  · simpa [physicalRawColumn, physicalLetters] using hw
  · intro t _ ht
    rw [hpos t ht, smul_zero]

/-- The mixed identity for every retained shift, including the fixed unit shift.
The hypotheses concern four actual complete cap operators, not pole values. -/
theorem physical_polarized_shifts (U V G C : PhysicalCoframeCap n)
    (hsum : U.normalized + V.normalized = G.normalized + C.normalized) :
    let E := U.normalized - G.normalized
    let F := U.normalized - C.normalized
    (∀ t : Idx, physicalMixedShift t E F = 0) ∧
      E *ᵥ physicalRawColumn n = 0 ∧ F *ᵥ physicalRawColumn n = 0 := by
  let Q := U.normalized
  let E := Q - G.normalized
  let F := Q - C.normalized
  have hG : G.normalized = Q - E := by dsimp [E, Q]; abel
  have hC : C.normalized = Q - F := by dsimp [F, Q]; abel
  have hV : V.normalized = Q - E - F := by
    calc
      _ = (U.normalized + V.normalized) - U.normalized := by abel
      _ = _ := by rw [hsum, hG, hC]; dsimp [Q]; abel
  have hE : E *ᵥ physicalRawColumn n = 0 := by
    simp only [E, Q, Matrix.sub_mulVec, cap_annihilates_raw, sub_zero]
  have hF : F *ᵥ physicalRawColumn n = 0 := by
    simp only [F, Q, Matrix.sub_mulVec, cap_annihilates_raw, sub_zero]
  have hpos (t : Idx) (ht : t ≠ 0) : physicalMixedShift t E F = 0 := by
    have hd := congrArg (matrixDerivativeAdd t.val) hsum
    simp only [map_add, matrix_derivative_add_apply, (physical_cap_identities U t ht).1,
      (physical_cap_identities V t ht).1, (physical_cap_identities G t ht).1,
      (physical_cap_identities C t ht).1] at hd
    have hr := rectangle_polarization (shiftDefectBilin t) Q E F
    change physicalShiftDefect t Q + physicalShiftDefect t (Q - E - F) -
      (physicalShiftDefect t (Q - E) + physicalShiftDefect t (Q - F)) =
        physicalMixedShift t E F at hr
    have hz := sub_eq_zero.mpr hd
    rw [hV, hG, hC] at hz
    exact hr.symm.trans hz
  have hcontract : E * H * F + F * H * E = 0 := by
    have hh : U.normalized * H * U.normalized + V.normalized * H * V.normalized =
        G.normalized * H * G.normalized + C.normalized * H * C.normalized := by
      rw [cap_contract U, cap_contract V, cap_contract G, cap_contract C,
        ← neg_add, ← neg_add, hsum]
    have hz := sub_eq_zero.mpr hh
    rw [hV, hG, hC] at hz
    calc
      _ = Q * H * Q + (Q - E - F) * H * (Q - E - F) -
          ((Q - E) * H * (Q - E) + (Q - F) * H * (Q - F)) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]
        abel
      _ = 0 := hz
  refine ⟨?_, hE, hF⟩
  intro t
  by_cases ht : t = 0
  · subst t
    exact zero_mixed_shift_of_positive E F hE hF hcontract hpos
  · exact hpos t ht

private def mixedInput (E F : Mat) : Vec →ₗ[CohField] Mat where
  toFun x := E * columnMultiplier x * F + F * columnMultiplier x * E +
    (E * columnMultiplier (F *ᵥ x) - columnMultiplier (F *ᵥ x) * E) +
    (F * columnMultiplier (E *ᵥ x) - columnMultiplier (E *ᵥ x) * F)
  map_add' x y := by
    simp only [map_add, Matrix.mulVec_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c x := by
    simp only [RingHom.id_apply, Matrix.mulVec_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub]

private theorem mixed_input_monomial (E F : Mat) (t : Idx) :
    mixedInput E F (truncatedMonomial t) = physicalMixedShift t E F := by
  rw [physical_mixed_shift_eq]
  change E * columnMultiplier (truncatedMonomial t) * F +
    F * columnMultiplier (truncatedMonomial t) * E +
    (E * columnMultiplier (F *ᵥ truncatedMonomial t) -
      columnMultiplier (F *ᵥ truncatedMonomial t) * E) +
    (F * columnMultiplier (E *ᵥ truncatedMonomial t) -
      columnMultiplier (E *ᵥ truncatedMonomial t) * F) = _
  rw [column_multiplier_monomial]

/-- The polarized Rota–Baxter identity in the retained coefficient algebra.
Both nested convolutions act in the original finite interval. -/
theorem polarized_truncated_product_of_shifts (E F : Mat)
    (hshift : ∀ t : Idx, physicalMixedShift t E F = 0) (x y : Vec) :
    truncatedMul (E *ᵥ x) (F *ᵥ y) + truncatedMul (F *ᵥ x) (E *ᵥ y) =
      E *ᵥ (truncatedMul (F *ᵥ x) y + truncatedMul x (F *ᵥ y)) +
      F *ᵥ (truncatedMul (E *ᵥ x) y + truncatedMul x (E *ᵥ y)) := by
  have hx : (∑ t : Idx, x t • truncatedMonomial t) = x := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [truncatedMonomial]
    · intro j _ hj
      simp [truncatedMonomial, Ne.symm hj]
  have h0 : mixedInput E F x = 0 := calc
    _ = mixedInput E F (∑ t : Idx, x t • truncatedMonomial t) := by rw [hx]
    _ = _ := by
      simp only [map_sum, map_smul, mixed_input_monomial, hshift, smul_zero, Finset.sum_const_zero]
  have hv := congrArg (fun M : Mat => M *ᵥ y) h0
  change (E * columnMultiplier x * F + F * columnMultiplier x * E +
    (E * columnMultiplier (F *ᵥ x) - columnMultiplier (F *ᵥ x) * E) +
    (F * columnMultiplier (E *ᵥ x) - columnMultiplier (E *ᵥ x) * F)) *ᵥ y =
      (0 : Mat) *ᵥ y at hv
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    column_multiplier_mulVec, Matrix.zero_mulVec] at hv
  rw [Matrix.mulVec_add, Matrix.mulVec_add]
  symm
  apply sub_eq_zero.mp
  convert hv using 1
  abel

/-- The product comparison pays the actual complete sum before polarization. -/
theorem physical_polarized_shifts_of_product (U V G C : PhysicalCoframeCap n)
    (hprod : truncatedMul (coframeCoefficients U.gauge) (coframeCoefficients V.gauge) =
      truncatedMul (coframeCoefficients G.gauge) (coframeCoefficients C.gauge)) :
    let E := U.normalized - G.normalized
    let F := U.normalized - C.normalized
    (∀ t : Idx, physicalMixedShift t E F = 0) ∧
      E *ᵥ physicalRawColumn n = 0 ∧ F *ᵥ physicalRawColumn n = 0 :=
  physical_polarized_shifts U V G C (normalized_pair_eq_of_truncated_product U V G C hprod)

private theorem cap_flags_of_upper_eq (A B : PhysicalCoframeCap n)
    (h : ∀ i j : Idx, i ≤ j → A.normalized i j = B.normalized i j) :
    A.rows = B.rows ∧ A.cols = B.cols ∧ A.normalized = B.normalized := by
  have hlower : (physicalRawMatrix (n + 1)).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower physicalLetters (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  obtain ⟨hr, hc, _, hQ⟩ := physical_upper_recognition H hlower A.rowEmbedding A.colEmbedding
    B.rowEmbedding B.colEmbedding A.inverse B.inverse A.raw_mul_inverse A.inverse_mul_raw
    B.raw_mul_inverse B.inverse_mul_raw A.zero_notMem_range_colEmbedding
    B.zero_notMem_range_colEmbedding h
  rw [A.range_rowEmbedding, B.range_rowEmbedding] at hr
  rw [A.range_colEmbedding, B.range_colEmbedding] at hc
  exact ⟨Finset.coe_injective hr, Finset.coe_injective hc, hQ⟩

private theorem native_pair_of_lower (U V G C : PhysicalCoframeCap n)
    (hsum : U.normalized + V.normalized = G.normalized + C.normalized)
    (h : ∀ i j : Idx, i ≤ j → (U.normalized - G.normalized) i j = 0) :
    (U.rows = G.rows ∧ U.cols = G.cols) ∧ (V.rows = C.rows ∧ V.cols = C.cols) := by
  have hUG (i j : Idx) (hij : i ≤ j) : U.normalized i j = G.normalized i j :=
    sub_eq_zero.mp (h i j hij)
  obtain ⟨hUr, hUc, hUQ⟩ := cap_flags_of_upper_eq U G hUG
  have hh : G.normalized + V.normalized = G.normalized + C.normalized := by
    simpa only [hUQ] using hsum
  have hVQ : V.normalized = C.normalized := add_left_cancel hh
  obtain ⟨hVr, hVc, _⟩ := cap_flags_of_upper_eq V C
    (fun i j _ => congrArg (fun M : Mat => M i j) hVQ)
  exact ⟨⟨hUr, hUc⟩, hVr, hVc⟩

/-- If either actual difference is strictly lower, the complete unordered flag
pair is native. After recognising the first pair, the complete sum already
gives the full operator equality in the other pair. -/
theorem physical_polarized_native_pair_of_lower (U V G C : PhysicalCoframeCap n)
    (hsum : U.normalized + V.normalized = G.normalized + C.normalized)
    (h : (∀ i j : Idx, i ≤ j → (U.normalized - G.normalized) i j = 0) ∨
      (∀ i j : Idx, i ≤ j → (U.normalized - C.normalized) i j = 0)) :
    ((U.rows = G.rows ∧ U.cols = G.cols) ∧ (V.rows = C.rows ∧ V.cols = C.cols)) ∨
      ((U.rows = C.rows ∧ U.cols = C.cols) ∧ (V.rows = G.rows ∧ V.cols = G.cols)) := by
  rcases h with h | h
  · exact Or.inl (native_pair_of_lower U V G C hsum h)
  · exact Or.inr (native_pair_of_lower U V C G
      (hsum.trans (add_comm G.normalized C.normalized)) h)

end

end SkewRestorationBash
