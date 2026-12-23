/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MaximalPacketProjection
import SkewRestorationBash.ResidueSpectatorSolve
import CornerGluing.NormalizedTransport

/-!
# Exact translation of the finite native tangent

The active pivot equations and the fixed off-pivot input determine the
complete finite tangent. Their grid covariance therefore identifies a
shifted tangent with the later lawful spectator, including at the true
last coordinate of the closed window.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

variable {K : Type*} [CommRing K] {d p w : ℕ}
local notation "Vec" => Fin (d + 1) → K

/-- The pivot equations determine the whole vector once its off-pivot
entries are fixed. This uses the unit diagonal of the actual convolution,
not any independently chosen coarse system. -/
theorem native_pivot_tangent_unique (μ : ℕ → K) (hμ : μ 0 = 1) (x y : Vec)
    (hx : ∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0)
    (hy : ∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ y) i = 0)
    (hoff : ∀ i : Fin (d + 1), i.val % p ≠ w → x i = y i) : x = y := by
  have h (k : ℕ) : ∀ i : Fin (d + 1), i.val = k → x i = y i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      by_cases hslot : i.val % p = w
      · have hz : (Shields.toeplitzLower μ (d + 1) *ᵥ (x - y)) i = 0 := by
          rw [Matrix.mulVec_sub, Pi.sub_apply, hx i hslot, hy i hslot, sub_self]
        change (∑ j : Fin (d + 1), Shields.toeplitzLower μ (d + 1) i j * (x j - y j)) = 0 at hz
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hz
        · rw [Shields.toeplitzLower_apply, ite_eq_left le_rfl, Nat.sub_self, hμ, one_mul] at hz
          exact sub_eq_zero.mp hz
        · intro j _ hj
          by_cases hjk : j.val < k
          · rw [ih j.val hjk j rfl, sub_self, mul_zero]
          · have hnot : ¬ j.val ≤ i.val := by
              intro hh
              apply hj
              apply Fin.ext
              omega
            rw [Shields.toeplitzLower_apply, ite_eq_right hnot, zero_mul]
      · exact hoff i hslot
  exact funext fun i => h i.val i rfl

private theorem finite_native_stride_apply (q : ℕ) (x : Vec) (i : Fin (d + 1)) :
    (ordinaryStrideShift K (d + 1) q *ᵥ x) i =
      if h : q ≤ i.val then x ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, ordinaryStrideShift, Matrix.of_apply]
  by_cases hi : q ≤ i.val
  · rw [dite_eq_left hi]
    let j : Fin (d + 1) := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [Finset.sum_eq_single j]
    · have h : i.val = j.val + q := (Nat.sub_add_cancel hi).symm
      rw [ite_eq_left h, one_mul]
    · intro k _ hk
      have h : i.val ≠ k.val + q := by
        intro hh
        apply hk
        apply Fin.ext
        dsimp [j]
        omega
      rw [ite_eq_right h, zero_mul]
    · simp
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right (by omega : i.val ≠ k.val + q), zero_mul]

/-- A later legal spectator is the positive grid shift of the first one,
provided both actual tangents satisfy the native physical pivot equations.
The result also covers the truncation to zero when the shifted input lies
beyond the last coordinate. No extra row of the window is introduced. -/
theorem native_grid_shift_identifies_pivot_tangents (μ : ℕ → K) (hμ : μ 0 = 1)
    (x y : Vec) (a q : ℕ) (hq : p ∣ q)
    (hx : ∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0)
    (hy : ∀ i : Fin (d + 1), i.val % p = w → (Shields.toeplitzLower μ (d + 1) *ᵥ y) i = 0)
    (hOffX : ∀ i : Fin (d + 1), i.val % p ≠ w → x i = if i.val = a then 1 else 0)
    (hOffY : ∀ i : Fin (d + 1), i.val % p ≠ w → y i = if i.val = a + q then 1 else 0) :
    ordinaryStrideShift K (d + 1) q *ᵥ x = y := by
  apply native_pivot_tangent_unique μ hμ _ _ (spectator_grid_shift_preserves_pivots μ x hq hx) hy
  intro i hi
  rw [finite_native_stride_apply, hOffY i hi]
  by_cases hq' : q ≤ i.val
  · rw [dite_eq_left hq']
    let j : Fin (d + 1) := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hj : j.val % p ≠ w := by
      intro h
      apply hi
      have he : i.val = j.val + q := (Nat.sub_add_cancel hq').symm
      rw [he, Nat.add_mod, h, Nat.mod_eq_zero_of_dvd hq, add_zero]
      rw [← h, Nat.mod_mod]
    change x j = _
    rw [hOffX j hj]
    have h : j.val = a ↔ i.val = a + q := by dsimp [j]; omega
    by_cases ha : j.val = a
    · rw [ite_eq_left ha, ite_eq_left (h.mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (fun he => ha (h.mpr he))]
  · rw [dite_eq_right hq', ite_eq_right (by omega : i.val ≠ a + q)]

section SelectedTangency

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate MvPolynomial

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}
variable (c : SelectedCoordinate Y hY)
variable {I : Type*} [Fintype I]

/-- A finite vector on the original raw polynomial alphabet, evaluated in
the selected residue. The vector can include the selected raw; it is not
yet a derivation of the residue. -/
noncomputable def selectedRawAction (index : I → ℕ+) (weight : I → OtherField c.top)
    (f : CornerGluing.Lambda) : OtherField c.top :=
  ∑ i, weight i * c.residueMap (pderiv (index i) f)

private theorem selectedRawAction_C (index : I → ℕ+) (weight : I → OtherField c.top) (q : ℚ) :
    selectedRawAction c index weight (C q) = 0 := by
  simp [selectedRawAction]

private theorem selectedRawAction_add (index : I → ℕ+) (weight : I → OtherField c.top)
    (f g : CornerGluing.Lambda) :
    selectedRawAction c index weight (f + g) =
      selectedRawAction c index weight f + selectedRawAction c index weight g := by
  simp only [selectedRawAction, map_add, mul_add, Finset.sum_add_distrib]

-- Elaborate the nested finite Leibniz sum over the full residue field.
set_option maxHeartbeats 750000 in
private theorem selectedRawAction_mul (index : I → ℕ+) (weight : I → OtherField c.top)
    (f g : CornerGluing.Lambda) :
    selectedRawAction c index weight (f * g) =
      c.residueMap g * selectedRawAction c index weight f +
        c.residueMap f * selectedRawAction c index weight g := by
  simp only [selectedRawAction, pderiv_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (fun x y : OtherField c.top => x + y) ?_ ?_
  · exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)
  · exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)

/-- Descend the complete raw action, including its selected coordinate.
Its coefficient at that coordinate is not freely assigned: tangency to
the original prime makes the fixed-normal correction vanish after summation. -/
theorem selected_raw_action_descends (index : I → ℕ+) (weight : I → OtherField c.top)
    (hTang : selectedRawAction c index weight (CornerGluing.cellSchur Y hY.1) = 0) :
    ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      ∀ f : CornerGluing.Lambda, δ (c.residueMap f) = selectedRawAction c index weight f := by
  let δ := ∑ i : I, weight i • residueChartDeriv c.top (index i)
  refine ⟨δ, fun f => ?_⟩
  let ev : Derivation ℚ (OtherField c.top) (OtherField c.top) →+ OtherField c.top :=
    ⟨⟨fun d => d (c.residueMap f), rfl⟩, fun _ _ => Derivation.add_apply _⟩
  change ev (∑ i : I, weight i • residueChartDeriv c.top (index i)) = _
  rw [map_sum]
  let P := CornerGluing.cellSchur Y hY.1
  change (∑ i, weight i * residueChartDeriv c.top (index i) (c.residueMap f)) =
    selectedRawAction c index weight f
  simp only [c.original_residue_chart_polynomial_chain]
  calc
    _ = selectedRawAction c index weight f -
        (c.normalCoefficient⁻¹ * c.residueMap (pderiv c.top f)) *
          selectedRawAction c index weight P := by
      simp only [selectedRawAction, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [show selectedRawAction c index weight P = 0 from hTang, mul_zero, sub_zero]

/-- Coarse generator constancy makes the raw action kill the substitution
of every polynomial supported on those generators. -/
theorem selected_raw_action_coarse_polynomial (index : I → ℕ+) (weight : I → OtherField c.top)
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal) (s : Set ℕ+)
    (hfix : ∀ j ∈ s, selectedRawAction c index weight (ω.modifiedGenerator hω j) = 0)
    (f : CornerGluing.Lambda) (hf : f ∈ supported ℚ s) :
    selectedRawAction c index weight (ω.modifiedCompositionMap hω f) = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨j, hj, rfl⟩ := hf
    have he : ω.modifiedCompositionMap hω (X j) = ω.modifiedGenerator hω j :=
      bind₁_X_right _ _
    rw [he]
    exact hfix j hj
  | algebraMap q =>
    rw [AlgHom.commutes]
    exact selectedRawAction_C c index weight q
  | add f g _ _ ihf ihg =>
    rw [map_add, selectedRawAction_add, ihf, ihg, add_zero]
  | mul f g _ _ ihf ihg =>
    rw [map_mul, selectedRawAction_mul, ihf, ihg, mul_zero, mul_zero, add_zero]

/-- Use the actual native chart of the selected prime only to show that the
chosen complete raw action is tangent to it. The scalar may move: its
derivative multiplies the zero residue of the actual selected prime. -/
theorem selected_raw_action_tangent_to_native_prime (index : I → ℕ+)
    (weight : I → OtherField c.top)
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal)
    {D : CornerGluing.Diagram} (hD : CornerGluing.IsConnectedSkew D)
    (u : ℤ × ℤ) (hChart : ω.compose D = CornerGluing.translate u Y)
    (hfix : ∀ j ∈ (CornerGluing.cellSchur D hD.1).vars,
      selectedRawAction c index weight (ω.modifiedGenerator hω j) = 0)
    (hscalar : c.residueMap
      (ω.normalA hω ^ (D.card - (D.image Prod.fst).card) *
       ω.normalB hω ^ (D.card - (D.image Prod.snd).card) *
       ω.normalC hω ^ (D.card - CornerGluing.span D)) ≠ 0) :
    selectedRawAction c index weight (CornerGluing.cellSchur Y hY.1) = 0 := by
  have hP : CornerGluing.cellSchur (ω.compose D) (hω.connected_compose hD).1 =
      CornerGluing.cellSchur Y hY.1 := by
    have he : ∀ h : CornerGluing.IsSkew (ω.compose D),
        CornerGluing.cellSchur (ω.compose D) h = CornerGluing.cellSchur Y hY.1 := by
      rw [hChart]
      intro h
      exact CornerGluing.cellSchur_translate Y hY.1 u
    exact he _
  obtain ⟨sign, hEq⟩ := hω.modifiedCompositionMap_cellSchur hD
  rw [hP, ← mul_assoc] at hEq
  have hzero := selected_raw_action_coarse_polynomial c index weight hω
    (↑(CornerGluing.cellSchur D hD.1).vars) hfix _
    (mem_supported_vars _)
  rw [hEq, selectedRawAction_mul] at hzero
  have hY0 : c.residueMap (CornerGluing.cellSchur Y hY.1) = 0 :=
    (c.residueMap_eq_zero_iff _).mpr dvd_rfl
  rw [hY0, zero_mul, zero_add] at hzero
  have hsc : c.residueMap ((-1 : CornerGluing.Lambda) ^ sign *
      (ω.normalA hω ^ (D.card - (D.image Prod.fst).card) *
       ω.normalB hω ^ (D.card - (D.image Prod.snd).card) *
       ω.normalC hω ^ (D.card - CornerGluing.span D))) ≠ 0 := by
    rw [map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hscalar
  exact (mul_eq_zero.mp hzero).resolve_left hsc

private theorem native_residue_low_factor {ω : CornerGluing.MarkedInner}
    (hhigh : ω.period ≤ (c.top : ℤ)) (f : CornerGluing.Lambda) (hf : f ≠ 0)
    (hspan : (polynomialSpan f : ℤ) < ω.period) : c.residueMap f ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  apply c.not_dvd_lower hf
  apply mem_supported.mpr
  intro j hj
  have h : (j : ℕ) ≤ polynomialSpan f := Finset.le_sup hj
  have h' : (j : ℤ) ≤ polynomialSpan f := by exact_mod_cast h
  exact_mod_cast (h'.trans_lt hspan).trans_le hhigh

private theorem native_residue_normal_factors {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hhigh : ω.period ≤ (c.top : ℤ)) :
    c.residueMap (ω.normalA hω) ≠ 0 ∧ c.residueMap (ω.normalB hω) ≠ 0 ∧
      c.residueMap (ω.normalC hω) ≠ 0 := by
  obtain ⟨hA, hB, hC, _⟩ := hω.normal_factors_ne_zero
  have hw := hω.2.2.1.2
  have hCspan : (polynomialSpan (ω.normalC hω) : ℤ) < ω.period := by
    have := hω.normalC_span_le
    have h0 : 0 ≤ (ω.width : ℤ) := Int.natCast_nonneg _
    omega
  exact ⟨native_residue_low_factor c hhigh _ hA (hω.normal_mark_spans.1.trans_lt hw),
    native_residue_low_factor c hhigh _ hB (hω.normal_mark_spans.2.trans_lt hw),
    native_residue_low_factor c hhigh _ hC hCspan⟩

private theorem native_raw_pivot_regular {ω : CornerGluing.MarkedInner}
    (hω : ω.IsLegal) (hhigh : ω.period ≤ (c.top : ℤ)) (m j : ℕ+)
    (hj : (j : ℤ) = (m : ℤ) * ω.period + ω.width) :
    c.residueMap (pderiv j (ω.modifiedGenerator hω m)) ≠ 0 := by
  have hA := (native_residue_normal_factors c hω hhigh).1
  have hAz := (hω.pderiv_normalFactors m j hj).1
  rw [CornerGluing.MarkedInner.modifiedGenerator]
  simp only [pderiv_mul, pderiv_pow, hAz, mul_zero, zero_mul, zero_add, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hA)
    (residue_native_row_probe_cofactor_regular c hω hhigh m j hj)

private theorem native_formal_action_on_raw (index : I → ℕ+)
    (weight : I → OtherField c.top) (k : ℕ) :
    selectedRawAction c index weight (CornerGluing.hh k) =
      ∑ i, if k = ((index i : ℕ+) : ℕ) then weight i else 0 := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, CornerGluing.hh_zero, selectedRawAction, pderiv_one, map_zero,
      mul_zero, Finset.sum_const_zero]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right (Ne.symm (Nat.ne_of_gt (index i).pos))).symm
  let j : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
  have h : (k : ℤ) = (j : ℤ) := rfl
  rw [h, CornerGluing.hh_pnat]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : j = index i
  · have he' : k = (index i : ℕ) := congrArg PNat.val he
    rw [ite_eq_left he', he, pderiv_X_self, map_one, mul_one]
  · have he' : k ≠ (index i : ℕ) := fun he' => he (Subtype.ext he')
    rw [ite_eq_right he', pderiv_X_of_ne he, map_zero, mul_zero]

/-- The actual native auxiliary admits its lawful compensated spectator
even at a driver below the selected span. Solve the raw triangular system
including the selected pivot, then descend by tangency to the actual
charted prime. The raw identity includes the selected terminal coordinate. -/
theorem native_fixed_coarse_spectator_in_original_residue
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal)
    (hhigh : ω.period ≤ (c.top : ℤ))
    {D : CornerGluing.Diagram} (hD : CornerGluing.IsConnectedSkew D)
    (u : ℤ × ℤ) (hChart : ω.compose D = CornerGluing.translate u Y)
    (d : ℕ+) {n : ℕ} (coarse pivot : Fin n → ℕ+)
    (hmono : StrictMono pivot) (hlater : ∀ i, d < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : Set ℕ+) (hcover : ∀ m ∈ s ∪ ↑(CornerGluing.cellSchur D hD.1).vars,
      (m : ℤ) * ω.period + ω.width < (d : ℤ) ∨ m ∈ Set.range coarse) :
    ∃ (weight : Fin n → OtherField c.top)
      (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)),
      (∀ m ∈ s, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
      ∀ k : ℕ, δ (residuePhysicalLetters c k) =
        (if k = (d : ℕ) then 1 else 0) +
          ∑ i : Fin n, if k = (pivot i : ℕ) then weight i else 0 := by
  classical
  let F (m : ℕ+) := ω.modifiedGenerator hω m
  let A : Matrix (Fin n) (Fin n) (OtherField c.top) :=
    fun i j => c.residueMap (pderiv (pivot j) (F (coarse i)))
  let b : Fin n → OtherField c.top := fun i => -c.residueMap (pderiv d (F (coarse i)))
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change c.residueMap (pderiv (pivot j) (F (coarse i))) = 0
    have hzero : pderiv (pivot j) (F (coarse i)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro hj
      have h := hω.modifiedGenerator_var_le (coarse i) (pivot j) hj
      rw [← hphase i] at h
      exact (not_le_of_gt (show (pivot i : ℤ) < (pivot j : ℤ) by exact_mod_cast hmono hij)) h
    rw [hzero, map_zero]
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => native_raw_pivot_regular c hω hhigh _ _ (hphase i)
  let x := A⁻¹ *ᵥ b
  have hx : A *ᵥ x = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let index (i : Option (Fin n)) := i.elim d pivot
  let weight (i : Option (Fin n)) := i.elim 1 x
  have hfix (m : ℕ+) (hm : m ∈ s ∪ ↑(CornerGluing.cellSchur D hD.1).vars) :
      selectedRawAction c index weight (F m) = 0 := by
    rcases hcover m hm with hless | ⟨i, rfl⟩
    · apply Finset.sum_eq_zero
      intro i _
      have hpos : (d : ℤ) ≤ (index i : ℤ) := by
        cases i with
        | none => exact le_rfl
        | some j =>
          change (d : ℤ) ≤ (pivot j : ℤ)
          exact_mod_cast (hlater j).le
      have hz : pderiv (index i) (F m) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars
        exact fun h => (not_le_of_gt (hless.trans_le hpos)) (hω.modifiedGenerator_var_le m _ h)
      rw [hz, map_zero, mul_zero]
    · rw [selectedRawAction, Fintype.sum_option]
      simp only [index, weight, Option.elim_none, Option.elim_some, one_mul]
      have hs : (∑ j : Fin n, x j * c.residueMap (pderiv (pivot j) (F (coarse i)))) =
          (A *ᵥ x) i := by
        change _ = ∑ j, c.residueMap (pderiv (pivot j) (F (coarse i))) * x j
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      rw [hs, hx]
      exact add_neg_cancel _
  obtain ⟨hA, hB, hC⟩ := native_residue_normal_factors c hω hhigh
  have htang := selected_raw_action_tangent_to_native_prime c index weight hω hD u hChart
    (fun j hj => hfix j (Or.inr hj)) (by
      simp only [map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)) (pow_ne_zero _ hC))
  obtain ⟨δ, hδ⟩ := selected_raw_action_descends c index weight htang
  refine ⟨x, δ, fun m hm => (hδ _).trans (hfix m (Or.inl hm)), fun k => ?_⟩
  rw [residuePhysicalLetters, hδ, native_formal_action_on_raw, Fintype.sum_option]
  rfl

/-- Choose the complete finite pivot list from the actual tested probes
and the coarse variables of the actual selected prime. All entries before
the driver vanish and the only possible other entries are physical pivots. -/
theorem native_auxiliary_spectator_family_member
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal)
    (hhigh : ω.period ≤ (c.top : ℤ))
    {D : CornerGluing.Diagram} (hD : CornerGluing.IsConnectedSkew D)
    (u : ℤ × ℤ) (hChart : ω.compose D = CornerGluing.translate u Y)
    (d : ℕ+) (tests : Finset ℕ+)
    (hdr : (d : ℕ) % ω.period.toNat ≠ ω.width) :
    ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ m ∈ tests, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
      δ (residuePhysicalLetters c d) = 1 ∧
      (∀ k < (d : ℕ), δ (residuePhysicalLetters c k) = 0) ∧
      ∀ k : ℕ, k % ω.period.toNat ≠ ω.width →
        δ (residuePhysicalLetters c k) = if k = (d : ℕ) then 1 else 0 := by
  classical
  let p := ω.period.toNat
  have hωp : 0 < ω.period := (Int.natCast_nonneg ω.width).trans_lt hω.2.2.1.2
  have hp' : (p : ℤ) = ω.period := Int.toNat_of_nonneg hωp.le
  have hp : 0 < p := by omega
  have hw : ω.width < p := by
    have h := hω.2.2.1.2
    rw [← hp'] at h
    exact_mod_cast h
  let pos (m : ℕ+) : ℕ+ := ⟨(m : ℕ) * p + ω.width, by
    exact Nat.lt_of_lt_of_le (Nat.mul_pos m.pos hp) (Nat.le_add_right _ _)⟩
  have hpos (m : ℕ+) : (pos m : ℤ) = (m : ℤ) * ω.period + ω.width := by
    change (((m : ℕ) * p + ω.width : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_mul, hp']
  have hmod (m : ℕ+) : (pos m : ℕ) % p = ω.width := by
    change ((m : ℕ) * p + ω.width) % p = _
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw]
  have hmono : StrictMono pos := by
    intro m m' hmm
    change (m : ℕ) * p + ω.width < (m' : ℕ) * p + ω.width
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hmm hp) _
  let S := (tests ∪ (CornerGluing.cellSchur D hD.1).vars).filter fun m => d < pos m
  let coarse := S.orderEmbOfFin rfl
  let pivot := pos ∘ coarse
  have hlater (i : Fin S.card) : d < pivot i :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2
  have hcover (m : ℕ+) (hm : m ∈ (tests : Set ℕ+) ∪ ↑(CornerGluing.cellSchur D hD.1).vars) :
      (m : ℤ) * ω.period + ω.width < (d : ℤ) ∨ m ∈ Set.range coarse := by
    by_cases hh : d < pos m
    · right
      change m ∈ Set.range (S.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union.mpr hm, hh⟩
    · left
      rw [← hpos m]
      have hn : pos m ≠ d := by
        intro he
        apply hdr
        change (d : ℕ) % p = ω.width
        rw [← he, hmod]
      exact_mod_cast lt_of_le_of_ne (le_of_not_gt hh) hn
  obtain ⟨weight, δ, hfix, hraw⟩ := native_fixed_coarse_spectator_in_original_residue
    c hω hhigh hD u hChart d coarse pivot (hmono.comp coarse.strictMono)
    hlater (fun i => hpos (coarse i)) (↑tests : Set ℕ+) hcover
  have hzero (k : ℕ) (hk : ∀ i, k ≠ (pivot i : ℕ)) :
      δ (residuePhysicalLetters c k) = if k = (d : ℕ) then 1 else 0 := by
    rw [hraw, Finset.sum_eq_zero (fun i _ => ite_eq_right (hk i)), add_zero]
  refine ⟨δ, hfix, ?_, ?_, ?_⟩
  · have ht := hzero (d : ℕ) (fun i => ne_of_lt (hlater i))
    exact ht.trans (ite_eq_left rfl)
  · intro k hk
    rw [hzero _ (fun i => ne_of_lt (hk.trans (hlater i))), ite_eq_right (ne_of_lt hk)]
  · intro k hk
    exact hzero k (fun i he => hk (he ▸ hmod (coarse i)))

/-- Complete lawful tests for the shifted auxiliary drivers. A driver
beyond the true auxiliary window is tested by the zero derivation, not by
adjoining a new physical row or column to the auxiliary. -/
theorem native_auxiliary_translated_spectators
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal)
    (hhigh : ω.period ≤ (c.top : ℤ))
    {D : CornerGluing.Diagram} (hD : CornerGluing.IsConnectedSkew D)
    (u : ℤ × ℤ) (hChart : ω.compose D = CornerGluing.translate u Y)
    (start a N : ℕ) (hstart : 0 < start) (hgrid : ω.period.toNat ∣ start)
    (haSeat : a % ω.period.toNat ≠ ω.width) (tests : Finset ℕ+) :
    ∃ δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top),
      ∀ q, ω.period.toNat ∣ q →
        (∀ m ∈ tests, δ q (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
        (∀ k < start + a + q, δ q (residuePhysicalLetters c k) = 0) ∧
        (∀ k < N, k % ω.period.toNat ≠ ω.width →
          δ q (residuePhysicalLetters c k) = if k = start + a + q then 1 else 0) := by
  classical
  have h (q : ℕ) (hq : ω.period.toNat ∣ q) :
      ∃ δ : Derivation ℚ (OtherField c.top) (OtherField c.top),
        (∀ m ∈ tests, δ (c.residueMap (ω.modifiedGenerator hω m)) = 0) ∧
        (∀ k < start + a + q, δ (residuePhysicalLetters c k) = 0) ∧
        (∀ k < N, k % ω.period.toNat ≠ ω.width →
          δ (residuePhysicalLetters c k) = if k = start + a + q then 1 else 0) := by
    by_cases hfit : start + a + q < N
    · let d : ℕ+ := ⟨start + a + q, by omega⟩
      have hphase : (d : ℕ) % ω.period.toNat ≠ ω.width := by
        change (start + a + q) % ω.period.toNat ≠ _
        have h₀ := Nat.mod_eq_zero_of_dvd hgrid
        have hq₀ := Nat.mod_eq_zero_of_dvd hq
        simp only [Nat.add_mod (start + a), Nat.add_mod start, h₀, hq₀, zero_add,
          add_zero, Nat.mod_mod]
        exact haSeat
      obtain ⟨δ, hfix, _, h0, hoff⟩ :=
        native_auxiliary_spectator_family_member c hω hhigh hD u hChart d tests hphase
      exact ⟨δ, hfix, h0, fun k _ hk => hoff k hk⟩
    · refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
      intro k hk _
      exact (ite_eq_right (by omega : k ≠ start + a + q)).symm
  let δ := fun q => if hq : ω.period.toNat ∣ q then Classical.choose (h q hq) else 0
  refine ⟨δ, fun q hq => ?_⟩
  dsimp only [δ]
  rw [dite_eq_left hq]
  exact Classical.choose_spec (h q hq)

end SelectedTangency

end SkewRestorationBash
