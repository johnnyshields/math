/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.EmptySourceMixedAssembly
import SkewPeriodComparison.NilpotentKernel

/-!
# Hall annihilator descent for a supplied ordinary parent

For `lem:active-descent`, the terminal singleton word detects all three
normalizers and the penultimate word detects the inner. The factorization
of the terminal derivative takes place in the complete polynomial ring,
where the kernel is factorially closed. The existing active-generator
argument then applies to the supplied readout, including the vertical
empty reading.
-/

namespace SkewPeriodComparison.ActiveDescent

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor MvPolynomial
open EmptySourceMixedAssembly

noncomputable section

private theorem hallGen_eq_hh (b : ℤ) : hallGen (R := ℚ) b = hh b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]

private theorem hall_deriv_eq (s : ℕ) : hallDerivationR (R := ℚ) s = pDeriv s := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [hallDerivationR_X, pDeriv_X, hallGen_eq_hh]

private theorem killed_mul_factors {s : ℕ} (hs : 0 < s) {a b : Lambda} (ha : a ≠ 0) (hb : b ≠ 0)
    (hk : pDeriv s (a * b) = 0) : pDeriv s a = 0 ∧ pDeriv s b = 0 := by
  simpa only [hall_deriv_eq] using hall_ker_factorially_closed hs ha hb
    (by rwa [hall_deriv_eq])

private theorem killed_of_pow {s n : ℕ} (hs : 0 < s) (hn : 0 < n)
    {a : Lambda} (ha : a ≠ 0) (hk : pDeriv s (a ^ n) = 0) : pDeriv s a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ] at hk
  exact (killed_mul_factors hs (pow_ne_zero _ ha) ha hk).2

private theorem killed_deltaAt {s p : ℕ} (hs : 0 < s) (hp : 0 < p) (n : ℕ)
    {f : Lambda} (hf : pDeriv s f = 0) : pDeriv s (deltaAt p n f) = 0 := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih =>
    rw [deltaAt_succ]
    exact ih (by rw [pDeriv_commute hs hp, hf, map_zero])

private theorem normalized_word {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) (n : ℕ) :
    normalizationFactor ω D * deltaAt ω.period.toNat n (cellSchur (ω.compose D)) =
      xi ω ^ n * modifiedMap ω (removalWord (List.replicate n 1) (shape D)) := by
  have hw := ordinary_diagram_word_action hω ho hD.1 (ν := List.replicate n 1) (by
    intro k hk
    have : k = 1 := List.eq_of_mem_replicate hk
    omega)
  rw [modified_normalization_nonempty hω ho hD.1 hD.2.1] at hw
  have hk : ∀ k ∈ (List.replicate n 1).map (fun m => m * ω.period.toNat),
      pDeriv k (normalizationFactor ω D) = 0 := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
    have hs : m = 1 := List.eq_of_mem_replicate hm
    exact normalization_killed hω D (by omega)
  rw [pDerivWord_mul_of_killed hk] at hw
  simpa [deltaAt, List.map_replicate] using hw

private theorem normalized_top {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) :
    normalizationFactor ω D * deltaAt ω.period.toNat D.card (cellSchur (ω.compose D)) =
      xi ω ^ D.card * C (standardTableauCount D : ℚ) := by
  rw [normalized_word hω ho hD, modified_terminal_word]

private theorem normalized_next {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) :
    normalizationFactor ω D * deltaAt ω.period.toNat (D.card - 1) (cellSchur (ω.compose D)) =
      xi ω ^ (D.card - 1) * C (standardTableauCount D : ℚ) * cellSchur ω.E := by
  rw [normalized_word hω ho hD, modified_penultimate_word ho D hD.2.1, smul_eq_C_mul]
  ring

private theorem terminal_factorization {ω : MarkedInner} (hω : ω.IsReadoutLegal)
    (ho : ω.IsOrdinary) {D : Diagram} (hD : IsConnectedSkew D) :
    deltaAt ω.period.toNat D.card (cellSchur (ω.compose D)) =
      (edgeSign ω 1 : Lambda) ^ D.card * C (standardTableauCount D : ℚ) *
        (normalizerRow ω ^ numRows D * normalizerColumn ω ^ numCols D *
          normalizerDiagonal ω ^ span D) := by
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let a := D.card
  let N := normalizationFactor ω D
  let c := (edgeSign ω 1 : Lambda) ^ a * C (standardTableauCount D : ℚ)
  have hN : N * (A ^ numRows D * B ^ numCols D * Z ^ span D) = A ^ a * B ^ a * Z ^ a := by
    change A ^ (a - numRows D) * B ^ (a - numCols D) * Z ^ (a - span D) *
      (A ^ numRows D * B ^ numCols D * Z ^ span D) = _
    calc
      _ = (A ^ (a - numRows D) * A ^ numRows D) *
          (B ^ (a - numCols D) * B ^ numCols D) *
          (Z ^ (a - span D) * Z ^ span D) := by ring
      _ = _ := by
        rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel (Corner.numRows_le_card D),
          Nat.sub_add_cancel (Corner.numCols_le_card D), Nat.sub_add_cancel (Corner.span_le_card D)]
  apply mul_left_cancel₀ (normalization_ne_zero hω D)
  rw [normalized_top hω ho hD, xi_factor_normalizers hω ho]
  change ((edgeSign ω 1 : Lambda) * A * B * Z) ^ a * C (standardTableauCount D : ℚ) =
    N * (c * (A ^ numRows D * B ^ numCols D * Z ^ span D))
  calc
    _ = c * (A ^ a * B ^ a * Z ^ a) := by simp only [mul_pow, c]; ring
    _ = _ := by rw [← hN]; ring

/-- For any one positive Hall harmonic, parent annihilation forces the
inner, all ordinary normalizers, and every active image in the supplied
readout to be annihilated. The actual outer is connected and may be a
singleton; either empty gauge is included. -/
theorem active_descent_at {ω : MarkedInner} (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 0 < s)
    (hPar : pDeriv s (cellSchur (ω.compose D)) = 0) :
    pDeriv s (cellSchur ω.E) = 0 ∧
    pDeriv s (normalizerRow ω) = 0 ∧ pDeriv s (normalizerColumn ω) = 0 ∧
    pDeriv s (normalizerDiagonal ω) = 0 ∧
    pDeriv s (normalizationFactor ω D) = 0 ∧ pDeriv s (fullNormalizer ω D) = 0 ∧
    ∀ j : ℕ+, j ∈ (powerSumEquiv.symm (cellSchur D)).vars →
      pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  let A := normalizerRow ω
  let B := normalizerColumn ω
  let Z := normalizerDiagonal ω
  let a := D.card
  let N := normalizationFactor ω D
  let e : Lambda := (edgeSign ω 1 : ℤ)
  let c : Lambda := C (standardTableauCount D : ℚ)
  have hp : 0 < ω.period.toNat := SkewMarkedFactor.readout_period_pos hω
  obtain ⟨hA₀, hB₀, hZ₀⟩ := normalizers_ne_zero hω
  have he₀ : e ≠ 0 := edgeSign_ne_zero ω 1
  have hc₀ : c ≠ 0 := C_ne_zero.mpr (tableau_scalar_ne_zero D)
  have he : pDeriv s e = 0 := by simp [e]
  have hc : pDeriv s c = 0 := by simp [c]
  have hT := killed_deltaAt hs hp a hPar
  rw [terminal_factorization hω ho hD] at hT
  change pDeriv s ((e ^ a * c) * ((A ^ numRows D * B ^ numCols D) * Z ^ span D)) = 0 at hT
  have hAB₀ : A ^ numRows D * B ^ numCols D ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hA₀) (pow_ne_zero _ hB₀)
  have hZp₀ : Z ^ span D ≠ 0 := pow_ne_zero _ hZ₀
  have hABZ := (killed_mul_factors hs (mul_ne_zero (pow_ne_zero _ he₀) hc₀)
    (mul_ne_zero hAB₀ hZp₀) hT).2
  obtain ⟨hAB, hZp⟩ := killed_mul_factors hs hAB₀ hZp₀ hABZ
  obtain ⟨hAp, hBp⟩ := killed_mul_factors hs (pow_ne_zero _ hA₀) (pow_ne_zero _ hB₀) hAB
  have hr : 0 < numRows D := Finset.card_pos.mpr (hD.2.1.image Prod.fst)
  have hcol : 0 < numCols D := by
    rw [numCols_eq_card_image_snd]
    exact Finset.card_pos.mpr (hD.2.1.image Prod.snd)
  have hspan : 0 < span D := Finset.card_pos.mpr (hD.2.1.image content)
  have hA : pDeriv s A = 0 := killed_of_pow hs hr hA₀ hAp
  have hB : pDeriv s B = 0 := killed_of_pow hs hcol hB₀ hBp
  have hZ : pDeriv s Z = 0 := killed_of_pow hs hspan hZ₀ hZp
  have hN : pDeriv s N = 0 := by
    unfold N normalizationFactor
    exact derivation_eq_zero_mul
      (derivation_eq_zero_mul (derivation_eq_zero_pow hA _) (derivation_eq_zero_pow hB _))
      (derivation_eq_zero_pow hZ _)
  have hxi : pDeriv s (xi ω) = 0 := by
    rw [xi_factor_normalizers hω ho]
    exact derivation_eq_zero_mul (derivation_eq_zero_mul (derivation_eq_zero_mul he hA) hB) hZ
  have hU := killed_deltaAt hs hp (a - 1) hPar
  have hK := derivation_eq_zero_mul hN hU
  change pDeriv s (normalizationFactor ω D * deltaAt ω.period.toNat (D.card - 1)
    (cellSchur (ω.compose D))) = 0 at hK
  rw [normalized_next hω ho hD, Derivation.leibniz,
    derivation_eq_zero_mul (derivation_eq_zero_pow hxi _) hc] at hK
  simp only [smul_eq_mul, mul_zero, add_zero] at hK
  have hE : pDeriv s (cellSchur ω.E) = 0 := (mul_eq_zero.mp hK).resolve_left
    (mul_ne_zero (pow_ne_zero _ (xi_ne_zero hω ho)) hc₀)
  have hsign : pDeriv s (ooSigma ω) = 0 := by unfold ooSigma; split <;> simp
  have hχ : pDeriv s (ooChi ω) = 0 := derivation_eq_zero_mul hsign hxi
  have hf : pDeriv s (fullNormalizer ω D) = 0 := by
    unfold fullNormalizer
    exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _) hN
  have hΦ : pDeriv s (compositionMap ω (cellSchur D)) = 0 := by
    rw [supplied_normalization hω hD]
    exact derivation_eq_zero_mul hf hPar
  exact ⟨hE, hA, hB, hZ, hN, hf,
    active_of_readout hω ho hs (isWeightedHomogeneous_cellSchur hD.1) hχ hΦ⟩

private theorem pderiv_zero_iff_not_active (f : Lambda) (j : ℕ+) :
    MvPolynomial.pderiv j f = 0 ↔ j ∉ f.vars := by
  refine ⟨fun h hj => ?_, MvPolynomial.pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).mp hj
  let m := d - Finsupp.single j 1
  have hle : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hjd))
  have hm : m + Finsupp.single j 1 = d := tsub_add_cancel_of_le hle
  have he := congrArg (fun Q : Lambda => Q.coeff m) h
  change (MvPolynomial.pderiv j f).coeff m = (0 : Lambda).coeff m at he
  rw [coeff_pderiv, hm] at he
  have hz : (0 : Lambda).coeff m = 0 := by simp
  rw [hz] at he
  exact mul_ne_zero (mem_support_iff.mp hd) (by positivity) he

private theorem hall_zero_iff_not_active (f : Lambda) (j : ℕ+) :
    pDeriv j f = 0 ↔ j ∉ (powerSumEquiv.symm f).vars := by
  let Q := powerSumEquiv.symm f
  have h : pDeriv j f = powerSumEquiv (C (j : ℚ) * MvPolynomial.pderiv j Q) := by
    rw [← pDeriv_powerSumEquiv, powerSumEquiv.apply_symm_apply]
  rw [h, map_eq_zero_iff _ powerSumEquiv.injective]
  have hC : C (j : ℚ) ≠ (0 : Lambda) := C_ne_zero.mpr (by exact_mod_cast j.ne_zero)
  rw [mul_eq_zero, or_iff_right hC]
  exact pderiv_zero_iff_not_active Q j

/-- The vertical adjustment changes signs but preserves the active
power-sum indices. This holds before making any chart comparison. -/
theorem adjusted_outer_active_iff (χ : Chart) (j : ℕ+) :
    j ∈ (powerSumEquiv.symm (adjustedOuter χ)).vars ↔
      j ∈ (powerSumEquiv.symm (cellSchur χ.D)).vars := by
  unfold adjustedOuter
  by_cases hb : χ.ω.case = .b
  · rw [ite_eq_left hb, ← not_iff_not,
      ← hall_zero_iff_not_active, ← hall_zero_iff_not_active, pDeriv_schurInvolution j.pos,
      mul_eq_zero, or_iff_right (pow_ne_zero _ (by simp)), map_eq_zero_iff _ schurInvolution_involutive.injective]
  · rw [ite_eq_right hb]

/-- `lem:active-descent` on positive multiples of the given Hall harmonic,
with the parent and images taken in the supplied chart readout. -/
theorem active_descent {χ : Chart} (hχ : χ.IsProperOrdinary) {s : ℕ} (hs : 0 < s)
    (hPar : ∀ k : ℕ, 0 < k → pDeriv (k * s) (cellSchur χ.parent) = 0) :
    ∀ k : ℕ, 0 < k →
      pDeriv (k * s) (cellSchur χ.ω.E) = 0 ∧
      pDeriv (k * s) (normalizerRow χ.ω) = 0 ∧ pDeriv (k * s) (normalizerColumn χ.ω) = 0 ∧
      pDeriv (k * s) (normalizerDiagonal χ.ω) = 0 ∧
      pDeriv (k * s) (normalizationFactor χ.ω χ.D) = 0 ∧
      pDeriv (k * s) (fullNormalizer χ.ω χ.D) = 0 ∧
      ∀ j : ℕ+, j ∈ (powerSumEquiv.symm (cellSchur χ.D)).vars →
        pDeriv (k * s) (compositionMap χ.ω (pPoly j)) = 0 := by
  intro k hk
  exact active_descent_at hχ.1.2.2.2 hχ.2 hχ.1.1 (Nat.mul_pos hk hs) (hPar k hk)

end
end SkewPeriodComparison.ActiveDescent
