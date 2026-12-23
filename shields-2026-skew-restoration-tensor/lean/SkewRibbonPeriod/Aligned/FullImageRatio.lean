-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageRatio.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageRatio.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageRatio.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.Covariance
import SkewMarkedFactor.FactorRecovery
import SkewRibbonPeriod.Aligned.FullImageAlgebra
import SkewRibbonPeriod.Aligned.GenSpan
import SkewRibbonPeriod.Faithful.Faithful

/-!
# The terminal ratio of the coarse source through the fine row map

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the equation
`eq:ratio-readout`, for an ordinary source and an ordinary fine mark.

Let `F = D ∘_ω E` be an ordinary source of period `p = k q`, `|D| = M`, and `H = C ∘_η U` a
Schur-equal composition through a legal ordinary fine mark of period `q`.  Put
`T_i = δ_k^i s_C`.  Hall covariance of the fine row map `Φ_η` and the terminal and penultimate
derivatives of the source give
`ξ_s · Φ_η(T_{M-1}) = (σ ξ_η^k) · s_E · Φ_η(T_M)`,
where `ξ_s = δ_p s_E` and `ξ_η = δ_q s_U`: the ratio `Φ_η(T_{M-1}/T_M)` equals `σ ξ_η^k s_E / ξ_s`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- A repeated derivative passes a killed factor. -/
theorem deltaAt_mul_killed {p : ℕ} {a : Lambda} (ha : pDeriv p a = 0) (n : ℕ) (f : Lambda) :
    deltaAt p n (a * f) = a * deltaAt p n f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [deltaAt_succ, deltaAt_succ, Derivation.leibniz, ha]
    simp only [smul_eq_mul, mul_zero, add_zero]
    exact ih _

/-- Repeated Hall covariance of the fine row map. -/
theorem deltaAt_compositionMap {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {k : ℕ}
    (hk : 1 ≤ k) (i : ℕ) (f : Lambda) :
    deltaAt (k * η.period.toNat) i (compositionMap η f) =
      (ordinarySign η k * xi η ^ k) ^ i * compositionMap η (deltaAt k i f) := by
  have hkill : pDeriv (k * η.period.toNat) (ordinarySign η k * xi η ^ k) = 0 := by
    have hs : pDeriv (k * η.period.toNat) (ordinarySign η k) = 0 := by
      unfold ordinarySign
      split_ifs <;> simp
    have hx : pDeriv (k * η.period.toNat) (xi η ^ k) = 0 :=
      derivation_eq_zero_pow (xi_killed hη.readoutLegal ho (by omega)) _
    exact derivation_eq_zero_mul hs hx
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [deltaAt_succ, ordinary_hall_covariance hη ho hk f, deltaAt_mul_killed hkill, ih,
      deltaAt_succ]
    ring


/-- **`eq:ratio-readout`, ordinary source and ordinary fine mark.**  With `p = k q`, `M = |D|` and
`T_i = δ_k^i s_C`:
`ξ_s Φ_η(T_{M-1}) = (σ ξ_η^k) s_E Φ_η(T_M)`. -/
theorem ratio_identity {χ : Chart} (hχ : χ.IsProperOrdinary) {η : MarkedInner} (hη : η.IsLegal)
    (ho : η.IsOrdinary) {C : Diagram} (hC : IsConnectedSkew C) {k : ℕ} (hk : 1 ≤ k)
    (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) :
    xi χ.ω * compositionMap η (deltaAt k (χ.D.card - 1) (cellSchur C)) =
      (ordinarySign η k * xi η ^ k) * cellSchur χ.ω.E *
        compositionMap η (deltaAt k χ.D.card (cellSchur C)) := by
  have hM : 1 ≤ χ.D.card := Finset.card_pos.2 hχ.1.1.2.1
  obtain ⟨m, hm⟩ : ∃ m, χ.D.card = m + 1 := ⟨χ.D.card - 1, by omega⟩
  set c : Lambda := ordinarySign η k * xi η ^ k with hc
  have hc0 : c ≠ 0 := by
    have h1 : ordinarySign η k ≠ 0 := by
      unfold ordinarySign; split_ifs <;> simp
    exact mul_ne_zero h1 (pow_ne_zero _ (xi_ne_zero hη.readoutLegal ho))
  -- the fine normalizer is killed by `δ_p`
  have hNf : fullNormalizer η C = normalizationFactor η C := by
    unfold fullNormalizer
    rw [signExponent_ordinary ho]; simp
  have hNk : pDeriv (k * η.period.toNat) (fullNormalizer η C) = 0 := by
    rw [hNf]; exact normalization_killed hη.readoutLegal C (by omega)
  have hfine : ∀ i : ℕ, fullNormalizer η C *
      deltaAt (χ.period.toNat) i (cellSchur χ.parent) =
        c ^ i * compositionMap η (deltaAt k i (cellSchur C)) := by
    intro i
    rw [hper, ← deltaAt_compositionMap hη ho hk, compositionMap_cellSchur hη hC,
      deltaAt_mul_killed hNk, hs]
  have hT := normalized_terminal hχ
  have hP := normalized_penultimate hχ
  have hNs : normalizationFactor χ.ω χ.D ≠ 0 := normalization_ne_zero hχ.1.2.2.2 χ.D
  rw [hm] at hT hP ⊢
  simp only [Nat.add_sub_cancel] at hP ⊢
  have key : xi χ.ω * deltaAt χ.period.toNat m (cellSchur χ.parent) =
      cellSchur χ.ω.E * deltaAt χ.period.toNat (m + 1) (cellSchur χ.parent) := by
    apply mul_left_cancel₀ hNs
    linear_combination xi χ.ω * hP - cellSchur χ.ω.E * hT
  have h1 := hfine m
  have h2 := hfine (m + 1)
  have hcm : c ^ m ≠ 0 := pow_ne_zero _ hc0
  apply mul_left_cancel₀ hcm
  calc c ^ m * (xi χ.ω * compositionMap η (deltaAt k m (cellSchur C)))
      = xi χ.ω * (fullNormalizer η C * deltaAt χ.period.toNat m (cellSchur χ.parent)) := by
        rw [h1]; ring
    _ = cellSchur χ.ω.E * (fullNormalizer η C *
          deltaAt χ.period.toNat (m + 1) (cellSchur χ.parent)) := by
        linear_combination fullNormalizer η C * key
    _ = c ^ m * (c * cellSchur χ.ω.E * compositionMap η (deltaAt k (m + 1) (cellSchur C))) := by
        rw [h2]; ring


/-- The derivative `ξ = δ_q s_E` involves only generators below the period. -/
theorem xi_mem_supported {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) :
    xi η ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
  obtain ⟨h1, h2, h3⟩ := normalizers_mem_supported hη
  rw [xi_factor_normalizers hη.readoutLegal ho]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ h1) h2) h3
  exact Subalgebra.intCast_mem _ _

/-- A connected inner's function does not divide `ξ`: its generator span is `q + w ≥ q`, whereas `ξ`
involves only generators below `q`. -/
theorem not_dvd_xi {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) :
    ¬ cellSchur η.E ∣ xi η := by
  have hxi0 : xi η ≠ 0 := xi_ne_zero hη.readoutLegal ho
  have hsp : genSpan (xi η) < η.period.toNat := by
    have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
    refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hq.ne')
    have := mem_supported.1 (xi_mem_supported hη ho) (Finset.mem_coe.2 hk)
    simp only [Set.mem_ofPred_eq] at this
    exact Nat.le_pred_of_lt this
  have hE : IsConnectedSkew η.E := hη.1.1
  have hL : (span η.E : ℕ) ≥ η.period.toNat := by
    have h := hη.1.span_eq
    have hp := hη.period_pos
    have hw := hη.2.2.1.1
    omega
  set L : ℕ+ := ⟨span η.E, by omega⟩ with hLdef
  have hdeg : degreeOf L (cellSchur η.E) = 1 :=
    SkewRibbonPeriod.degreeOf_cellSchur_span hE L rfl
  have hmem : L ∈ (cellSchur η.E).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hdeg]; exact one_ne_zero
  have hge : (span η.E : ℕ) ≤ genSpan (cellSchur η.E) := le_genSpan hmem
  exact not_dvd_of_genSpan_lt hxi0 (by omega)


/-- The function of a connected diagram is irreducible. -/
theorem irreducible_cellSchur_connected {D : Diagram} (hD : IsConnectedSkew D) :
    Irreducible (cellSchur D) := by
  rw [cellSchur_of_isConnectedSkew hD]
  exact irreducible_schur _ _

/-- **The source function divides the image of the penultimate coarse word.**  In the situation of
`ratio_identity`, `s_E ∣ Φ_η(δ_k^{M-1} s_C)`: the prime `s_E` divides
`ξ_s Φ_η(T_{M-1})` but not `ξ_s`. -/
theorem source_dvd_image {χ : Chart} (hχ : χ.IsProperOrdinary) {η : MarkedInner}
    (hωl : χ.ω.IsLegal) (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram}
    (hC : IsConnectedSkew C) {k : ℕ} (hk : 1 ≤ k)
    (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) :
    cellSchur χ.ω.E ∣ compositionMap η (deltaAt k (χ.D.card - 1) (cellSchur C)) := by
  have hprime : Prime (cellSchur χ.ω.E) :=
    (irreducible_cellSchur_connected hωl.1.1).prime
  have hid := ratio_identity hχ hη ho hC hk hper hs
  have hd : cellSchur χ.ω.E ∣ xi χ.ω *
      compositionMap η (deltaAt k (χ.D.card - 1) (cellSchur C)) := by
    rw [hid]
    exact (dvd_mul_left _ _).mul_right _
  exact (hprime.dvd_or_dvd hd).resolve_left (not_dvd_xi hωl hχ.2)


/-- The last coarse word has nonzero image under the fine row map. -/
theorem terminal_image_ne_zero {χ : Chart} (hχ : χ.IsProperOrdinary) {η : MarkedInner}
    (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram} (hC : IsConnectedSkew C) {k : ℕ}
    (hk : 1 ≤ k) (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) :
    compositionMap η (deltaAt k χ.D.card (cellSchur C)) ≠ 0 := by
  have hNf : fullNormalizer η C = normalizationFactor η C := by
    unfold fullNormalizer
    rw [signExponent_ordinary ho]; simp
  have hNk : pDeriv (k * η.period.toNat) (fullNormalizer η C) = 0 := by
    rw [hNf]; exact normalization_killed hη.readoutLegal C (by omega)
  have hfine : fullNormalizer η C * deltaAt χ.period.toNat χ.D.card (cellSchur χ.parent) =
      (ordinarySign η k * xi η ^ k) ^ χ.D.card *
        compositionMap η (deltaAt k χ.D.card (cellSchur C)) := by
    rw [hper, ← deltaAt_compositionMap hη ho hk, compositionMap_cellSchur hη hC,
      deltaAt_mul_killed hNk, hs]
  have hA := ordinary_terminal_ne_zero hχ
  have hNf0 : fullNormalizer η C ≠ 0 := by
    rw [hNf]; exact normalization_ne_zero hη.readoutLegal C
  intro h0
  rw [h0, mul_zero] at hfine
  exact mul_ne_zero hNf0 hA hfine

/-- **The reduced source identity.**  There are relatively prime `P`, `G` in `Λ` with
`Φ_η(P) ξ_s = (σ ξ_η^k) s_E Φ_η(G)` and `Φ_η(G) ≠ 0`: the coprime reduction of
`(δ_k^{M-1} s_C, δ_k^M s_C)`. -/
theorem reduced_identity {χ : Chart} (hχ : χ.IsProperOrdinary) {η : MarkedInner}
    (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram} (hC : IsConnectedSkew C) {k : ℕ}
    (hk : 1 ≤ k) (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) :
    ∃ P G : Lambda, IsRelPrime P G ∧ compositionMap η G ≠ 0 ∧
      xi χ.ω * compositionMap η P =
        (ordinarySign η k * xi η ^ k) * cellSchur χ.ω.E * compositionMap η G ∧
      (∃ c : Lambda, deltaAt k (χ.D.card - 1) (cellSchur C) = c * P ∧
        deltaAt k χ.D.card (cellSchur C) = c * G) := by
  have hne := terminal_image_ne_zero hχ hη ho hC hk hper hs
  have hb : deltaAt k χ.D.card (cellSchur C) ≠ 0 := fun h => hne (by rw [h, map_zero])
  obtain ⟨P, G, c, hPG, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (deltaAt k (χ.D.card - 1) (cellSchur C)) (deltaAt k χ.D.card (cellSchur C)) hb
  have hid := ratio_identity hχ hη ho hC hk hper hs
  rw [← h1, ← h2, map_mul, map_mul] at hid
  rw [← h2, map_mul] at hne
  have hc0 : compositionMap η c ≠ 0 := left_ne_zero_of_mul hne
  have hG0 : compositionMap η G ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨P, G, hPG, hG0, ?_, c, h1.symm, h2.symm⟩
  apply mul_left_cancel₀ hc0
  linear_combination hid

end SkewRibbonPeriod
