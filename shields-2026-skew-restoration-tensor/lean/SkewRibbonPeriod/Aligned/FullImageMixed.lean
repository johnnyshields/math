-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageMixed.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageRatio
import SkewMarkedFactor.MixedReadout

/-!
# The full-image ratio for the cases with a mixed mark

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): an ordinary
source paired with a mixed fine mark is incompatible, since the nonzero terminal Hall word of the
source contradicts the Hall zero of the fine row map.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- **An ordinary source with a mixed fine mark is impossible.**  The fine row map kills every Hall
derivative `δ_{kq}` and its normalizer is killed by it, so the whole fine function `s_H` is killed by
`δ_p`; the ordinary source has a nonzero terminal Hall word. -/
theorem ordinary_source_mixed_fine_false {χ : Chart} (hχ : χ.IsProperOrdinary) {η : MarkedInner}
    (hη : η.IsLegal) (hm : η.case.IsMixed) {C : Diagram} (hC : IsConnectedSkew C) {k : ℕ}
    (hk : 1 ≤ k) (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) : False := by
  have hN0 := fullNormalizer_ne_zero hη C
  have hNk : pDeriv (k * η.period.toNat) (fullNormalizer η C) = 0 := by
    unfold fullNormalizer
    refine derivation_eq_zero_mul ?_ (normalization_killed hη.readoutLegal C (by omega))
    refine derivation_eq_zero_pow ?_ _
    simp
  have hz := mixed_hall_zero hη hm hk (cellSchur C)
  rw [compositionMap_cellSchur hη hC, Derivation.leibniz, hNk] at hz
  simp only [smul_eq_mul, mul_zero, add_zero] at hz
  have hsH : pDeriv (k * η.period.toNat) (cellSchur (η.compose C)) = 0 :=
    (mul_eq_zero.mp hz).resolve_left hN0
  have hM : 1 ≤ χ.D.card := Finset.card_pos.2 hχ.1.1.2.1
  obtain ⟨m, hmc⟩ : ∃ m, χ.D.card = m + 1 := ⟨χ.D.card - 1, by omega⟩
  have hT := ordinary_terminal_ne_zero hχ
  rw [hmc, deltaAt_succ, hper, hs, hsH] at hT
  exact hT (by simp)

theorem wWord_replicate (q a : ℕ) : ∀ (j : ℕ) (f : Lambda),
    wWord q (List.replicate j a) f = (wDeriv (a * q))^[j] f
  | 0, f => rfl
  | j + 1, f => by
    rw [List.replicate_succ, wWord_cons, Function.iterate_succ_apply]
    exact wWord_replicate q a j _

/-- **The terminal ratio of a mixed source through any covariant fine map**
(`eq:ratio-readout`, mixed source).  The source is a positive-phase mixed mark in case `(d)` with a
ribbon outer `D` of `M` cells, of period `p = k q`.  The fine map `Φ` (the complete row map of a
legal mark of period `q`, with normalizer `N` and `V`-covariance factor `χ_f`, either mixed or
ordinary) satisfies `V_{jq} Φ = χ_f^j Φ (p_f V_j + ρ_f δ_j)` and `N s_F = Φ(s_C)`.  With
`T_i` the `i`-fold word `(p_f V_k + ρ_f δ_k)^i s_C`:
`ρ_s χ_s Φ(T_{M-1}) = χ_f^k s_E Φ(T_M)`. -/
theorem mixed_source_ratio {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    {q k : ℕ} (hk : 1 ≤ k) (hper : ω.period.toNat = k * q)
    (Φ : Lambda →ₐ[ℚ] Lambda) (χf N : Lambda) (hχf : VKilled q χf) (hN : VKilled q N)
    (hχ0 : χf ≠ 0) (pf ρf : ℚ)
    (hcov : ∀ j : ℕ, 1 ≤ j → ∀ f : Lambda,
      wDeriv (j * q) (Φ f) = χf ^ j * Φ (mixedOp pf ρf j f))
    (sC : Lambda) (hNP : N * cellSchur (ω.compose D) = Φ sC) :
    C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        Φ (mixedWord pf ρf (List.replicate (D.card - 1) k) sC) =
      χf ^ k * cellSchur ω.E * Φ (mixedWord pf ρf (List.replicate D.card k) sC) := by
  obtain ⟨κ, -, -, -, -, hratio, -⟩ := mixed_chain hω hd hph hlt hD
  rw [wDeriv_period_inner hω hd hph hlt] at hratio
  have hM : 1 ≤ D.card := hD.1.2.1.card_pos
  obtain ⟨m, hm⟩ : ∃ m, D.card = m + 1 := ⟨D.card - 1, by omega⟩
  rw [hm] at hratio ⊢
  simp only [Nat.add_sub_cancel] at hratio ⊢
  have hfine : ∀ j : ℕ, N * (wDeriv ω.period.toNat)^[j] (cellSchur (ω.compose D)) =
      χf ^ (k * j) * Φ (mixedWord pf ρf (List.replicate j k) sC) := by
    intro j
    have := wWord_cov q pf ρf Φ χf N hχf hN hcov (List.replicate j k)
      (fun a ha => by rw [List.eq_of_mem_replicate ha]; omega) sC (cellSchur (ω.compose D)) 1
      (VKilled.one q) (by rw [one_mul, hNP])
    rw [wWord_replicate, ← hper, one_mul, List.sum_replicate, smul_eq_mul, mul_comm j k] at this
    exact this
  have h1 := hfine m
  have h2 := hfine (m + 1)
  have hc : χf ^ (k * m) ≠ 0 := pow_ne_zero _ hχ0
  apply mul_left_cancel₀ hc
  have e : χf ^ (k * (m + 1)) = χf ^ (k * m) * χf ^ k := by rw [← pow_add]; ring_nf
  calc χf ^ (k * m) * (C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        Φ (mixedWord pf ρf (List.replicate m k) sC))
      = N * (wDeriv ω.period.toNat)^[m] (cellSchur (ω.compose D)) *
          (C (((s - t : ℤ) : ℚ)) * mixedChi ω) := by rw [h1]; ring
    _ = N * (wDeriv ω.period.toNat)^[m + 1] (cellSchur (ω.compose D)) * cellSchur ω.E := by
        linear_combination N * hratio
    _ = χf ^ (k * m) * (χf ^ k * cellSchur ω.E *
          Φ (mixedWord pf ρf (List.replicate (m + 1) k) sC)) := by
        rw [h2, e]; ring

/-- **Mixed source, mixed fine mark.**  `ρ_s χ_s Φ_η(T_{M-1}) = χ_η^k s_E Φ_η(T_M)` with
`T_i = (q V_k + ρ_η δ_k)^i s_C`, `ρ_η = s' - t'` the phase difference of the case-`(d)` form of `η`. -/
theorem mixed_source_ratio_mixed {ω η : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    (hη : η.IsLegal) (hm : η.case.IsMixed) {s' t' : ℤ} (hph' : η.dForm.IsPhases s' t')
    {Cd : Diagram} (hC : IsConnectedSkew Cd) {k : ℕ} (hk : 1 ≤ k)
    (hper : ω.period.toNat = k * η.period.toNat)
    (hs : cellSchur (ω.compose D) = cellSchur (η.compose Cd)) :
    MvPolynomial.C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        compositionMap η (mixedWord (η.period : ℚ) ((s' - t' : ℤ) : ℚ)
          (List.replicate (D.card - 1) k) (cellSchur Cd)) =
      mixedChi η ^ k * cellSchur ω.E * compositionMap η (mixedWord (η.period : ℚ)
        ((s' - t' : ℤ) : ℚ) (List.replicate D.card k) (cellSchur Cd)) :=
  mixed_source_ratio hω hd hph hlt hD hk hper (compositionMap η) (mixedChi η)
    (fullNormalizer η Cd) (vKilled_mixedChi hη) (vKilled_fullNormalizer hη Cd)
    (mixedChi_ne_zero hη) (η.period : ℚ) ((s' - t' : ℤ) : ℚ)
    (fun j hj f => mixed_covariance hη hm hph' hj f) (cellSchur Cd)
    (by rw [hs]; exact (compositionMap_cellSchur hη hC).symm)

/-- **Mixed source, ordinary fine mark in case `(a)`.**  The same identity with the fine factor
`ξ_η` and the offset `θ_η`. -/
theorem mixed_source_ratio_ordinary {ω η : MarkedInner} (hω : ω.IsLegalNonempty) (hd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) (hlt : t < s) {D : Diagram} (hD : IsRibbon D)
    (hη : η.IsLegal) (ha : η.case = .a) {Cd : Diagram} (hC : IsConnectedSkew Cd) {k : ℕ}
    (hk : 1 ≤ k) (hper : ω.period.toNat = k * η.period.toNat)
    (hs : cellSchur (ω.compose D) = cellSchur (η.compose Cd)) :
    MvPolynomial.C (((s - t : ℤ) : ℚ)) * mixedChi ω *
        compositionMap η (mixedWord (η.period : ℚ) ((ordTheta η : ℤ) : ℚ)
          (List.replicate (D.card - 1) k) (cellSchur Cd)) =
      xi η ^ k * cellSchur ω.E * compositionMap η (mixedWord (η.period : ℚ)
        ((ordTheta η : ℤ) : ℚ) (List.replicate D.card k) (cellSchur Cd)) := by
  have ho : η.IsOrdinary := by
    unfold SkewGluing.MarkedInner.IsOrdinary
    rw [ha]; simp [AttachCase.IsMixed]
  have hx : VKilled η.period.toNat (xi η) := by
    rw [xi_factor_normalizers hη.readoutLegal ho]
    obtain ⟨hA, hB, hC'⟩ := vKilled_normalizers hη
    have hint : VKilled η.period.toNat ((edgeSign η 1 : ℤ) : Lambda) := fun a _ => by simp
    exact ((hint.mul hA).mul hB).mul hC'
  have hNf : fullNormalizer η Cd = normalizationFactor η Cd := by
    unfold fullNormalizer
    rw [signExponent_ordinary ho]; simp
  have hN : VKilled η.period.toNat (fullNormalizer η Cd) := vKilled_fullNormalizer hη Cd
  exact mixed_source_ratio hω hd hph hlt hD hk hper (compositionMap η) (xi η)
    (fullNormalizer η Cd) hx hN (xi_ne_zero hη.readoutLegal ho) (η.period : ℚ)
    ((ordTheta η : ℤ) : ℚ)
    (fun j hj f => ordinary_weighted_covariance_a hη ha hj f) (cellSchur Cd)
    (by rw [hs]; exact (compositionMap_cellSchur hη hC).symm)

end SkewRibbonPeriod
