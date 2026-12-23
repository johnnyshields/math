-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageCoprime.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageCoprime.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageCoprime.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.PivotFreeDivisor
import SkewRibbonPeriod.Aligned.FullImageDegree
import SkewRibbonPeriod.Faithful.FreshCoefficient

/-!
# The cofactor of `s_E` in the image of the reduced numerator is pivot-free

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

In the situation of `reduced_identity`, write `Φ_η(P) = s_E · c`.  Any common divisor of `Φ_η(P)`
and `Φ_η(G)` is pivot-free (`pivot_free_of_common_divisor`); dividing it out leaves relatively prime
`a'`, `b'` with `a' ξ_s = r s_E b'`, so `b' ∣ ξ_s`, and `a'` is `s_E` times a divisor of the low
factor `r`.  Hence `c` involves no pivot `h_{jq+u}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- A common divisor of the fine row-map images of two relatively prime polynomials is free of
every pivot. -/
theorem image_common_divisor_pivot_free {η : MarkedInner} (hη : η.IsLegal) {P G f : Lambda}
    (hPG : IsRelPrime P G) (hfP : f ∣ compositionMap η P) (hfG : f ∣ compositionMap η G)
    (j₀ : ℕ+) : f.degreeOf (pv (periodPNat η hη) η.width j₀) = 0 := by
  have hfresh := fresh_pivot_coefficient hη
  choose c d x hx hΦ hc0 hcl hdl using hfresh
  have hxpv : ∀ j, x j = pv (periodPNat η hη) η.width j := fun j =>
    PNat.eq (by simp [pv_coe, periodPNat_coe, hx j])
  have hform : ∀ F : Lambda, compositionMap η F =
      aeval (fun j => c j * X (pv (periodPNat η hη) η.width j) + d j) F := by
    intro F
    have h1 : compositionMap η = aeval (fun j => compositionMap η (X j)) :=
      MvPolynomial.aeval_unique (compositionMap η)
    have h2 : (fun j => compositionMap η (X j)) =
        fun j => c j * X (pv (periodPNat η hη) η.width j) + d j := by
      funext j; rw [hΦ j, hxpv j]
    rw [← h2, ← h1]
  rw [hform] at hfP hfG
  refine pivot_free_of_common_divisor (periodPNat η hη) η.width c d hc0
    (fun j => hcl j) (fun j => ?_) hPG hfP hfG j₀
  refine supported_mono (fun k hk => ?_) (hdl j)
  rw [hxpv j] at hk
  exact hk

theorem ordinarySign_mem_supported (η : MarkedInner) (k : ℕ) {d : ℕ} :
    ordinarySign η k ∈ supported ℚ {j : ℕ+ | (j : ℕ) < d} := by
  unfold ordinarySign
  split_ifs
  · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
  · exact Subalgebra.one_mem _

/-- **The cofactor of `s_E` in `Φ_η(P)` is pivot-free.**  With the top pivot `L = N_E = R q + u`:
there are relatively prime `P`, `G` with `Φ_η(G) ≠ 0` and `Φ_η(P) = s_E · c`, where `c` involves no
pivot `h_{jq+u}`. -/
theorem phi_cofactor_pivot_free {χ : Chart} (hχ : χ.IsProperOrdinary) (hωl : χ.ω.IsLegal)
    {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram}
    (hC : IsConnectedSkew C) {k : ℕ} (hk : 1 ≤ k)
    (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) (R : ℕ+)
    (hR : span χ.ω.E = pv (periodPNat η hη) η.width R) :
    ∃ P G c : Lambda, IsRelPrime P G ∧ compositionMap η G ≠ 0 ∧
      compositionMap η P = cellSchur χ.ω.E * c ∧ c ≠ 0 ∧
      ∀ j : ℕ+, c.degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
  obtain ⟨P, G, hPG, hG0, hid, -⟩ := reduced_identity hχ hη ho hC hk hper hs
  obtain ⟨a', b', c', hrel, h1, h2⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    (compositionMap η P) (compositionMap η G) hG0
  have hc0 : c' ≠ 0 := left_ne_zero_of_mul (h2 ▸ hG0)
  have hcfree : ∀ j, c'.degreeOf (pv (periodPNat η hη) η.width j) = 0 := fun j =>
    image_common_divisor_pivot_free hη hPG ⟨a', h1.symm⟩ ⟨b', h2.symm⟩ j
  set e := cellSchur χ.ω.E with he
  have hprime : Prime e := (irreducible_cellSchur_connected hωl.1.1).prime
  set r := ordinarySign η k * xi η ^ k with hr
  have hr0 : r ≠ 0 := by
    have h1 : ordinarySign η k ≠ 0 := by
      unfold ordinarySign; split_ifs <;> simp
    exact mul_ne_zero h1 (pow_ne_zero _ (xi_ne_zero hη.readoutLegal ho))
  have hrs : r ∈ supported ℚ {j : ℕ+ | (j : ℕ) < η.period.toNat} :=
    Subalgebra.mul_mem _ (ordinarySign_mem_supported η k)
      (Subalgebra.pow_mem _ (xi_mem_supported hη ho) _)
  -- `a' ξ_s = r e b'`
  have hab : a' * xi χ.ω = r * e * b' := by
    apply mul_left_cancel₀ hc0
    rw [← h1, ← h2] at hid
    linear_combination hid
  -- `e` divides `a'`
  have hL : e.degreeOf (pv (periodPNat η hη) η.width R) = 1 := by
    have hLn : ((pv (periodPNat η hη) η.width R : ℕ+) : ℕ) = span χ.ω.E := by rw [hR]
    exact degreeOf_cellSchur_span hωl.1.1 _ hLn
  have hedvd : e ∣ c' * a' := by
    have : e ∣ compositionMap η P := by
      have hd : e ∣ xi χ.ω * compositionMap η P := by
        rw [hid]; exact (dvd_mul_left _ _).mul_right _
      exact (hprime.dvd_or_dvd hd).resolve_left (not_dvd_xi hωl hχ.2)
    rwa [← h1] at this
  have hea : e ∣ a' := by
    rcases hprime.dvd_or_dvd hedvd with h | h
    · exfalso
      obtain ⟨m, hm⟩ := h
      have hm0 : m ≠ 0 := fun h0 => hc0 (by rw [hm, h0, mul_zero])
      have := congrArg (fun f => f.degreeOf (pv (periodPNat η hη) η.width R)) hm
      simp only [degreeOf_mul_add hprime.ne_zero hm0, hL, hcfree] at this
      omega
    · exact h
  obtain ⟨a'', ha''⟩ := hea
  have hb0 : b' ≠ 0 := right_ne_zero_of_mul (h2 ▸ hG0)
  have ha0 : a'' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ha''
    rw [ha'', zero_mul] at hab
    exact mul_ne_zero (mul_ne_zero hr0 hprime.ne_zero) hb0 hab.symm
  have ha''r : a'' ∣ r := by
    have e0 := hprime.ne_zero
    have h3 : a'' * xi χ.ω = r * b' := by
      apply mul_left_cancel₀ e0
      rw [ha''] at hab
      linear_combination hab
    have hrel' : IsRelPrime a'' b' := fun d hd1 hd2 =>
      hrel (hd1.trans ⟨e, by rw [ha'']; ring⟩) hd2
    have : a'' ∣ r * b' := ⟨xi χ.ω, by rw [← h3]⟩
    exact hrel'.dvd_of_dvd_mul_right this
  refine ⟨P, G, c' * a'', hPG, hG0, ?_, mul_ne_zero hc0 ha0, fun j => ?_⟩
  · rw [← h1, ha'']; ring
  · rw [degreeOf_mul_add hc0 ha0, hcfree j]
    have hlow : genSpan a'' < η.period.toNat := by
      refine lt_of_le_of_lt (genSpan_dvd_le hr0 ha''r) ?_
      have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
      refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hq.ne')
      have := mem_supported.1 hrs (Finset.mem_coe.2 hk)
      simp only [Set.mem_ofPred_eq] at this
      exact Nat.le_pred_of_lt this
    have := le_pv (periodPNat η hη) η.width j
    have h5 : a''.degreeOf (pv (periodPNat η hη) η.width j) = 0 := by
      apply degreeOf_eq_zero_of_genSpan_lt
      simp only [periodPNat_coe] at this
      omega
    omega

end SkewRibbonPeriod
