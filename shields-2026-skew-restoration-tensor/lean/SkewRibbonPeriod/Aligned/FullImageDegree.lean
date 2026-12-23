-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FullImageDegree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FullImageDegree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FullImageDegree.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImageRatio

/-!
# Degree in the top pivot of the image of the reduced numerator

Supports `prop:full-image` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

In the situation of `reduced_identity`, `s_E` divides `Φ_η(P)`, and the cofactor `c` in
`Φ_η(P) = s_E c` satisfies `c ξ_s = r Φ_η(G)` with `r = σ ξ_η^k`.  The factors `ξ_s` and `r` involve
no generator of index `N_E = span E`, so `c` and `Φ_η(G)` have the same degree in the top pivot
`h_{N_E}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- A polynomial whose generator span is below `L` is free of `h_L`. -/
theorem degreeOf_eq_zero_of_genSpan_lt {f : Lambda} {L : ℕ+} (h : genSpan f < (L : ℕ)) :
    f.degreeOf L = 0 := by
  by_contra hne
  have : L ∈ f.vars := mem_vars_iff_degreeOf_ne_zero.2 hne
  exact absurd (le_genSpan this) (not_le.2 h)

/-- If `c x = r g` with `x`, `r` free of `h_L` and nonzero, the degrees of `c` and `g` in `h_L`
agree. -/
theorem degreeOf_balance {c x r g : Lambda} {L : ℕ+} (hx : x ≠ 0) (hr : r ≠ 0) (hg : g ≠ 0)
    (hxL : x.degreeOf L = 0) (hrL : r.degreeOf L = 0) (h : c * x = r * g) :
    c.degreeOf L = g.degreeOf L := by
  have hc : c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact mul_ne_zero hr hg h.symm
  have := congrArg (fun f => f.degreeOf L) h
  simp only [degreeOf_mul_add hc hx, degreeOf_mul_add hr hg, hxL, hrL] at this
  omega


/-- **The cofactor `c` of `Φ_η(P) = s_E c` has the degree of `Φ_η(G)` in the top pivot.**  With
`L = N_E = span E`: there are `P`, `G`, `c` with `Φ_η(P) = s_E c`, `Φ_η(G) ≠ 0`, and
`deg_{h_L} c = deg_{h_L} Φ_η(G)`. -/
theorem cofactor_top_degree {χ : Chart} (hχ : χ.IsProperOrdinary) (hωl : χ.ω.IsLegal)
    {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {C : Diagram} (hC : IsConnectedSkew C)
    {k : ℕ} (hk : 1 ≤ k) (hper : χ.period.toNat = k * η.period.toNat)
    (hs : cellSchur χ.parent = cellSchur (η.compose C)) (L : ℕ+)
    (hL : (L : ℕ) = span χ.ω.E) :
    ∃ P G c : Lambda, IsRelPrime P G ∧ compositionMap η G ≠ 0 ∧
      compositionMap η P = cellSchur χ.ω.E * c ∧
      c.degreeOf L = (compositionMap η G).degreeOf L := by
  obtain ⟨P, G, hPG, hG0, hid, -⟩ := reduced_identity hχ hη ho hC hk hper hs
  have hprime : Prime (cellSchur χ.ω.E) := (irreducible_cellSchur_connected hωl.1.1).prime
  have hdvd : cellSchur χ.ω.E ∣ compositionMap η P := by
    have hd : cellSchur χ.ω.E ∣ xi χ.ω * compositionMap η P := by
      rw [hid]; exact (dvd_mul_left _ _).mul_right _
    exact (hprime.dvd_or_dvd hd).resolve_left (not_dvd_xi hωl hχ.2)
  obtain ⟨c, hc⟩ := hdvd
  have he0 : cellSchur χ.ω.E ≠ 0 := hprime.ne_zero
  have hcx : c * xi χ.ω = (ordinarySign η k * xi η ^ k) * compositionMap η G := by
    apply mul_left_cancel₀ he0
    rw [hc] at hid
    linear_combination hid
  have hxi0 : xi χ.ω ≠ 0 := xi_ne_zero hχ.1.2.2.2 hχ.2
  have hr0 : ordinarySign η k * xi η ^ k ≠ 0 := by
    have h1 : ordinarySign η k ≠ 0 := by
      unfold ordinarySign; split_ifs <;> simp
    exact mul_ne_zero h1 (pow_ne_zero _ (xi_ne_zero hη.readoutLegal ho))
  have hpL : η.period.toNat ≤ (L : ℕ) := by
    have h1 : (span χ.ω.E : ℕ) ≥ χ.ω.period.toNat := by
      have h := hωl.1.span_eq
      have hp := hωl.period_pos
      have hw := hωl.2.2.1.1
      omega
    have h2 : η.period.toNat ≤ χ.period.toNat := by
      rw [hper]; exact Nat.le_mul_of_pos_left _ hk
    have h3 : χ.period.toNat = χ.ω.period.toNat := rfl
    omega
  have hxL : (xi χ.ω).degreeOf L = 0 := by
    apply degreeOf_eq_zero_of_genSpan_lt
    have hq : 0 < χ.ω.period.toNat := by have := hωl.period_pos; omega
    have hsp : genSpan (xi χ.ω) < χ.ω.period.toNat := by
      refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hq.ne')
      have := mem_supported.1 (xi_mem_supported hωl hχ.2) (Finset.mem_coe.2 hk)
      simp only [Set.mem_ofPred_eq] at this
      exact Nat.le_pred_of_lt this
    have h1 : (span χ.ω.E : ℕ) ≥ χ.ω.period.toNat := by
      have h := hωl.1.span_eq
      have hp := hωl.period_pos
      have hw := hωl.2.2.1.1
      omega
    omega
  have hrL : (ordinarySign η k * xi η ^ k).degreeOf L = 0 := by
    apply degreeOf_eq_zero_of_notMem_supported (T := {j : ℕ+ | (j : ℕ) < η.period.toNat})
    · refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (xi_mem_supported hη ho) _)
      unfold ordinarySign
      split_ifs
      · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
      · exact Subalgebra.one_mem _
    · intro h
      have : (L : ℕ) < η.period.toNat := h
      omega
  exact ⟨P, G, c, hPG, hG0, hc, degreeOf_balance hxi0 hr0 hG0 hxL hrL hcx⟩

end SkewRibbonPeriod
