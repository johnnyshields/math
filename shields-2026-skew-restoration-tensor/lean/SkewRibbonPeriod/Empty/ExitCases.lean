-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ExitCases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ExitCases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ExitCases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.KappaLead

/-!
# The case `μ ≥ 2` of the empty exit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`), the case `μ ≥ 2`: with `F = T ∘ X`, `H = T' ∘ Y` and
`κ(X)^μ = κ(Y)^μ`, weighted peeling at `s_F = s_H` gives `s_X = s_Y`.

Sorry-free.

**Differs from the paper's route.**  The common factor `κ(X)^{μ-1}` is cancelled after the positive
associate step of `kappa_eq_of_pow_eq`, without passing through `ξ` and the physical selectors.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial

theorem leadC_cellSchur {X : Diagram} (hX : IsConnectedSkew X) :
    ∃ m, LeadC (cellSchur X) m 1 := by
  rw [cellSchur_of_isConnectedSkew hX]
  set P := (cellProfile X).2
  exact ⟨_, leadC_betaDet P.xi_strictAnti P.zeta_strictAnti
    (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega)⟩

theorem eq_of_eq_sign_mul {f g : Lambda} {m m' : ℕ+ →₀ ℕ} (hf : LeadC f m 1) (hg : LeadC g m' 1)
    {ε : ℚ} (hε : ε = 1 ∨ ε = -1) (h : f = C ε * g) : f = g := by
  have hcg : ∀ k, f.coeff k = ε * g.coeff k := fun k => by rw [h, coeff_C_mul]
  have hmm : m = m' := by
    by_contra hne
    have h1 : g.coeff m ≠ 0 := by
      intro h0; have := hcg m; rw [h0, mul_zero, hf.1] at this; exact one_ne_zero this
    have h2 : f.coeff m' ≠ 0 := by
      rw [hcg, hg.1]; rcases hε with e | e <;> simp [e]
    have a := hg.2 m h1 hne
    have b := hf.2 m' h2 (Ne.symm hne)
    omega
  subst hmm
  have := hcg m
  rw [hf.1, hg.1, mul_one] at this
  rcases hε with e | e
  · rw [h, e]; simp
  · rw [e] at this; norm_num at this

/-- **`prop:empty-exit`, case `μ ≥ 2`.**  With `F = T ∘ X`, `H = T' ∘ Y` (empty marks, ribbons
`T`, `T'` of `μ ≥ 2` cells), `s_F = s_H`, equal spans and `κ(X)^μ = κ(Y)^μ`, the inner functions
agree: `s_X = s_Y`. -/
theorem exit_mu_ge_two {X Y T T' : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (hT : GaugeExample.IsRibbon T) (hT' : GaugeExample.IsRibbon T') (hm : 2 ≤ T.card)
    (hcard : T'.card = T.card) (hspan : span Y = span X) (d : ℕ+) (hd : (d : ℕ) = span X)
    (hF : cellSchur ((emptyMarkH X).compose T) = cellSchur ((emptyMarkH Y).compose T'))
    (hκ : pderiv d (QN X) ^ T.card = pderiv d (QN Y) ^ T.card) : cellSchur X = cellSchur Y := by
  have hFc : IsConnectedSkew ((emptyMarkH X).compose T) :=
    (emptyMarkH_isLegal hX).isConnectedSkew_compose hT.1
  have hHc : IsConnectedSkew ((emptyMarkH Y).compose T') :=
    (emptyMarkH_isLegal hY).isConnectedSkew_compose hT'.1
  have hrows := numRows_eq_of_cellSchur_eq hFc hHc hF
  have hQF : QN ((emptyMarkH X).compose T) = QN ((emptyMarkH Y).compose T') := by
    unfold QN; rw [hrows, hF]
  have hdY : (d : ℕ) = span Y := by rw [hd, hspan]
  have pX := weighted_peeling_Q hX hT hm d hd
  have pY := weighted_peeling_Q hY hT' (hcard ▸ hm) d hdY
  rw [hcard, hspan, ← hQF] at pY
  rw [pX] at pY
  have hκeq : pderiv d (QN X) = pderiv d (QN Y) :=
    kappa_eq_of_pow_eq hX hY d d hd hdY (by omega) hκ
  rw [← hκeq] at pY
  obtain ⟨m, hmX⟩ := kappa_leadC hX d hd
  have hne : C ((span X : ℕ) : ℚ) * pderiv d (QN X) ^ (T.card - 1) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (hmX.coeff_ne_zero one_ne_zero))
    have : 0 < span X := Finset.card_pos.mpr (hX.2.1.image _)
    simpa using this.ne'
  have hQeq : QN X = QN Y := mul_left_cancel₀ hne pY
  -- signs
  obtain ⟨mX, hLX⟩ := leadC_cellSchur hX
  obtain ⟨mY, hLY⟩ := leadC_cellSchur hY
  have hs : cellSchur X = C (((-1 : ℚ) ^ (numRows Y - 1)) * (-1) ^ (numRows X - 1)) *
      cellSchur Y := by
    have e1 : ((-1 : Lambda) ^ (numRows X - 1)) * ((-1 : Lambda) ^ (numRows X - 1)) = 1 := by
      rw [← mul_pow]; simp
    have : cellSchur X = ((-1 : Lambda) ^ (numRows X - 1)) *
        (((-1 : Lambda) ^ (numRows X - 1)) * cellSchur X) := by rw [← mul_assoc, e1, one_mul]
    rw [this]
    have hQ' : (-1 : Lambda) ^ (numRows X - 1) * cellSchur X =
        (-1 : Lambda) ^ (numRows Y - 1) * cellSchur Y := hQeq
    rw [hQ']
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  refine eq_of_eq_sign_mul hLX hLY (ε := ((-1 : ℚ) ^ (numRows Y - 1)) * (-1) ^ (numRows X - 1))
    ?_ hs
  rcases neg_one_pow_eq_or ℚ (numRows Y - 1) with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℚ (numRows X - 1) with h2 | h2 <;> simp [h1, h2]

end SkewRibbonPeriod
