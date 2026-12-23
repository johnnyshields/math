/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FixedTemplate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mBranch
import SkewRestorationClock.Compensation.Comp2SingleRise
import SkewRestorationClock.Domino.PrivateAssemble

/-!
# `StripFixedTemplate`: the union at `eq:private-fixed` has one permanent rise

`prop:private-period`: "It remains to prove that the union at `eq:private-fixed` has just one permanent
rise ... The sole rise gives excess one.  The template implication gives every signed period test at
`d`."  The Prop `StripFixedTemplate S` (`Domino/PrivateLeast`) says that at the fixed point `d`
(`e(d - 2) = d`, minimal) the labeled union of the strip is a template, `StripTmpl S d`, i.e.
`|A| + |B| = d + 1` (`StripTmpl_iff`).

`stripFixedTemplate` proves it for every strip of positive size.  The proof is by
`tmpl_of_no_second_rise` (`Comp2SingleRise`: no permanent rise in `(0, d)` gives excess one per
period); a second rise `0 < r < d` is refuted as follows.

* `exists_Qr_solution` (`Comp2QrSolution`): the solution `z^r f` of the rotated, rise-suppressed
  solve, its masks, `g ∣ r`, `f / û` free of private degrees through `d - 2`, `Positioned`.
* `second_rise_d2m` (`Domino/PrivateAssemble`): `e(0) ≠ d` (`eN_zero_ne`), `closing_arith` data
  `vs`, `μ = e(vs - 1)`, `us`, and `d = 2μ` (the case `d ≥ 3μ` is excluded by
  `no_second_rise_three_final`, whose weight input is `gweight_of` with `cycSig_zero_hom`).
* `d2m_branch` (`Comp2D2mBranch`): the case `d = 2μ` (`rise_dvd`, `strip_lam_zero_sol`, the northeast
  rank step `d2m_masks`, the template at `μ`, `tmpl_contradicts_min`).

No named hypothesis remains.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

/-- **`StripFixedTemplate`**: at the fixed point of `eq:private-fixed` the labeled union of the strip is a
template. -/
theorem stripFixedTemplate {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    StripFixedTemplate S := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  intro g d D hg2 hgd hdD hDp hJD hfix hmin
  have hD0 : 0 < D := Nat.pos_of_dvd_of_pos hDp hp
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdD hD0
  have hdp : d ∣ m + 1 := dvd_trans hdD hDp
  have hd2 : 2 ≤ d := le_trans hg2 (Nat.le_of_dvd hd0 hgd)
  have hgD : g ∣ D := dvd_trans hgd hdD
  have hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2) := by
    have hne : ∃ c, IsJoint g (cycProj S.L jtSeries S.û) ((d : ℤ) - 2) c :=
      ⟨D, hD0, hgD, privJoint_mono (by have := Nat.le_of_dvd hD0 hdD; omega) hJD⟩
    have hmem := eLev_mem hne
    rw [hfix] at hmem
    exact hmem.2.2
  refine tmpl_of_no_second_rise hp S hd0 hdp ?_
  intro r hr0 hrd hr
  set P := cycProj S.L jtSeries S.û with hP
  have hfix' : eN g P (d - 2) = d := by
    unfold eN
    rw [show (((d - 2 : ℕ)) : ℤ) = (d : ℤ) - 2 by omega]
    exact hfix
  have hmin' : ∀ c : ℕ, g ∣ c → c ∣ d → c < d → ¬ eN g P (c - 2) ∣ c := by
    intro c hgc hcd hcl
    have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcd hd0
    have hc2 : 2 ≤ c := le_trans hg2 (Nat.le_of_dvd hc0 hgc)
    have := hmin c hgc hcd hcl
    unfold eN
    rwa [show (((c - 2 : ℕ)) : ℤ) = (c : ℤ) - 2 by omega]
  obtain ⟨vs, μ, us, hvs1, -, -, hμe, -, -, hgμ, hus_e, hmin2, hus_lt, hvsm, hus0, hd2μ⟩ :=
    second_rise_d2m hp S hd0 hgd hdp hg2 hJ hfix' hmin' hr hr0 hrd
  exact d2m_branch hp S hd0 hgd hdp hg2 hJ hmin hd2μ hgμ hvs1 hμe hus_e hmin2 hus_lt hvsm hus0
    ⟨r, hr0, hrd, hr⟩

end SkewRestorationClock.Compensation
