/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mClose.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mFinal
import SkewRestorationClock.Domino.PrivateLeast
import SkewRestorationClock.Domino.PrivateTemplate

/-!
# `d = 2m`: the closing contradiction

`prop:private-period`, `d = 2m`: "Their repeated length-`m` word of excess one bounds the union,
giving period `m` at all depths, contrary to `eq:private-fixed`."

A template at a proper divisor `μ` of `d` with `g ∣ μ` makes the private levels of every depth
periodic modulo `μ` (`offGrid_of_stripTmpl`), so `e(μ - 2) ∣ μ`, contradicting the fixed-point
minimality "no proper divisor `g ∣ c ∣ d` satisfies `e(c - 2) ∣ c`" (the hypothesis `hmin` of
`StripFixedTemplate` and `closing_arith`).

* `tmpl_contradicts_min`: the contradiction;
* `d2m_false`: the case `d = 2μ`, from the premises of `d2m_strip_tmpl`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

/-- A template at a proper multiple of `g` dividing `d` contradicts the fixed-point minimality. -/
theorem tmpl_contradicts_min {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    {g d μ : ℕ} (hμ0 : 0 < μ) (hgμ : g ∣ μ) (hμd : μ ∣ d) (hdp : d ∣ p) (hlt : μ < d)
    (hT : StripTmpl S μ)
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) : False := by
  have hμp : μ ∣ p := dvd_trans hμd hdp
  have hgp : g ∣ p := dvd_trans hgμ hμp
  have hoff := offGrid_of_stripTmpl hp S hμp hT ((μ : ℤ) - 2)
  have hdj : IsJoint g (cycProj S.L jtSeries S.û) ((μ : ℤ) - 2) μ :=
    ⟨hμ0, hgμ, privJoint_of_offGrid hgμ le_rfl hoff⟩
  exact hmin μ hgμ hμd hlt (eLev_dvd (exists_joint hgp hp _) hdj)

/-- **`d = 2m` is impossible** under the minimality of `eq:private-fixed`: with the rises of the union
at the multiples of `μ` and the conclusion of `lem:two-input` for `Q_0`, `Q_μ`. -/
theorem d2m_false {m g d μ : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : d = 2 * μ) (hμ : 0 < μ) (hgμ : g ∣ μ) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hris : ∀ k, IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) k ↔ μ ∣ k)
    (hlam : ∀ r, (r = 0 ∨ r = μ) →
      ∀ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
        IsPaddedInverse (phaseMat (m + 1) jtSeries) L
          (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
          (qRows d (StripMasks S d).2 m r (m + 1)) →
        ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
          lamEnt (cycProj S.L jtSeries S.û)
            (cycProj L jtSeries (cycSig L jtSeries ⟨0, hp⟩)) k j = 0)
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) : False :=
  tmpl_contradicts_min hp S hμ hgμ ⟨2, by omega⟩ hdp (by omega)
    (d2m_strip_tmpl hp S hd hμ (hgμ.trans ⟨2, by omega⟩) hdp hJ hfirst hris hlam) hmin

end SkewRestorationClock.Compensation
