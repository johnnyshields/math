/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mAssemble.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mClose2
import SkewRestorationClock.Domino.PrivateAssemble

/-!
# `d = 2m`: the inputs discharged

`d2m_false_all`: the case `d = 2m` of the proof of `prop:private-period`.  The rise set
(`hris_of_rises`) comes from "every rise has `m ∣ r`" and the second rise; the bound `Λ(k, j) = 0`
for the two rotated solves from `strip_lam_zero_sol` at `T = u_*`, `M = μ` (both cases of
`eq:private-square`); the contradiction from `d2m_false'`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

theorem d2m_false_all {m g d μ T : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : d = 2 * μ) (hμ : 0 < μ) (hgμ : g ∣ μ) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hdvd : ∀ r, 0 < r → r < d → IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r → μ ∣ r)
    (hsecond : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) μ)
    (hTd : (T : ℤ) ≤ (d : ℤ) - 2) (hTM : T + 2 ≤ μ)
    (hM : eLev g (cycProj S.L jtSeries S.û) (T : ℤ) = μ)
    (hcase : 2 * μ - 2 + T ≤ d - 2 ∨ (1 ≤ T ∧ ∃ f : ℕ,
      eLev g (cycProj S.L jtSeries S.û) ((T : ℤ) - 1) = f ∧ T < f ∧ f < μ ∧ 2 * μ - 2 ≤ d - 2))
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) : False := by
  have hd0 : 0 < d := by omega
  have hris := hris_of_rises (StripMasks S d).1 (StripMasks S d).2 hd hμ hfirst hdvd hsecond
  have hgd : g ∣ d := hgμ.trans ⟨2, by omega⟩
  refine d2m_false' hp S hd hμ hgμ hdp hfirst hris ?_ hmin
  intro r hr
  have hrR : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r := (hris r).2 (by
    rcases hr with rfl | rfl
    · exact dvd_zero _
    · exact dvd_rfl)
  obtain ⟨L', hL', -, hlam, -⟩ := strip_lam_zero_sol hp S hd0 hgd hdp hJ hrR hTd hTM hM hcase
  exact ⟨L', hL', hlam⟩

end SkewRestorationClock.Compensation
