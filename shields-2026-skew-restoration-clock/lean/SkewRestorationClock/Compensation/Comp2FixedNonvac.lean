/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PrivateLeast
import SkewRestorationClock.Domino.PrivateTemplate

/-!
# The hypotheses of `StripFixedTemplate` are satisfiable

For every strip of size `p ≥ 2`, the hypotheses of `StripFixedTemplate` hold at `g = d = D = p`:
`2 ≤ g`, `g ∣ d ∣ D ∣ p`, `PrivJoint g D P (D - 2)` (the levels are `p`-periodic), `e(d - 2) = d` (no
smaller positive multiple of `p`), and the minimality clause is empty (no `c` with `p ∣ c ∣ p`, `c < p`).
So `StripFixedTemplate S` is not vacuous, and at this instance it asserts `StripTmpl S p`.

* `fixedTemplate_hyps_at_p`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

theorem fixedTemplate_hyps_at_p {p : ℕ} (hp2 : 2 ≤ p) (S : AnyStrip LambdaField p jtSeries) :
    2 ≤ p ∧ p ∣ p ∧ p ∣ p ∧ p ∣ p ∧
      PrivJoint p p (cycProj S.L jtSeries S.û) ((p : ℤ) - 2) ∧
      eLev p (cycProj S.L jtSeries S.û) ((p : ℤ) - 2) = p ∧
      (∀ c : ℕ, p ∣ c → c ∣ p → c < p →
        ¬ eLev p (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) := by
  have hp : 0 < p := by omega
  have hj : IsJoint p (cycProj S.L jtSeries S.û) ((p : ℤ) - 2) p :=
    isJoint_p dvd_rfl hp _
  refine ⟨hp2, dvd_rfl, dvd_rfl, dvd_rfl, hj.2.2, ?_, ?_⟩
  · have hne : ∃ c, IsJoint p (cycProj S.L jtSeries S.û) ((p : ℤ) - 2) c := ⟨p, hj⟩
    obtain ⟨h0, hg, -⟩ := eLev_mem hne
    exact Nat.dvd_antisymm (eLev_dvd hne hj) hg
  · intro c hpc hcp hlt
    exfalso
    have h1 : 0 < c := Nat.pos_of_dvd_of_pos hcp hp
    have := Nat.le_of_dvd h1 hpc
    omega

end SkewRestorationClock.Compensation
