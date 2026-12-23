/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2CycLift
import SkewRestorationClock.Compensation.Comp2WeakSquare
import SkewRestorationClock.Domino.PeriodSumAny
import SkewRestorationClock.Domino.PrivateTemplate
import SkewRestorationClock.Domino.PrivateLeast

/-!
# A synthetic strip with a template at a proper divisor

A synthetic strip (not the strip of a domino chart): `p = 4`, the cyclic selection `C = I = {2}`, the
restored input seat `s = 0`, with finite section of size `8` on `{2, 6}`.  The finite and cyclic padded
inverses exist by `exists_padded_of_counts` and `exists_cyclic_of_finite`.  Its labeled union modulo
`2` is `A = {0}`, `B = {0, 1}`, a template at `d = 2` (`|A| + |B| = 3`), a proper divisor of `p = 4`.

`fixed_hyps_proper_divisor`: at `g = d = 2`, `D = p = 4` all hypotheses of `StripFixedTemplate` hold,
with `d < D`, and the conclusion `StripTmpl S 2` is a template at a proper divisor.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

/-- The synthetic domino strip. -/
theorem exists_synthetic_strip :
    ∃ S : DominoStrip LambdaField 4 jtSeries, S.C = {2} ∧ S.I = {2} ∧ (S.s : ℕ) = 0 := by
  obtain ⟨Lf, hLf⟩ := exists_padded_of_counts (m := 7) ({2, 6} : Finset (Fin 8)) {2, 6} rfl
    (fun x => le_rfl)
  obtain ⟨Lc, hLc⟩ := exists_padded_of_counts (m := 3) ({2} : Finset (Fin 4)) {2} rfl
    (fun x => le_rfl)
  obtain ⟨L, hL⟩ := exists_cyclic_of_finite (m := 3) (g := (jtSeries : LambdaField⟦X⟧))
    (C := {2}) (I := {2}) rfl hLc
  refine ⟨⟨7, by norm_num, Lf, {2, 6}, {2, 6}, hLf, by decide, L, {2}, {2}, hL, 0, by decide,
    by decide, Or.inr rfl, by decide⟩, rfl, rfl, rfl⟩

/-- **The hypotheses of `StripFixedTemplate` at a proper divisor.**  For the synthetic strip, at
`g = d = 2`, `D = p = 4` (so `d < D`): the levels are `4`-periodic, `e(0) = 2`, the minimality clause
holds, and the conclusion `StripTmpl S 2` is a template at a proper divisor of `p`. -/
theorem fixed_hyps_proper_divisor :
    ∃ S : AnyStrip LambdaField 4 jtSeries,
      PrivJoint 2 4 (cycProj S.L jtSeries S.û) (((4 : ℕ) : ℤ) - 2) ∧
      eLev 2 (cycProj S.L jtSeries S.û) (((2 : ℕ) : ℤ) - 2) = 2 ∧
      (∀ c : ℕ, 2 ∣ c → c ∣ 2 → c < 2 →
        ¬ eLev 2 (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) ∧ StripTmpl S 2 := by
  obtain ⟨S0, hC, hI, hs⟩ := exists_synthetic_strip
  set S : AnyStrip LambdaField 4 jtSeries := AnyStrip.inp S0 with hS
  have hT : StripTmpl S 2 := by
    show ((S0.C.image fun k : Fin 4 => (k : ℕ) % 2) ∪ {(S0.s : ℕ) % 2}).card +
      ((Finset.univ.filter fun k : Fin 4 => k ∉ S0.I).image fun k : Fin 4 => (k : ℕ) % 2).card
        = 2 + 1
    rw [hC, hI, hs]
    decide
  have hp : 0 < 4 := by norm_num
  have hP4 : IsJoint 2 (cycProj S.L jtSeries S.û) (((4 : ℕ) : ℤ) - 2) 4 :=
    isJoint_p (by norm_num) hp _
  have hoff := offGrid_of_stripTmpl hp S (by norm_num : 2 ∣ 4) hT (((2 : ℕ) : ℤ) - 2)
  have hj : IsJoint 2 (cycProj S.L jtSeries S.û) (((2 : ℕ) : ℤ) - 2) 2 :=
    ⟨by norm_num, dvd_rfl, privJoint_of_offGrid dvd_rfl le_rfl hoff⟩
  have hne : ∃ c, IsJoint 2 (cycProj S.L jtSeries S.û) (((2 : ℕ) : ℤ) - 2) c := ⟨2, hj⟩
  refine ⟨S, hP4.2.2, ?_, ?_, hT⟩
  · obtain ⟨-, hg, -⟩ := eLev_mem hne
    exact Nat.dvd_antisymm (eLev_dvd hne hj) hg
  · intro c hgc hcd hlt
    exfalso
    have h1 : 0 < c := Nat.pos_of_dvd_of_pos hcd (by norm_num)
    have := Nat.le_of_dvd h1 hgc
    omega

end SkewRestorationClock.Compensation
