/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mBranch.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mAssemble
import SkewRestorationClock.Compensation.Comp2QrSolution
import SkewRestorationClock.Domino.PrivateClose
import SkewRestorationClock.Domino.PrivateRises

/-!
# The branch `d = 2m` of the closing proof, from the output of `closing_arith`

`d2m_branch`: a strip with a second permanent rise `0 < r < d` at the fixed point `d`, where the
output of `closing_arith` (`vs`, `μ = e(vs - 1)`, `us`) has `d = 2μ`, is impossible.  Every rise
`0 < r' < d` has a solution `z^{r'} f` (`exists_Qr_solution`) and so `μ ∣ r'` (`rise_dvd` with
`T = vs - 1`); `μ` itself is the second rise, the rise set is the multiples of `μ`
(`hris_of_rises`), and `d2m_false_all` closes the case with `T = us`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

theorem d2m_branch {m g d μ us vs : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : 0 < d) (hgd : g ∣ d) (hdp : d ∣ m + 1) (hg2 : 2 ≤ g)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c)
    (hd2 : d = 2 * μ) (hgμ : g ∣ μ) (hvs1 : 1 ≤ vs)
    (hμe : μ = eN g (cycProj S.L jtSeries S.û) (vs - 1))
    (hus_e : eN g (cycProj S.L jtSeries S.û) us = μ)
    (hmin2 : ∀ v < us, eN g (cycProj S.L jtSeries S.û) v ≠ μ) (hus_lt : us < vs)
    (hvsm : vs + 1 < μ)
    (hus0 : 0 < us → us < eN g (cycProj S.L jtSeries S.û) (us - 1))
    (hrise : ∃ r, 0 < r ∧ r < d ∧ IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) :
    False := by
  set P := cycProj S.L jtSeries S.û with hP
  have hμ : 0 < μ := by omega
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hfirst := walkW_first_pos_strip hp S hd hdle
  -- every rise is a multiple of `μ`
  have hdvd : ∀ r, 0 < r → r < d →
      IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r → μ ∣ r := by
    intro r hr0 hrd hr
    obtain ⟨L', hL', hc1, hgr, hPF, hG0, -, hXA, hHB, -⟩ :=
      exists_Qr_solution hp S hd hgd hdp hJ hr
    exact rise_dvd hp S hd hgd hdp (by omega) hgr hr0 hJ _ hXA hHB
      (fun n hn hng => hPF n hn hng) hG0 (T := vs - 1) (m := μ) (by omega)
      (by rw [hμe]; rfl) (by omega)
  obtain ⟨r, hr0, hrd, hr⟩ := hrise
  have hsecond : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) μ := by
    obtain ⟨c, hc⟩ := hdvd r hr0 hrd hr
    have : c = 1 := by
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · omega
        · rfl
      · nlinarith
    subst this
    rw [← show r = μ by omega]
    exact hr
  have hcase : 2 * μ - 2 + us ≤ d - 2 ∨ (1 ≤ us ∧ ∃ f : ℕ,
      eLev g P ((us : ℤ) - 1) = f ∧ us < f ∧ f < μ ∧ 2 * μ - 2 ≤ d - 2) := by
    by_cases hu : us = 0
    · left; omega
    · right
      have hu1 : 1 ≤ us := Nat.pos_of_ne_zero hu
      have hlt := hus0 (Nat.pos_of_ne_zero hu)
      have hdv : eN g P (us - 1) ∣ μ := by
        have := eN_dvd_succ hd hgd hJ (show us - 1 ≤ us by omega) (show us + 2 ≤ d by omega)
        rwa [hus_e] at this
      have hne : eN g P (us - 1) ≠ μ := hmin2 _ (by omega)
      have hle : eN g P (us - 1) ≤ μ := Nat.le_of_dvd hμ hdv
      refine ⟨hu1, eN g P (us - 1), ?_, hlt, by omega, by omega⟩
      unfold eN
      congr 1
      push_cast [hu1]; ring
  exact d2m_false_all hp S hd2 hμ hgμ hdp hJ hfirst hdvd hsecond (T := us)
    (by omega) (by omega) hus_e hcase hmin

end SkewRestorationClock.Compensation
