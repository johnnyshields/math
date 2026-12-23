/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2LemPrivatePeriod
import SkewRestorationClock.Compensation.Comp2FixedSynthetic

/-!
# `prop:private-period` for a neutral strip, with no context

Formalizes `shields-2026-skew-restoration-clock.tex`, «One-sided periods of a neutral strip»
(`prop:private-period`).  For one neutral reading, a strip `S : AnyStrip` with the one-sided
projection `P = cycProj S.L jtSeries S.û`, `2 ≤ g ∣ d_* ∣ p`, and private rows `g ∤ i`:

* (1) `PrivJoint g d_* P (d_* - 2)`: period `d_*` on private rows at the levels `v ≤ d_* - 2`;
* (2) `PrivJoint g d_* P N` for every `N`: period `d_*` at every signed reach;
* (3) a template at some `g ∣ d ∣ d_*` (`StripTmpl`).

`stripPrivatePeriod` proves the equivalence (1) ⇔ (2) ⇔ (3), the least clause (the template `d`
produced by (1) is at most every joint period `c` of the levels `v ≤ d_* - 2` among multiples of
`g`), and the period `d` off the `d`-grid at every signed reach for a template at `d`.  No
`SubgroupContext` is assumed: `stripLeast_all` and `offGrid_of_stripTmpl` hold for every strip
(`StripTmpl` is the template of the paragraph before the proposition, for the input or output kind
of strip).  `stripPrivatePeriod_witness` instantiates every hypothesis at a strip whose template
`d = 2` is a proper divisor of `d_* = p = 4` (`g = 2`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

theorem privJoint_mul {p : ℕ} {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {g d : ℕ} {n : ℤ}
    (hg : g ∣ d) (h : PrivJoint g d M n) : ∀ k : ℕ, PrivJoint g (d * k) M n := by
  intro k
  induction k with
  | zero => intro v i _ _; simp
  | succ k ih =>
    intro v i hv hpriv
    have hpriv' : ¬ (g : ℤ) ∣ (((i + d * k : ℕ) : ℤ) + v) := by
      intro hdiv
      apply hpriv
      have h1 : (g : ℤ) ∣ ((d * k : ℕ) : ℤ) :=
        dvd_trans (Int.natCast_dvd_natCast.2 hg) (Int.natCast_dvd_natCast.2 (dvd_mul_right d k))
      have := dvd_sub hdiv h1
      convert this using 1
      push_cast; ring
    have e1 := h v (i + d * k) hv hpriv'
    have e2 := ih v i hv hpriv
    have : i + d * (k + 1) = i + d * k + d := by ring
    rw [this, e1, e2]

/-- **`prop:private-period` for a neutral strip** (`2 ≤ g ∣ d_* ∣ p`, `d_* = D`). -/
theorem stripPrivatePeriod {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {g D : ℕ}
    (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p) :
    (PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) →
      ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧
        ∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) →
          d ≤ c) ∧
    ((∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d) →
      ∀ N : ℤ, PrivJoint g D (cycProj S.L jtSeries S.û) N) ∧
    ((∀ N : ℤ, PrivJoint g D (cycProj S.L jtSeries S.û) N) →
      PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2)) ∧
    (∀ d : ℕ, d ∣ p → StripTmpl S d → ∀ N : ℤ,
      OffGridPeriodic N d (cycProj S.L jtSeries S.û)) := by
  refine ⟨stripLeast_all hp S g D hg hgD hDp, ?_, fun h => h _, fun d hdp hT N =>
    offGrid_of_stripTmpl hp S hdp hT N⟩
  rintro ⟨d, hgd, hdD, hT⟩ N
  have hdp : d ∣ p := dvd_trans hdD hDp
  have hof := offGrid_of_stripTmpl hp S hdp hT N
  have hJd : PrivJoint g d (cycProj S.L jtSeries S.û) N := privJoint_of_offGrid hgd le_rfl hof
  obtain ⟨k, hk⟩ := hdD
  rw [hk]
  exact privJoint_mul hgd hJd k

/-- **The least clause in the two list tests**: the template `d` of (1) is itself a joint period at
every signed reach, and is at most every joint period `c` (a multiple of `g`) at every signed reach,
so it is the least joint period in either test. -/
theorem stripPrivatePeriod_least_both {p : ℕ} (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    {g D : ℕ} (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p)
    (h1 : PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2)) :
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧
      (∀ N : ℤ, PrivJoint g d (cycProj S.L jtSeries S.û) N) ∧
      (∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) → d ≤ c) ∧
      ∀ c : ℕ, 0 < c → g ∣ c → (∀ N : ℤ, PrivJoint g c (cycProj S.L jtSeries S.û) N) → d ≤ c := by
  obtain ⟨d, hgd, hdD, hT, hleast⟩ := (stripPrivatePeriod hp S hg hgD hDp).1 h1
  have hdp : d ∣ p := dvd_trans hdD hDp
  refine ⟨d, hgd, hdD, hT, fun N => ?_, hleast, fun c hc hgc hcN => hleast c hc hgc (hcN _)⟩
  exact privJoint_of_offGrid hgd le_rfl (offGrid_of_stripTmpl hp S hdp hT N)

/-- **Non-vacuity of `stripPrivatePeriod`**: a strip with `g = 2`, `d_* = p = 4`, the hypothesis (1)
true, the least template `d = 2` a proper divisor of `d_*`, and `e(0) = 2`. -/
theorem stripPrivatePeriod_witness :
    ∃ S : AnyStrip LambdaField 4 jtSeries,
      PrivJoint 2 4 (cycProj S.L jtSeries S.û) (((4 : ℕ) : ℤ) - 2) ∧
        (∃ d : ℕ, 2 ∣ d ∧ d ∣ 4 ∧ d < 4 ∧ StripTmpl S d) := by
  obtain ⟨S, hJ, -, -, hT⟩ := fixed_hyps_proper_divisor
  exact ⟨S, hJ, 2, dvd_rfl, by norm_num, by norm_num, hT⟩

end SkewRestorationClock.Compensation
