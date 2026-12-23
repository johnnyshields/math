/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateProp.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateLeast

/-!
# `prop:private-period` as one statement for a strip

"The following conditions are equivalent. (1) On private rows the lists `p_t` have period `d_*` for
`t ≥ 2 - d_*`. (2) On private rows the lists have period `d_*` at every signed reach. (3) There is a
template at some `g ∣ d ∣ d_*`. When these conditions hold, the least such `d` is the least joint
period among multiples of `g` in either list test. A template at `d` gives period `d` at every
signed reach on all rows off the `d`-grid."

`privatePeriod_tfae` is the equivalence, `privatePeriod_least` the least clause, for a strip `S` and
`D = d_*`, from `StripLeast S` (the one statement of the proposition that is not algebra over
`PrivJoint`: `(1) ⇒ (3)`).

Sorry-free; `StripLeast S` is a hypothesis.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

variable {p : ℕ}

/-- **The equivalence of `prop:private-period`** for one strip. -/
theorem privatePeriod_tfae (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (hSL : StripLeast S) {g D : ℕ} (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p) :
    List.TFAE
      [PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2),
       ∀ N : ℤ, PrivJoint g D (cycProj S.L jtSeries S.û) N,
       ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d] := by
  have hD0 : 0 < D := Nat.pos_of_ne_zero fun h => by subst h; omega
  tfae_have 1 → 3 := fun h => by
    obtain ⟨d, hgd, hdD, hT, -⟩ := hSL g D hg hgD hDp h
    exact ⟨d, hgd, hdD, hT⟩
  tfae_have 3 → 2 := fun ⟨d, hgd, hdD, hT⟩ N => by
    have hdp : d ∣ p := dvd_trans hdD hDp
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; simp at hdD; omega
    have hJd : PrivJoint g d (cycProj S.L jtSeries S.û) N :=
      privJoint_of_offGrid hgd le_rfl (offGrid_of_stripTmpl hp S hdp hT N)
    obtain ⟨k, hk⟩ := hdD
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; omega
    have := (isJoint_mul (show IsJoint g (cycProj S.L jtSeries S.û) N d from ⟨hd0, hgd, hJd⟩) k hk0).2.2
    rw [hk]
    exact this
  tfae_have 2 → 1 := fun h => h _
  tfae_finish

/-- **The least clause of `prop:private-period`.**  Under (1) the least template `d` is also the least
joint period among multiples of `g`, in the test through depth `D - 2` and in the test at every
signed reach, and `d` itself has period `d` at every signed reach on the rows off the `d`-grid. -/
theorem privatePeriod_least (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (hSL : StripLeast S) {g D : ℕ} (hg : 2 ≤ g) (hgD : g ∣ D) (hDp : D ∣ p)
    (h : PrivJoint g D (cycProj S.L jtSeries S.û) ((D : ℤ) - 2)) :
    ∃ d : ℕ, g ∣ d ∧ d ∣ D ∧ StripTmpl S d ∧
      (∀ N : ℤ, OffGridPeriodic N d (cycProj S.L jtSeries S.û)) ∧
      (∀ c : ℕ, 0 < c → g ∣ c → PrivJoint g c (cycProj S.L jtSeries S.û) ((D : ℤ) - 2) → d ≤ c) ∧
      (∀ c : ℕ, 0 < c → g ∣ c → (∀ N : ℤ, PrivJoint g c (cycProj S.L jtSeries S.û) N) → d ≤ c) ∧
      (∀ d' : ℕ, g ∣ d' → d' ∣ D → StripTmpl S d' → d ≤ d') := by
  obtain ⟨d, hgd, hdD, hT, hmin⟩ := hSL g D hg hgD hDp h
  have hdp : d ∣ p := dvd_trans hdD hDp
  refine ⟨d, hgd, hdD, hT, fun N => offGrid_of_stripTmpl hp S hdp hT N, hmin,
    fun c hc hgc hall => hmin c hc hgc (hall _), fun d' hgd' hd'D hT' => ?_⟩
  have hd'p : d' ∣ p := dvd_trans hd'D hDp
  have hd'0 : 0 < d' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hd'D; subst hd'D; omega
  exact hmin d' hd'0 hgd'
    (privJoint_of_offGrid hgd' (by simp) (offGrid_of_stripTmpl hp S hd'p hT' ((D : ℤ) - 2)))

end SkewRestorationClock.Domino
