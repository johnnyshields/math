/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/Calibration.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Grid.Gridded

/-!
# `lem:calibration`: both individual ratios are gridded through `t p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "Both individual ratios are gridded through `t p`."

The proof of the paper takes the least nongrid defect `m < t p` of the two ratios `R_±`.  Its
steps:

1. the two coefficients at `m` are nonzero and opposite, because `R_+ R_-` is gridded strictly below
   `t p` (`eq:strict-product`) and both ratios are gridded below `m`
   (`least_defect_opposite`, proved);
2. by `lem:extension` no large interval contains `m` in either read: a ratio gridded below the
   defect is gridded through every large interval opening at or before it (`not_mem_large`,
   proved from `ExtendsThrough`, the conclusion of `lem_extension_core` for the interval);
3. a nongrid defect of two opposite coefficients that lies in no large interval is impossible: a
   smaller component covering `m` is excluded by the strip row bounds and the border prefix
   comparison `eq:normal-border`, and the remaining defect vanishes on the normal although its
   letter field `ℚ(h_1, …, h_{S-1})` embeds there (`DefectExcluded`, the one named input).

`lem_calibration` assembles the three.  Missing from the formalization: `DefectExcluded` (the
geometry of step 3: `eq:borders` at the selected prime and the specialization at the normal).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open PowerSeries Finset

variable {K : Type*} [Field K] {p : ℕ}

/-- Two series with constant term one, gridded below `m` with `p ∤ m`: the coefficient of the
product at `m` is the sum of the two coefficients. -/
theorem coeff_mul_of_gridded_below {m : ℕ} (hm : ¬ p ∣ m) {f g : K⟦X⟧}
    (hf0 : constantCoeff f = 1) (hg0 : constantCoeff g = 1) (hf : GriddedBelow p m f)
    (hg : GriddedBelow p m g) : coeff m (f * g) = coeff m f + coeff m g := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_add_of_mem 0 m (Finset.mem_range.2 (Nat.succ_pos m))
    (Finset.mem_range.2 (Nat.lt_succ_self m)) (Ne.symm hm0)]
  · simp [coeff_zero_eq_constantCoeff_apply, hf0, hg0, add_comm]
  · intro x hx hne
    have hxm : x < m := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)) hne.2
    by_cases hd : p ∣ x
    · have hd' : ¬ p ∣ m - x := by
        intro h
        apply hm
        have := dvd_add hd h
        rwa [Nat.add_sub_cancel' hxm.le] at this
      rw [hg (m - x) (by have := hne.1; omega) hd', mul_zero]
    · rw [hf x hxm hd, zero_mul]

/-- **The least defects of the two ratios are opposite** (first step of `lem:calibration`): if
`R_+ R_-` is gridded below `t p`, both ratios have constant term one and are gridded below
`m < t p`, `p ∤ m`, then `[z^m] R_+ = -[z^m] R_-`. -/
theorem least_defect_opposite {t m : ℕ} (hmt : m < t * p) (hm : ¬ p ∣ m) {Rp Rm : K⟦X⟧}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hgp : GriddedBelow p m Rp)
    (hgm : GriddedBelow p m Rm) : coeff m Rp + coeff m Rm = 0 := by
  rw [← coeff_mul_of_gridded_below hm hp0 hm0 hgp hgm]
  exact hprod m hmt hm

/-- **`lem:extension` as consumed by `lem:calibration`**: for every large interval `[a p, (a+l) p
+ w]` of the mate in the read (`large a l`), a ratio gridded strictly before the interval is
gridded through it. -/
def ExtendsThrough (p w : ℕ) (large : ℕ → ℕ → Prop) (R : K⟦X⟧) : Prop :=
  ∀ a l, large a l → 0 < a → GriddedBelow p (a * p) R → GriddedBelow p ((a + l) * p + w + 1) R

/-- **No large interval contains a least defect** (second step of `lem:calibration`): a ratio
gridded below `m` that extends through every large interval has no nongrid coefficient at a
position `m` of a large interval. -/
theorem not_mem_large {w : ℕ} {large : ℕ → ℕ → Prop} {R : K⟦X⟧}
    (hext : ExtendsThrough p w large R) {m : ℕ} (hm : ¬ p ∣ m) (hg : GriddedBelow p m R)
    (hne : coeff m R ≠ 0) (hpos : ∀ a l, large a l → 0 < a) :
    ∀ a l, large a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w) := by
  rintro a l hl ⟨h1, h2⟩
  have := hext a l hl (hpos a l hl) (hg.mono h1) m (Nat.lt_succ_of_le h2) hm
  exact hne this

/-- **The geometric exclusion of `lem:calibration`** (named input).  A least nongrid defect
`m < t p` of the two ratios, with opposite coefficients and lying in no large interval, is
impossible.  The paper's argument: a smaller component covering `m` has its opening in a private
band and is excluded by the strip row bound; at `c' = m` an equal-end pair cannot cancel in the
paired sum; the border comparison `eq:normal-border` at a maximum prime with source ends `Γ_E` and
trial ends `Γ_K` (`eq:strict-product`) makes the defect vanish on the normal, which is impossible
because the field `ℚ(h_1, …, h_{S-1})` of the ratio coefficients through `m` embeds there. -/
def DefectExcluded (p w t : ℕ) (largeP largeM : ℕ → ℕ → Prop) (Rp Rm : K⟦X⟧) : Prop :=
  ∀ m, m < t * p → ¬ p ∣ m → GriddedBelow p m Rp → GriddedBelow p m Rm → coeff m Rp ≠ 0 →
    coeff m Rm ≠ 0 → coeff m Rp + coeff m Rm = 0 →
    (∀ a l, largeP a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) →
    (∀ a l, largeM a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) → False

/-- **`lem:calibration`.**  Both individual ratios are gridded through `t p`, from the strict
product (`eq:strict-product`), the extension through every large interval in both reads
(`lem:extension`) and the geometric exclusion of a least defect. -/
theorem lem_calibration {w t : ℕ} {largeP largeM : ℕ → ℕ → Prop}
    (hposP : ∀ a l, largeP a l → 0 < a) (hposM : ∀ a l, largeM a l → 0 < a)
    {Rp Rm : K⟦X⟧} (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm) (hex : DefectExcluded p w t largeP largeM Rp Rm) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  classical
  by_contra hcon
  -- the set of defects below `t p`
  have hD : ∃ m, m < t * p ∧ ¬ p ∣ m ∧ (coeff m Rp ≠ 0 ∨ coeff m Rm ≠ 0) := by
    by_contra hnone
    push Not at hnone
    apply hcon
    have hall : ∀ R : K⟦X⟧, (∀ m, m < t * p → ¬ p ∣ m → coeff m R = 0) →
        GriddedBelow p (t * p + 1) R := by
      intro R hR k hk hd
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · exact hR k hk' hd
      · exact absurd (dvd_mul_left p t) hd
    exact ⟨hall Rp fun m hm hd => (hnone m hm hd).1, hall Rm fun m hm hd => (hnone m hm hd).2⟩
  let m := Nat.find hD
  obtain ⟨hmt, hmd, hmne⟩ := Nat.find_spec hD
  have hmin : ∀ k < m, ¬ (k < t * p ∧ ¬ p ∣ k ∧ (coeff k Rp ≠ 0 ∨ coeff k Rm ≠ 0)) :=
    fun k hk => Nat.find_min hD hk
  have hgp : GriddedBelow p m Rp := fun k hk hd => by
    by_contra hne
    exact hmin k hk ⟨lt_trans hk hmt, hd, Or.inl hne⟩
  have hgm : GriddedBelow p m Rm := fun k hk hd => by
    by_contra hne
    exact hmin k hk ⟨lt_trans hk hmt, hd, Or.inr hne⟩
  have hopp := least_defect_opposite hmt hmd hp0 hm0 hprod hgp hgm
  have hnzp : coeff m Rp ≠ 0 := by
    rcases hmne with h | h
    · exact h
    · intro h0
      rw [h0, zero_add] at hopp
      exact h hopp
  have hnzm : coeff m Rm ≠ 0 := fun h0 => hnzp (by rw [h0, add_zero] at hopp; exact hopp)
  exact hex m hmt hmd hgp hgm hnzp hnzm hopp (not_mem_large hextp hmd hgp hnzp hposP)
    (not_mem_large hextm hmd hgm hnzm hposM)

end SkewRestorationClock.Grid
