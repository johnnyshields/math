/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CriticalGap
import ExtSinc.SimpleZeros

/-!
# A lobe is crossed exactly twice

The rank bookkeeping of §9 `lem:staircase-boundary-pair` of
`../shields-2026-exterior-sinc-hierarchies.tex` runs on "the real roots occur in complete
two-crossing lobe pairs".  This module proves the atom of that: on a gap `(x_j, x_{j+1})`, a level
strictly between `0` and the gap's critical value is attained **exactly twice**, once on each side
of the critical point.

Both halves come from `CriticalGap.exists_unique_critical_gap` — exactly one critical point per
gap — with nothing else:

* **at most once on each side**, because two crossings there would give Rolle a second critical
  point strictly between them, inside the same gap;
* **at least once on each side**, because `f` vanishes at the gap's endpoints and takes the
  critical value at `τ`, so the intermediate value theorem catches every level strictly between.

No sign of the derivative is computed and no monotonicity is established; Rolle does the work that
a monotonicity argument would otherwise need continuity of `f'` for.

## Main results

* `exists_unique_crossing_left`, `exists_unique_crossing_right` — **one crossing on each side**.
* `exists_two_crossings` — the lobe is crossed exactly twice, and the two are distinct.

Sorry-free.
-/

open Set

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### Rolle rules out a second crossing on one side -/

theorem injOn_of_no_critical (h : IsLPData γ x) {u v : ℝ}
    (hno : ∀ σ ∈ Ioo u v, deriv (lpReal γ x) σ ≠ 0) :
    Set.InjOn (lpReal γ x) (Icc u v) := by
  intro p hp q hq hpq
  by_contra hne
  have hcont : ∀ w z : ℝ, ContinuousOn (lpReal γ x) (Icc w z) :=
    fun _ _ => (continuous_lpReal h).continuousOn
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt (hcont p q) hpq
      (fun z _ => (hasDerivAt_lpReal h z).differentiableAt.hasDerivAt)
    exact hno ξ ⟨lt_of_le_of_lt hp.1 hξ.1, lt_of_lt_of_le hξ.2 hq.2⟩ h0
  · obtain ⟨ξ, hξ, h0⟩ := exists_hasDerivAt_eq_zero hlt (hcont q p) hpq.symm
      (fun z _ => (hasDerivAt_lpReal h z).differentiableAt.hasDerivAt)
    exact hno ξ ⟨lt_of_le_of_lt hq.1 hξ.1, lt_of_lt_of_le hξ.2 hp.2⟩ h0

/-! ### One crossing on each side -/

/-- **One crossing to the left of the critical point.**  Existence is the intermediate value
theorem between `f(x_j) = 0` and the critical value; uniqueness is Rolle against the gap's single
critical point. -/
theorem exists_unique_crossing_left (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1)))
    (huniq : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ)
    {c : ℝ} (hc : c ∈ Ioo (min 0 (lpReal γ x τ)) (max 0 (lpReal γ x τ))) :
    ∃! t : ℝ, t ∈ Ioo (x j) τ ∧ lpReal γ x t = c := by
  have hzero : lpReal γ x (x j) = 0 := (lpReal_eq_zero_iff h.toIsLPData _).mpr ⟨j, rfl⟩
  have hcont : ContinuousOn (lpReal γ x) (Icc (x j) τ) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  have hno : ∀ σ ∈ Ioo (x j) τ, deriv (lpReal γ x) σ ≠ 0 := by
    intro σ hσ h0
    have := huniq σ ⟨hσ.1, lt_trans hσ.2 hτ.2⟩ h0
    exact absurd this (ne_of_lt hσ.2)
  have hinj := injOn_of_no_critical h.toIsLPData hno
  -- Existence.
  have hex : ∃ t ∈ Ioo (x j) τ, lpReal γ x t = c := by
    rcases lt_trichotomy (lpReal γ x τ) 0 with hneg | hzeroτ | hpos
    · have hmin : min 0 (lpReal γ x τ) = lpReal γ x τ := min_eq_right hneg.le
      have hmax : max 0 (lpReal γ x τ) = 0 := max_eq_left hneg.le
      rw [hmin, hmax] at hc
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo' hτ.1.le hcont
        (by rw [hzero]; exact ⟨hc.1, hc.2⟩)
      exact ⟨t, ht, hval⟩
    · exfalso
      rw [hzeroτ] at hc
      simp at hc
    · have hmin : min 0 (lpReal γ x τ) = 0 := min_eq_left hpos.le
      have hmax : max 0 (lpReal γ x τ) = lpReal γ x τ := max_eq_right hpos.le
      rw [hmin, hmax] at hc
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo hτ.1.le hcont
        (by rw [hzero]; exact ⟨hc.1, hc.2⟩)
      exact ⟨t, ht, hval⟩
  obtain ⟨t, ht, hval⟩ := hex
  refine ⟨t, ⟨ht, hval⟩, fun s hs => ?_⟩
  exact hinj (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self ht) (by rw [hs.2, hval])

/-- **One crossing to the right of the critical point.**  The mirror statement, against
`f(x_{j+1}) = 0`. -/
theorem exists_unique_crossing_right (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1)))
    (huniq : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ)
    {c : ℝ} (hc : c ∈ Ioo (min 0 (lpReal γ x τ)) (max 0 (lpReal γ x τ))) :
    ∃! t : ℝ, t ∈ Ioo τ (x (j + 1)) ∧ lpReal γ x t = c := by
  have hzero : lpReal γ x (x (j + 1)) = 0 := (lpReal_eq_zero_iff h.toIsLPData _).mpr ⟨j + 1, rfl⟩
  have hcont : ContinuousOn (lpReal γ x) (Icc τ (x (j + 1))) :=
    (continuous_lpReal h.toIsLPData).continuousOn
  have hno : ∀ σ ∈ Ioo τ (x (j + 1)), deriv (lpReal γ x) σ ≠ 0 := by
    intro σ hσ h0
    have := huniq σ ⟨lt_trans hτ.1 hσ.1, hσ.2⟩ h0
    exact absurd this.symm (ne_of_lt hσ.1)
  have hinj := injOn_of_no_critical h.toIsLPData hno
  have hex : ∃ t ∈ Ioo τ (x (j + 1)), lpReal γ x t = c := by
    rcases lt_trichotomy (lpReal γ x τ) 0 with hneg | hzeroτ | hpos
    · have hmin : min 0 (lpReal γ x τ) = lpReal γ x τ := min_eq_right hneg.le
      have hmax : max 0 (lpReal γ x τ) = 0 := max_eq_left hneg.le
      rw [hmin, hmax] at hc
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo hτ.2.le hcont
        (by rw [hzero]; exact ⟨hc.1, hc.2⟩)
      exact ⟨t, ht, hval⟩
    · exfalso
      rw [hzeroτ] at hc
      simp at hc
    · have hmin : min 0 (lpReal γ x τ) = 0 := min_eq_left hpos.le
      have hmax : max 0 (lpReal γ x τ) = lpReal γ x τ := max_eq_right hpos.le
      rw [hmin, hmax] at hc
      obtain ⟨t, ht, hval⟩ := intermediate_value_Ioo' hτ.2.le hcont
        (by rw [hzero]; exact ⟨hc.1, hc.2⟩)
      exact ⟨t, ht, hval⟩
  obtain ⟨t, ht, hval⟩ := hex
  refine ⟨t, ⟨ht, hval⟩, fun s hs => ?_⟩
  exact hinj (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self ht) (by rw [hs.2, hval])

/-! ### The lobe is crossed exactly twice -/

/-- **The two-crossing lobe.**  A level strictly between `0` and the gap's critical value is
attained exactly twice in the gap, once on each side of the critical point — and the two crossings
are distinct.  This is what "the real roots occur in complete two-crossing lobe pairs" asserts of
one lobe. -/
theorem exists_two_crossings (h : IsLPOrdered γ x) {j : ℕ} {τ : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1)))
    (huniq : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ)
    {c : ℝ} (hc : c ∈ Ioo (min 0 (lpReal γ x τ)) (max 0 (lpReal γ x τ))) :
    ∃ t₁ t₂ : ℝ, t₁ ∈ Ioo (x j) τ ∧ t₂ ∈ Ioo τ (x (j + 1)) ∧
      lpReal γ x t₁ = c ∧ lpReal γ x t₂ = c ∧ t₁ < t₂ ∧
      ∀ s ∈ Ioo (x j) (x (j + 1)), lpReal γ x s = c → s = t₁ ∨ s = t₂ := by
  obtain ⟨t₁, ⟨ht₁, hv₁⟩, hu₁⟩ := exists_unique_crossing_left h hτ huniq hc
  obtain ⟨t₂, ⟨ht₂, hv₂⟩, hu₂⟩ := exists_unique_crossing_right h hτ huniq hc
  refine ⟨t₁, t₂, ht₁, ht₂, hv₁, hv₂, lt_trans ht₁.2 ht₂.1, fun s hs hvs => ?_⟩
  rcases lt_trichotomy s τ with hlt | heq | hgt
  · exact Or.inl (hu₁ s ⟨⟨hs.1, hlt⟩, hvs⟩)
  · exfalso
    rw [heq] at hvs
    rcases lt_trichotomy (lpReal γ x τ) 0 with hneg | hz | hpos
    · rw [min_eq_right hneg.le, max_eq_left hneg.le, ← hvs] at hc
      exact absurd hc.1 (lt_irrefl _)
    · rw [hz] at hc; simp at hc
    · rw [min_eq_left hpos.le, max_eq_right hpos.le, ← hvs] at hc
      exact absurd hc.2 (lt_irrefl _)
  · exact Or.inr (hu₂ s ⟨⟨hgt, hs.2⟩, hvs⟩)

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.exists_unique_crossing_left' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms exists_unique_crossing_left

/--
info: 'ExtSinc.exists_two_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_two_crossings

end ExtSinc
