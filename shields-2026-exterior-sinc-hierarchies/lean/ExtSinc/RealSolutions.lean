/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.LobeCrossing
import ExtSinc.InfiniteLevels
import ExtSinc.BoundaryPair

/-!
# Real solutions of a negative level, and the lobes they sit in

The rank bookkeeping of §9 `lem:staircase-boundary-pair` of
`../shields-2026-exterior-sinc-hierarchies.tex` needs three things about the real solutions of
`f(t) = c` at a negative level, beyond `LobeCrossing`'s two-crossing structure:

* every real solution sits in a **gap** `(x_j, x_{j+1})` — nothing below the first zero can solve
  a negative level, because `f` is positive there (`f(0) = 1` and `f` does not vanish before
  `x_0`);
* a lobe is inside or outside a given radius **as a unit** — `f < c` strictly between the two
  crossings, so a radius at which `f > c` cannot separate them.  That radius is exactly what
  `BoundaryPair.lpReal_gt_of_conj_pair` supplies at the boundary pair;
* a fixed-point-free involution on a finite index set forces an even cardinality, in the
  `Finset` form the nonreal nodes need.

Together with `BoundaryPair.FactoredOn.conj_node_mem` these are the paper's "the real roots occur
in complete two-crossing lobe pairs" and "the nonreal roots occur in conjugate pairs".
`exists_lobeData` closes the gap that made the partner ill-defined: a simple real solution of a
negative level *is* one of its lobe's two crossings, so the partner is a function of the solution,
and `LobeData.lt_iff_lt_of_gt` keeps it on the same side of the radius.

## Main results

* `lpReal_pos_of_lt_head` — `f > 0` below the first zero.
* `exists_gap_of_gt_head`, `exists_gap_of_neg_level` — **every real solution sits in a gap**.
* `LobeData` — the two-crossing structure of one lobe at a negative level, bundled.
* `LobeData.lpReal_lt_of_between` — `f < c` strictly between the crossings.
* `LobeData.lt_iff_lt_of_gt` — **a lobe is inside or outside a radius as a unit**.
* `crit_lt_of_solution`, `exists_lobeData` — **every simple real solution is one of its lobe's
  two crossings**, so the partner is a function of the solution.
* `even_card_of_involutive_no_fixed_on` — the `Finset` parity.
* `even_card_of_real_solutions` — **the real solutions below a radius are even in number**.
* `Shields.FactoredOn.even_card_lt_radius` — **the enclosed count is even**, real and nonreal
  together.

Sorry-free.
-/

open Set

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### Nothing below the first zero solves a negative level -/

/-- **`f` is positive below its first zero.**  It is `1` at the origin and does not vanish there,
so a negative value would put a zero in between. -/
theorem lpReal_pos_of_lt_head (h : IsLPOrdered γ x) {t : ℝ} (ht : t < x 0) :
    0 < lpReal γ x t := by
  have hne : ∀ s : ℝ, s < x 0 → lpReal γ x s ≠ 0 := by
    intro s hs hzero
    obtain ⟨n, hn⟩ := (lpReal_eq_zero_iff h.toIsLPData s).mp hzero
    exact absurd hs (not_lt.mpr (hn ▸ h.mono.monotone (Nat.zero_le n)))
  have hone : lpReal γ x 0 = 1 := lpReal_zero
  have hcont : Continuous (lpReal γ x) := continuous_lpReal h.toIsLPData
  rcases lt_trichotomy (lpReal γ x t) 0 with hneg | hzero | hpos
  · exfalso
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · obtain ⟨w, hw, hval⟩ := intermediate_value_Icc hlt.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (lpReal γ x t) (lpReal γ x 0) by
          rw [hone]; exact ⟨hneg.le, zero_le_one⟩)
      exact hne w (lt_of_le_of_lt hw.2 (h.pos 0)) hval
    · rw [heq, hone] at hneg; linarith
    · obtain ⟨w, hw, hval⟩ := intermediate_value_Icc' hgt.le hcont.continuousOn
        (show (0 : ℝ) ∈ Icc (lpReal γ x t) (lpReal γ x 0) by
          rw [hone]; exact ⟨hneg.le, zero_le_one⟩)
      exact hne w (lt_of_le_of_lt hw.2 ht) hval
  · exact absurd hzero (hne t ht)
  · exact hpos

/-! ### Every real solution sits in a gap -/

/-- Above the first zero and off every zero, a real number sits in a gap.  Same argument as
`CriticalGap`'s, with the critical-point hypothesis dropped. -/
theorem exists_gap_of_gt_head (h : IsLPOrdered γ x) {t : ℝ} (ht0 : x 0 < t)
    (hne : ∀ n, x n ≠ t) : ∃ j, t ∈ Ioo (x j) (x (j + 1)) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_atTop_of_isLPData h.toIsLPData).eventually_ge_atTop t)
  have hbound : ∀ n, x n < t → n < N := fun n hp => by
    by_contra hc
    exact absurd (hN n (not_lt.mp hc)) (not_le.mpr hp)
  refine ⟨Nat.findGreatest (fun n => x n < t) N, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun n => x n < t) (Nat.zero_le N) ht0
  · have hnot : ¬ (x (Nat.findGreatest (fun n => x n < t) N + 1) < t) := by
      by_cases hle : Nat.findGreatest (fun n => x n < t) N + 1 ≤ N
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle
      · intro hp
        exact hle (by have := hbound _ hp; omega)
    exact lt_of_le_of_ne (not_lt.mp hnot) (hne _).symm

/-- **Every real solution of a negative level sits in a gap.**  Below the first zero `f` is
positive, and at a zero it vanishes. -/
theorem exists_gap_of_neg_level (h : IsLPOrdered γ x) {c t : ℝ} (hc : c < 0)
    (hval : lpReal γ x t = c) : ∃ j, t ∈ Ioo (x j) (x (j + 1)) := by
  have hne : ∀ n, x n ≠ t := by
    intro n hn
    have : lpReal γ x t = 0 := (lpReal_eq_zero_iff h.toIsLPData t).mpr ⟨n, hn⟩
    rw [hval] at this
    exact absurd this (ne_of_lt hc)
  have hgt : x 0 < t := by
    by_contra hle
    have := lpReal_pos_of_lt_head h (lt_of_le_of_ne (not_lt.mp hle) (hne 0).symm)
    rw [hval] at this
    linarith
  exact exists_gap_of_gt_head h hgt hne

/-! ### One lobe at a negative level -/

/-- The two-crossing structure of a single lobe at a negative level, bundled — the output of
`LobeCrossing.exists_two_crossings` once the level is below zero. -/
structure LobeData (γ : ℝ) (x : ℕ → ℝ) (j : ℕ) (c : ℝ) where
  /-- The gap's critical point. -/
  τ : ℝ
  /-- The left crossing. -/
  t₁ : ℝ
  /-- The right crossing. -/
  t₂ : ℝ
  hτ : τ ∈ Ioo (x j) (x (j + 1))
  ht₁ : t₁ ∈ Ioo (x j) τ
  ht₂ : t₂ ∈ Ioo τ (x (j + 1))
  hv₁ : lpReal γ x t₁ = c
  hv₂ : lpReal γ x t₂ = c
  hcrit : lpReal γ x τ < c
  hnocrit : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ
  huniq : ∀ s ∈ Ioo (x j) (x (j + 1)), lpReal γ x s = c → s = t₁ ∨ s = t₂

namespace LobeData

variable {j : ℕ} {c : ℝ} (D : LobeData γ x j c)

theorem lt : D.t₁ < D.t₂ := lt_trans D.ht₁.2 D.ht₂.1

theorem tau_mem : D.τ ∈ Ioo D.t₁ D.t₂ := ⟨D.ht₁.2, D.ht₂.1⟩

theorem subset_gap : Ioo D.t₁ D.t₂ ⊆ Ioo (x j) (x (j + 1)) :=
  fun _s hs => ⟨lt_trans D.ht₁.1 hs.1, lt_trans hs.2 D.ht₂.2⟩

theorem ne : D.t₁ ≠ D.t₂ := ne_of_lt D.lt

theorem mem_left : D.t₁ ∈ Ioo (x j) (x (j + 1)) := ⟨D.ht₁.1, lt_trans D.ht₁.2 D.hτ.2⟩

theorem mem_right : D.t₂ ∈ Ioo (x j) (x (j + 1)) := ⟨lt_trans D.hτ.1 D.ht₂.1, D.ht₂.2⟩

/-- **Both crossings are simple.**  The gap's only critical point is `τ`, and neither crossing is
`τ`. -/
theorem deriv_ne_zero_left : deriv (lpReal γ x) D.t₁ ≠ 0 :=
  fun h0 => absurd (D.hnocrit D.t₁ D.mem_left h0) (ne_of_lt D.ht₁.2)

theorem deriv_ne_zero_right : deriv (lpReal γ x) D.t₂ ≠ 0 :=
  fun h0 => absurd (D.hnocrit D.t₂ D.mem_right h0) (ne_of_gt D.ht₂.1)

/-- **Between the two crossings the level is undershot.**  A third crossing is excluded by
uniqueness, and a value above `c` would put one between that point and the critical point. -/
theorem lpReal_lt_of_between (h : IsLPOrdered γ x) {s : ℝ} (hs : s ∈ Ioo D.t₁ D.t₂) :
    lpReal γ x s < c := by
  by_contra hge
  rw [not_lt] at hge
  have hcont : Continuous (lpReal γ x) := continuous_lpReal h.toIsLPData
  rcases eq_or_lt_of_le hge with heq | hgt
  · rcases D.huniq s (D.subset_gap hs) heq.symm with h1 | h1
    · exact absurd h1 (ne_of_gt hs.1)
    · exact absurd h1 (ne_of_lt hs.2)
  · -- `f(τ) < c < f(s)`, so the intermediate value theorem finds a third crossing.
    have hτs : D.τ ≠ s := fun he => absurd (he ▸ D.hcrit) (not_lt.mpr hge)
    rcases lt_or_gt_of_ne hτs with hlt | hlt
    · obtain ⟨w, hw, hval⟩ := intermediate_value_Ioo hlt.le hcont.continuousOn
        (show c ∈ Ioo (lpReal γ x D.τ) (lpReal γ x s) from ⟨D.hcrit, hgt⟩)
      have hwmem : w ∈ Ioo D.t₁ D.t₂ :=
        ⟨lt_trans D.tau_mem.1 hw.1, lt_trans hw.2 hs.2⟩
      rcases D.huniq w (D.subset_gap hwmem) hval with h1 | h1
      · exact absurd h1 (ne_of_gt hwmem.1)
      · exact absurd h1 (ne_of_lt hwmem.2)
    · obtain ⟨w, hw, hval⟩ := intermediate_value_Ioo' hlt.le hcont.continuousOn
        (show c ∈ Ioo (lpReal γ x D.τ) (lpReal γ x s) from ⟨D.hcrit, hgt⟩)
      have hwmem : w ∈ Ioo D.t₁ D.t₂ :=
        ⟨lt_trans hs.1 hw.1, lt_trans hw.2 D.tau_mem.2⟩
      rcases D.huniq w (D.subset_gap hwmem) hval with h1 | h1
      · exact absurd h1 (ne_of_gt hwmem.1)
      · exact absurd h1 (ne_of_lt hwmem.2)

/-- **A lobe is inside or outside a radius as a unit.**  A radius at which `f` exceeds `c` cannot
lie between the two crossings, nor be one of them, so it is below both or above both.  At the
boundary pair that hypothesis is `BoundaryPair.lpReal_gt_of_conj_pair`. -/
theorem lt_iff_lt_of_gt (h : IsLPOrdered γ x) {R : ℝ} (hR : c < lpReal γ x R) :
    D.t₁ < R ↔ D.t₂ < R := by
  have hnot : R ∉ Icc D.t₁ D.t₂ := by
    intro hmem
    rcases eq_or_lt_of_le hmem.1 with he | hlt
    · rw [← he, D.hv₁] at hR; exact absurd hR (lt_irrefl c)
    rcases eq_or_lt_of_le hmem.2 with he | hlt2
    · rw [he, D.hv₂] at hR; exact absurd hR (lt_irrefl c)
    exact absurd (D.lpReal_lt_of_between h ⟨hlt, hlt2⟩) (not_lt.mpr hR.le)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  constructor
  · intro h1
    rcases hnot with h2 | h2
    · exact absurd h1 (not_lt.mpr h2.le)
    · exact h2
  · intro h1
    exact lt_trans D.lt h1

end LobeData

/-! ### Every real solution is one of its lobe's two crossings -/

/-- `f` does not vanish strictly inside a gap: its zeros are the gap's endpoints. -/
theorem lpReal_ne_zero_of_mem_gap (h : IsLPOrdered γ x) {j : ℕ} {s : ℝ}
    (hs : s ∈ Ioo (x j) (x (j + 1))) : lpReal γ x s ≠ 0 := by
  intro hzero
  obtain ⟨n, hn⟩ := (lpReal_eq_zero_iff h.toIsLPData s).mp hzero
  rw [← hn] at hs
  have h1 : j < n := h.mono.lt_iff_lt.mp hs.1
  have h2 : n < j + 1 := h.mono.lt_iff_lt.mp hs.2
  omega

/-- **The gap's critical value undershoots any level it attains.**  If `f` takes the negative
value `c` somewhere in the gap other than at the critical point, then the critical value is
strictly below `c`: otherwise injectivity on one side of the critical point, or the absence of a
zero inside the gap, is contradicted. -/
theorem crit_lt_of_solution (h : IsLPOrdered γ x) {j : ℕ} {τ t c : ℝ}
    (hτ : τ ∈ Ioo (x j) (x (j + 1)))
    (huniqτ : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ)
    (htj : t ∈ Ioo (x j) (x (j + 1))) (hval : lpReal γ x t = c) (hc : c < 0) (hne : t ≠ τ) :
    lpReal γ x τ < c := by
  have hcont : Continuous (lpReal γ x) := continuous_lpReal h.toIsLPData
  have hτne : lpReal γ x τ ≠ 0 := lpReal_ne_zero_of_mem_gap h hτ
  by_contra hge
  rw [not_lt] at hge
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `t < τ`: work on `[x_j, τ]`.
    have hno : ∀ σ ∈ Ioo (x j) τ, deriv (lpReal γ x) σ ≠ 0 := by
      intro σ hσ h0
      exact absurd (huniqτ σ ⟨hσ.1, lt_trans hσ.2 hτ.2⟩ h0) (ne_of_lt hσ.2)
    have hinj := injOn_of_no_critical h.toIsLPData hno
    have htmem : t ∈ Icc (x j) τ := ⟨htj.1.le, hlt.le⟩
    have hτmem : τ ∈ Icc (x j) τ := ⟨hτ.1.le, le_rfl⟩
    rcases eq_or_lt_of_le hge with heq | hgt'
    · exact hne (hinj htmem hτmem (by rw [hval, heq]))
    · rcases lt_trichotomy (lpReal γ x τ) 0 with hneg | hz | hpos
      · -- `c < f(τ) < 0`: the level `f(τ)` is met on `[x_j, t]` as well.
        have hzero : lpReal γ x (x j) = 0 := (lpReal_eq_zero_iff h.toIsLPData _).mpr ⟨j, rfl⟩
        obtain ⟨w, hw, hvw⟩ := intermediate_value_Ioo' htj.1.le hcont.continuousOn
          (show lpReal γ x τ ∈ Ioo (lpReal γ x t) (lpReal γ x (x j)) by
            rw [hval, hzero]; exact ⟨hgt', hneg⟩)
        exact absurd (hinj ⟨hw.1.le, le_of_lt (lt_trans hw.2 hlt)⟩ hτmem hvw)
          (ne_of_lt (lt_trans hw.2 hlt))
      · exact hτne hz
      · -- `f(τ) > 0 > c`: a zero of `f` appears strictly inside the gap.
        obtain ⟨w, hw, hvw⟩ := intermediate_value_Ioo hlt.le hcont.continuousOn
          (show (0 : ℝ) ∈ Ioo (lpReal γ x t) (lpReal γ x τ) by rw [hval]; exact ⟨hc, hpos⟩)
        exact lpReal_ne_zero_of_mem_gap h
          ⟨lt_trans htj.1 hw.1, lt_trans hw.2 hτ.2⟩ hvw
  · -- `τ < t`: the mirror argument on `[τ, x_{j+1}]`.
    have hno : ∀ σ ∈ Ioo τ (x (j + 1)), deriv (lpReal γ x) σ ≠ 0 := by
      intro σ hσ h0
      exact absurd (huniqτ σ ⟨lt_trans hτ.1 hσ.1, hσ.2⟩ h0).symm (ne_of_lt hσ.1)
    have hinj := injOn_of_no_critical h.toIsLPData hno
    have htmem : t ∈ Icc τ (x (j + 1)) := ⟨hgt.le, htj.2.le⟩
    have hτmem : τ ∈ Icc τ (x (j + 1)) := ⟨le_rfl, hτ.2.le⟩
    rcases eq_or_lt_of_le hge with heq | hgt'
    · exact hne (hinj htmem hτmem (by rw [hval, heq]))
    · rcases lt_trichotomy (lpReal γ x τ) 0 with hneg | hz | hpos
      · have hzero : lpReal γ x (x (j + 1)) = 0 :=
          (lpReal_eq_zero_iff h.toIsLPData _).mpr ⟨j + 1, rfl⟩
        obtain ⟨w, hw, hvw⟩ := intermediate_value_Ioo htj.2.le hcont.continuousOn
          (show lpReal γ x τ ∈ Ioo (lpReal γ x t) (lpReal γ x (x (j + 1))) by
            rw [hval, hzero]; exact ⟨hgt', hneg⟩)
        exact absurd (hinj ⟨le_of_lt (lt_trans hgt hw.1), hw.2.le⟩ hτmem hvw)
          (ne_of_gt (lt_trans hgt hw.1))
      · exact hτne hz
      · obtain ⟨w, hw, hvw⟩ := intermediate_value_Ioo' hgt.le hcont.continuousOn
          (show (0 : ℝ) ∈ Ioo (lpReal γ x t) (lpReal γ x τ) by rw [hval]; exact ⟨hc, hpos⟩)
        exact lpReal_ne_zero_of_mem_gap h
          ⟨lt_trans hτ.1 hw.1, lt_trans hw.2 htj.2⟩ hvw

/-- **Every simple real solution of a negative level is one of its lobe's two crossings.**  This is
what makes the lobe partner a function of the solution, and hence the pairing of the real
solutions below a radius a genuine involution. -/
theorem exists_lobeData (h : IsLPOrdered γ x) {c t : ℝ} (hc : c < 0)
    (hval : lpReal γ x t = c) (hsimple : deriv (lpReal γ x) t ≠ 0) :
    ∃ (j : ℕ) (D : LobeData γ x j c), t = D.t₁ ∨ t = D.t₂ := by
  obtain ⟨j, htj⟩ := exists_gap_of_neg_level h hc hval
  obtain ⟨τ, ⟨hτ, hcritτ⟩, huniqτ'⟩ := exists_unique_critical_gap h j
  have huniqτ : ∀ σ ∈ Ioo (x j) (x (j + 1)), deriv (lpReal γ x) σ = 0 → σ = τ :=
    fun σ hσ h0 => huniqτ' σ ⟨hσ, h0⟩
  have hne : t ≠ τ := fun he => hsimple (he ▸ hcritτ)
  have hlt := crit_lt_of_solution h hτ huniqτ htj hval hc hne
  have hc' : c ∈ Ioo (min 0 (lpReal γ x τ)) (max 0 (lpReal γ x τ)) := by
    rw [min_eq_right (le_of_lt (lt_trans hlt hc)), max_eq_left (le_of_lt (lt_trans hlt hc))]
    exact ⟨hlt, hc⟩
  obtain ⟨t₁, t₂, ht₁, ht₂, hv₁, hv₂, -, huniq⟩ := exists_two_crossings h hτ huniqτ hc'
  exact ⟨j, ⟨τ, t₁, t₂, hτ, ht₁, ht₂, hv₁, hv₂, hlt, huniqτ, huniq⟩, huniq t htj hval⟩

/-! ### The `Finset` parity -/

/-- A fixed-point-free involution of a finite set forces an even cardinality — the `Finset` form,
for the nonreal nodes sitting inside a radius. -/
theorem even_card_of_involutive_no_fixed_on {α : Type*} [LinearOrder α]
    (s : Finset α) (σ : α → α) (hmaps : ∀ i ∈ s, σ i ∈ s)
    (hinv : ∀ i ∈ s, σ (σ i) = i) (hnofix : ∀ i ∈ s, σ i ≠ i) : Even s.card := by
  classical
  set u : Finset α := s.filter fun i => i < σ i with hu
  set v : Finset α := s.filter fun i => ¬ (i < σ i) with hv
  have hinj : Set.InjOn σ s := by
    intro p hp q hq hpq
    rw [← hinv p hp, ← hinv q hq, hpq]
  have himage : u.image σ = v := by
    refine Finset.Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      simp only [hu, Finset.mem_filter] at hi
      simp only [hv, Finset.mem_filter, hinv i hi.1, not_lt]
      exact ⟨hmaps i hi.1, hi.2.le⟩
    · simp only [hv, Finset.mem_filter, not_lt] at hy
      refine Finset.mem_image.mpr ⟨σ y, ?_, hinv y hy.1⟩
      simp only [hu, Finset.mem_filter, hinv y hy.1]
      exact ⟨hmaps y hy.1, lt_of_le_of_ne hy.2 (hnofix y hy.1)⟩
  have hcard : v.card = u.card := by
    rw [← himage, Finset.card_image_of_injOn]
    exact fun p hp q hq hpq =>
      hinj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
  have hsum := Finset.card_filter_add_card_filter_not (s := s) (p := fun i => i < σ i)
  rw [← hu, ← hv, hcard] at hsum
  exact ⟨u.card, by omega⟩

/-! ### The lobe of a solution is unique, and the partner is an involution -/

/-- **Two lobes sharing a crossing are the same lobe.**  The gaps are disjoint, so the indices
agree; within one gap each lobe's uniqueness clause pins the other's crossings, and the ordering
`t₁ < t₂` fixes which is which. -/
theorem LobeData.eq_of_shared (h : IsLPOrdered γ x) {j j' : ℕ} {c t : ℝ}
    (D : LobeData γ x j c) (D' : LobeData γ x j' c)
    (hmem : t = D.t₁ ∨ t = D.t₂) (hmem' : t = D'.t₁ ∨ t = D'.t₂) :
    D.t₁ = D'.t₁ ∧ D.t₂ = D'.t₂ := by
  have hg : t ∈ Ioo (x j) (x (j + 1)) := by
    rcases hmem with rfl | rfl
    exacts [D.mem_left, D.mem_right]
  have hg' : t ∈ Ioo (x j') (x (j' + 1)) := by
    rcases hmem' with rfl | rfl
    exacts [D'.mem_left, D'.mem_right]
  have hjj : j = j' := by
    have h1 : j < j' + 1 := h.mono.lt_iff_lt.mp (lt_trans hg.1 hg'.2)
    have h2 : j' < j + 1 := h.mono.lt_iff_lt.mp (lt_trans hg'.1 hg.2)
    omega
  subst hjj
  have hleft : D.t₁ = D'.t₁ := by
    rcases D'.huniq D.t₁ D.mem_left D.hv₁ with he | he
    · exact he
    · exfalso
      have h2 : D'.t₁ < D.t₁ := by rw [he]; exact D'.lt
      rcases D.huniq D'.t₁ D'.mem_left D'.hv₁ with he' | he'
      · exact absurd he' (ne_of_lt h2)
      · have h3 : D.t₂ < D.t₁ := by rw [← he']; exact h2
        linarith [D.lt]
  refine ⟨hleft, ?_⟩
  rcases D'.huniq D.t₂ D.mem_right D.hv₂ with he | he
  · exfalso
    have : D.t₂ = D.t₁ := by rw [he, ← hleft]
    exact absurd this (ne_of_gt D.lt)
  · exact he

/-- **The lobe partner of a simple real solution.**  Every simple solution of a negative level is
one crossing of a unique lobe; the partner is the other crossing.  Packaged as a total function so
that `even_card_of_involutive_no_fixed_on` applies. -/
theorem exists_lobePartner (h : IsLPOrdered γ x) {c : ℝ} (hc : c < 0) :
    ∃ σ : ℝ → ℝ, ∀ t : ℝ, lpReal γ x t = c → deriv (lpReal γ x) t ≠ 0 →
      ∃ (j : ℕ) (D : LobeData γ x j c),
        (t = D.t₁ ∧ σ t = D.t₂) ∨ (t = D.t₂ ∧ σ t = D.t₁) := by
  classical
  have htot : ∀ t : ℝ, ∃ y : ℝ, lpReal γ x t = c → deriv (lpReal γ x) t ≠ 0 →
      ∃ (j : ℕ) (D : LobeData γ x j c), (t = D.t₁ ∧ y = D.t₂) ∨ (t = D.t₂ ∧ y = D.t₁) := by
    intro t
    by_cases ht : lpReal γ x t = c ∧ deriv (lpReal γ x) t ≠ 0
    · obtain ⟨j, D, hDt⟩ := exists_lobeData h hc ht.1 ht.2
      rcases hDt with h1 | h1
      · exact ⟨D.t₂, fun _ _ => ⟨j, D, Or.inl ⟨h1, rfl⟩⟩⟩
      · exact ⟨D.t₁, fun _ _ => ⟨j, D, Or.inr ⟨h1, rfl⟩⟩⟩
    · exact ⟨t, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose σ hσ using htot
  exact ⟨σ, hσ⟩

/-- **The simple real solutions of a negative level below a radius are even in number.**

The lobe partner is an involution without fixed points on that set: it stays a simple solution
because the gap has one critical point, and it stays below the radius because
`LobeData.lt_iff_lt_of_gt` keeps a lobe on one side of a radius at which `f` exceeds the level.
That radius hypothesis is what `BoundaryPair.lpReal_gt_of_conj_pair` supplies at the boundary
pair, and this parity is the real half of the count that places the boundary pair at modulus
ranks `k, k+1` in §9 `lem:staircase-boundary-pair`. -/
theorem even_card_of_real_solutions (h : IsLPOrdered γ x) {c R : ℝ} (hc : c < 0)
    (hR : c < lpReal γ x R) (S : Finset ℝ)
    (hS : ∀ t : ℝ, t ∈ S ↔ (lpReal γ x t = c ∧ deriv (lpReal γ x) t ≠ 0 ∧ t < R)) :
    Even S.card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_lobePartner h hc
  -- Read off the partner's three properties from its lobe.
  have key : ∀ t ∈ S, lpReal γ x (σ t) = c ∧ deriv (lpReal γ x) (σ t) ≠ 0 ∧ σ t < R ∧ σ t ≠ t := by
    intro t hts
    obtain ⟨hval, hsimple, hlt⟩ := (hS t).mp hts
    obtain ⟨j, Dt, hcase⟩ := hσ t hval hsimple
    rcases hcase with ⟨he, hs⟩ | ⟨he, hs⟩
    · refine ⟨by rw [hs]; exact Dt.hv₂, by rw [hs]; exact Dt.deriv_ne_zero_right, ?_, ?_⟩
      · rw [hs]; exact (Dt.lt_iff_lt_of_gt h hR).mp (he ▸ hlt)
      · rw [hs, he]; exact Dt.ne.symm
    · refine ⟨by rw [hs]; exact Dt.hv₁, by rw [hs]; exact Dt.deriv_ne_zero_left, ?_, ?_⟩
      · rw [hs]; exact lt_trans Dt.lt (he ▸ hlt)
      · rw [hs, he]; exact Dt.ne
  refine even_card_of_involutive_no_fixed_on S σ (fun t ht => ?_) (fun t ht => ?_)
    (fun t ht => (key t ht).2.2.2)
  · obtain ⟨h1, h2, h3, -⟩ := key t ht
    exact (hS _).mpr ⟨h1, h2, h3⟩
  · -- Involutivity: the partner's lobe shares a crossing with `t`'s, hence is the same lobe.
    obtain ⟨hval, hsimple, -⟩ := (hS t).mp ht
    obtain ⟨h1, h2, -, -⟩ := key t ht
    obtain ⟨j, Dt, hcase⟩ := hσ t hval hsimple
    obtain ⟨j', Ds, hcase'⟩ := hσ (σ t) h1 h2
    have hshare : σ t = Ds.t₁ ∨ σ t = Ds.t₂ := by
      rcases hcase' with ⟨he, -⟩ | ⟨he, -⟩
      exacts [Or.inl he, Or.inr he]
    rcases hcase with ⟨he, hs⟩ | ⟨he, hs⟩
    · obtain ⟨e1, e2⟩ := Dt.eq_of_shared h Ds (Or.inr hs) hshare
      rcases hcase' with ⟨he', hs'⟩ | ⟨he', hs'⟩
      · exfalso
        have hbad : Dt.t₂ = Dt.t₁ := by rw [← hs, he', ← e1]
        exact absurd hbad (ne_of_gt Dt.lt)
      · rw [hs', ← e1, ← he]
    · obtain ⟨e1, e2⟩ := Dt.eq_of_shared h Ds (Or.inl hs) hshare
      rcases hcase' with ⟨he', hs'⟩ | ⟨he', hs'⟩
      · rw [hs', ← e2, ← he]
      · exfalso
        have hbad : Dt.t₁ = Dt.t₂ := by rw [← hs, he', ← e2]
        exact absurd hbad (ne_of_lt Dt.lt)

/-! ### The enclosed count is even -/

/-- **`lem:staircase-boundary-pair`'s rank placement.**  At a negative level, the displayed
solutions of modulus strictly below a radius at which `f` has not yet crossed the level are **even
in number**.  The nonreal ones pair off under conjugation
(`BoundaryPair.FactoredOn.conj_node_mem`); the real ones pair off as the two crossings of a common
lobe (`even_card_of_real_solutions`).  Applied at the boundary pair's own radius — where
`BoundaryPair.lpReal_gt_of_conj_pair` supplies the radius hypothesis — this says the pair occupies
modulus ranks `k, k+1` with `k` even, which is what the paper reads off as "every conjugate pair
occupies ranks `2s+1, 2s+2`".

`hsimple` is the genericity the paper assumes of the level: a real solution of it is simple. -/
theorem _root_.Shields.FactoredOn.even_card_lt_radius (h : IsLPOrdered γ x) {c R R' : ℝ} {k : ℕ}
    {a : ℕ → ℂ} {G : ℂ → ℂ} (hc : c < 0)
    (hfac : FactoredOn (fun z => lpSymbol γ x z - (c : ℂ)) 0 R' k a G)
    (hinj : Function.Injective fun i : Fin k => a i)
    (hRR : R ≤ R') (hRlt : c < lpReal γ x R)
    (hsimple : ∀ i : Fin k, (a i).im = 0 → deriv (lpReal γ x) (a i).re ≠ 0) :
    Even ((Finset.univ.filter fun i : Fin k => ‖a i‖ < R).card) := by
  classical
  set U : Finset (Fin k) := Finset.univ.filter fun i : Fin k => ‖a i‖ < R with hU
  have hmemU : ∀ i : Fin k, i ∈ U ↔ ‖a i‖ < R := by
    intro i; simp [hU]
  -- Conjugation on the index set.
  have hex : ∀ i : Fin k, ∃ j : Fin k, a j = (starRingEnd ℂ) (a i) := by
    intro i
    obtain ⟨j, hj, hja⟩ := hfac.conj_node_mem h.toIsLPData i
    exact ⟨⟨j, hj⟩, hja⟩
  choose σ hσ using hex
  have hσinv : ∀ i : Fin k, σ (σ i) = i := by
    intro i
    refine hinj ?_
    change a (σ (σ i)) = a i
    rw [hσ (σ i), hσ i, Complex.conj_conj]
  -- The nonreal half.
  have hEn : Even ((U.filter fun i : Fin k => (a i).im ≠ 0).card) := by
    refine even_card_of_involutive_no_fixed_on _ σ (fun i hi => ?_) (fun i _ => hσinv i)
      (fun i hi => ?_)
    · simp only [Finset.mem_filter] at hi ⊢
      refine ⟨(hmemU _).mpr ?_, ?_⟩
      · rw [hσ i, RCLike.norm_conj]; exact (hmemU i).mp hi.1
      · rw [hσ i, Complex.conj_im]; exact neg_ne_zero.mpr hi.2
    · simp only [Finset.mem_filter] at hi
      intro hfix
      have heq : a i = (starRingEnd ℂ) (a i) := by rw [← hσ i, hfix]
      exact hi.2 (Complex.conj_eq_iff_im.mp heq.symm)
  -- The real half, transported to a `Finset ℝ` of solution values.
  have hEr : Even ((U.filter fun i : Fin k => ¬ ((a i).im ≠ 0)).card) := by
    set Ur : Finset (Fin k) := U.filter fun i : Fin k => ¬ ((a i).im ≠ 0) with hUr
    have hre : ∀ i ∈ Ur, ((a i).re : ℂ) = a i := by
      intro i hi
      simp only [hUr, Finset.mem_filter, not_not] at hi
      exact Complex.ext rfl (by simp [hi.2])
    have hval : ∀ i ∈ Ur, lpReal γ x (a i).re = c := by
      intro i hi
      have hroot : lpSymbol γ x (a i) = (c : ℂ) := by
        have hz := hfac.eq (a i)
        rw [Finset.prod_eq_zero (Finset.mem_range.mpr i.isLt) (sub_self _), zero_mul] at hz
        exact sub_eq_zero.mp hz
      have := ofReal_lpReal h.toIsLPData (a i).re
      rw [hre i hi, hroot] at this
      exact Complex.ofReal_inj.mp this
    -- The map `i ↦ Re (a i)` is injective on `Ur`, so it transports the cardinality.
    have hinjOn : Set.InjOn (fun i : Fin k => (a i).re) Ur := by
      intro p hp q hq hpq
      refine hinj ?_
      change a (p : ℕ) = a (q : ℕ)
      rw [← hre p hp, ← hre q hq]
      exact congrArg _ hpq
    have hcard : Ur.card = (Ur.image fun i : Fin k => (a i).re).card :=
      (Finset.card_image_of_injOn hinjOn).symm
    rw [hcard]
    refine even_card_of_real_solutions h hc hRlt _ (fun t => ?_)
    constructor
    · intro hts
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hts
      have him : (a i).im = 0 := by
        have := (Finset.mem_filter.mp hi).2
        simpa using this
      refine ⟨hval i hi, hsimple i him, ?_⟩
      have hn : ‖a i‖ < R := (hmemU i).mp (Finset.mem_filter.mp hi).1
      calc (a i).re ≤ |(a i).re| := le_abs_self _
        _ = ‖((a i).re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖a i‖ := by rw [hre i hi]
        _ < R := hn
    · rintro ⟨hsol, hsimp, hlt⟩
      -- A real solution below the radius lies in the disk, hence is one of the nodes.
      obtain ⟨j, hj⟩ := exists_gap_of_neg_level h hc hsol
      have hpos : 0 < t := lt_trans (h.pos j) hj.1
      have hnorm : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      have hball : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) R' := by
        simp only [Metric.mem_closedBall, Complex.dist_eq, sub_zero, hnorm]
        linarith
      obtain ⟨i, hik, hia⟩ := (hfac.eq_zero_iff hball).mp (by
        show lpSymbol γ x (t : ℂ) - (c : ℂ) = 0
        rw [← ofReal_lpReal h.toIsLPData t, hsol, sub_self])
      have hai : a (⟨i, hik⟩ : Fin k) = (t : ℂ) := hia
      refine Finset.mem_image.mpr ⟨(⟨i, hik⟩ : Fin k), ?_, by rw [hai]; rfl⟩
      simp only [hUr, Finset.mem_filter, not_not]
      refine ⟨(hmemU (⟨i, hik⟩ : Fin k)).mpr ?_, ?_⟩
      · rw [hai, hnorm]; exact hlt
      · rw [hai]; simp
  have := Finset.card_filter_add_card_filter_not (s := U) (p := fun i : Fin k => (a i).im ≠ 0)
  obtain ⟨m, hm⟩ := hEn
  obtain ⟨n, hn⟩ := hEr
  exact ⟨m + n, by omega⟩

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.lpReal_pos_of_lt_head' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lpReal_pos_of_lt_head

/--
info: 'ExtSinc.exists_gap_of_neg_level' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_gap_of_neg_level

/--
info: 'ExtSinc.LobeData.lt_iff_lt_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LobeData.lt_iff_lt_of_gt

/--
info: 'ExtSinc.exists_lobeData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_lobeData

/--
info: 'ExtSinc.even_card_of_real_solutions' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms even_card_of_real_solutions

/--
info: 'Shields.FactoredOn.even_card_lt_radius' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.FactoredOn.even_card_lt_radius

/--
info: 'ExtSinc.even_card_of_involutive_no_fixed_on' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms even_card_of_involutive_no_fixed_on

end ExtSinc
