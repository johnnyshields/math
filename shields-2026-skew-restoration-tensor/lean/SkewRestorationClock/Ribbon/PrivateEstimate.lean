/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateEstimate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.Threshold

/-!
# The case analysis of `lem:private-count`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`, `eq:suffix`, `eq:first-order`).

Let `x`, `x'` be the increasing start lists of one color of span `b` in the two source readings,
`rp`, `rn` the numbers of starts in the two initial heads, `m` the number of starts in one private
interval and `C_* = p + w - b`.  Every split `i + j = rp + rn + m + 1` has `x_i + x'_j ≥ C_*`
(`private_count_estimate`), so by `lem_threshold` the order `r + m + 1` of `G` is first reached at a
degree `≥ C_*`.

The hypotheses are the list shapes: the private starts `v_1 < … < v_m` of the reading `+` and the
reflected starts `C_* - v_{m+1-β}` of the reading `-` (`startsColor_turn_iff`, `private_reflect`);
and, for an input beyond the private interval, the starts `x_{r + m + j} = C_* - z_{q+1-j}` of the
reflected neutral head with the increasing start list `z_1 ≤ … ≤ z_q`, against the suffix
`x'_l = z_{q - r₀ + l}` of the opposite initial head (`eq:suffix`, `suffix_lists`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

section Estimate

/-- **An input beyond the private interval.**  If `u` takes `jj ≥ 1` reflected neutral starts and
the other reading `u'` takes `l` of its `r₂` initial starts, `jj + l = r₂ + 1`, the degree is at
least `C_*`. -/
theorem beyond_estimate {u u' z : ℕ → ℕ} {r₁ r₂ m q Cs Lu : ℕ}
    (hz : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → z i ≤ z j)
    (hu : ∀ jj, 1 ≤ jj → jj ≤ q → u (r₁ + m + jj) + z (q + 1 - jj) = Cs)
    (hbig : ∀ i, r₁ + m + q < i → i ≤ Lu → Cs ≤ u i)
    (hu' : ∀ l, 1 ≤ l → l ≤ r₂ → r₂ < q + l → u' l = z (q + l - r₂)) (hu'0 : u' 0 = 0)
    (h0 : r₂ + 1 ≤ q → r₂ + 1 = q ∧ z 1 = 0)
    (i j : ℕ) (hij : i + j = r₁ + r₂ + m + 1) (hi : r₁ + m < i) (hiL : i ≤ Lu) :
    Cs ≤ u i + u' j := by
  by_cases hq : r₁ + m + q < i
  · have := hbig i hq hiL
    omega
  · push Not at hq
    obtain ⟨jj, rfl⟩ : ∃ jj, i = r₁ + m + jj := ⟨i - (r₁ + m), by omega⟩
    have hjj1 : 1 ≤ jj := by omega
    have hjjq : jj ≤ q := by omega
    have h1 := hu jj hjj1 hjjq
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- the opposite cap supplies nothing
      have hjj : jj = r₂ + 1 := by omega
      obtain ⟨hq', hz1⟩ := h0 (by omega)
      have : q + 1 - jj = 1 := by omega
      rw [this, hz1] at h1
      rw [hu'0]
      omega
    · have hjr : j ≤ r₂ := by omega
      have h2 := private_count_degree (z := z) (q := q) hz (r0 := r₂) (j := jj) (l := j) hjjq hjr
        (by omega) Cs
      rw [hu' j hj hjr (by omega)]
      have h3 : (u (r₁ + m + jj) : ℤ) + z (q + 1 - jj) = Cs := by exact_mod_cast h1
      have h4 : (q + j - r₂ : ℕ) = q + j - r₂ := rfl
      have : (z (q + j - r₂) : ℤ) = z (q + j - r₂) := rfl
      have h5 : (z (q + j - r₂) : ℤ) ≥ z (q + 1 - jj) := by
        have := hz (q + 1 - jj) (q + j - r₂) (by omega) (by omega) (by omega)
        exact_mod_cast this
      have h6 : (Cs : ℤ) ≤ u (r₁ + m + jj) + z (q + j - r₂) := by linarith
      exact_mod_cast h6

/-- **`lem:private-count`, the list estimate.**  Every split of the order `rp + rn + m + 1` between
the two source readings has degree at least `C_*`. -/
theorem private_count_estimate {x x' z z' v : ℕ → ℕ} {rp rn m q q' Cs Lx Lx' : ℕ}
    (hv : ∀ α, 1 ≤ α → α ≤ m → x (rp + α) = v α)
    (hv' : ∀ β, 1 ≤ β → β ≤ m → x' (rn + β) + v (m + 1 - β) = Cs)
    -- beyond the private interval, reading `+`
    (hz : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q → z i ≤ z j)
    (hx : ∀ jj, 1 ≤ jj → jj ≤ q → x (rp + m + jj) + z (q + 1 - jj) = Cs)
    (hxbig : ∀ i, rp + m + q < i → i ≤ Lx → Cs ≤ x i)
    (hx' : ∀ l, 1 ≤ l → l ≤ rn → rn < q + l → x' l = z (q + l - rn)) (hx'0 : x' 0 = 0)
    (h0 : rn + 1 ≤ q → rn + 1 = q ∧ z 1 = 0)
    -- beyond the private interval, reading `-`
    (hz' : ∀ i j, 1 ≤ i → i ≤ j → j ≤ q' → z' i ≤ z' j)
    (hy : ∀ jj, 1 ≤ jj → jj ≤ q' → x' (rn + m + jj) + z' (q' + 1 - jj) = Cs)
    (hybig : ∀ i, rn + m + q' < i → i ≤ Lx' → Cs ≤ x' i)
    (hy' : ∀ l, 1 ≤ l → l ≤ rp → rp < q' + l → x l = z' (q' + l - rp)) (hy'0 : x 0 = 0)
    (h0' : rp + 1 ≤ q' → rp + 1 = q' ∧ z' 1 = 0)
    (i j : ℕ) (hij : i + j = rp + rn + m + 1) (hiL : i ≤ Lx) (hjL : j ≤ Lx') :
    Cs ≤ x i + x' j := by
  by_cases h1 : rp + m < i
  · exact beyond_estimate hz hx hxbig hx' hx'0 h0 i j hij h1 hiL
  by_cases h2 : rn + m < j
  · have := beyond_estimate (u := x') (u' := x) hz' hy hybig hy' hy'0 h0' j i (by omega) h2 hjL
    omega
  · push Not at h1 h2
    have hα : 1 ≤ i - rp := by omega
    have hβ : 1 ≤ j - rn := by omega
    have e1 := hv (i - rp) hα (by omega)
    have e2 := hv' (j - rn) hβ (by omega)
    rw [show rp + (i - rp) = i by omega] at e1
    rw [show rn + (j - rn) = j by omega, show m + 1 - (j - rn) = i - rp by omega] at e2
    omega

end Estimate

end SkewRestorationClock.Ribbon
