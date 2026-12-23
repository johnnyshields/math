/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PrivateAssembly.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PrivateEstimate
import SkewRestorationClock.Ribbon.RankLists
import SkewRestorationClock.Ribbon.BoardThreshold

/-!
# Assembling `lem:private-count`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`).

* `reflect_shape`: the reflected-list hypothesis `hv'` of `private_count_estimate` from the set
  statement "the starts of the reading `-` in the first private window are `C_*` minus the starts of
  the reading `+` there" (`enum_reflect`, with `v_α := x_{rp + α}`).
* `private_count_contradiction`: the first degrees of `G` agree for source and mate
  (`first_degree_common`); if every split of the order `k` of the source has degree at least `C_*` and
  the mate has a split of order `k` of degree at most `D < C_*` (an excess on one private square), and
  the source has a split of degree at most `m`, there is a contradiction.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

/-- **The reflected private list.**  Let `x`, `x'` enumerate the starts `S`, `S'` of the two source
readings, `rp`, `rn` the numbers of starts below the first private window `[a, b)`, and `T' = C_* - T`
for the starts `T`, `T'` of the two readings in that window.  Then with `v_α = x_{rp + α}`,
`x'_{rn + β} + v_{n + 1 - β} = C_*` for `1 ≤ β ≤ n`, `n` the number of starts of the window. -/
theorem reflect_shape {S S' : Finset ℕ} {q q' : ℕ} {x x' : ℕ → ℕ} (h : Enum S q x)
    (h' : Enum S' q' x') {a b Cs : ℕ} (hab : a ≤ b)
    (hf : ∀ u ∈ S, a ≤ u → u < b → ∃ t ∈ S', a ≤ t ∧ t < b ∧ t + u = Cs)
    (hb : ∀ t ∈ S', a ≤ t → t < b → ∃ u ∈ S, a ≤ u ∧ u < b ∧ t + u = Cs) :
    ∃ rp rn n, rp = (S.filter fun t => t < a).card ∧ rn = (S'.filter fun t => t < a).card ∧
      n = (S.filter fun t => a ≤ t ∧ t < b).card ∧
      n = (S'.filter fun t => a ≤ t ∧ t < b).card ∧
      ∀ β, 1 ≤ β → β ≤ n → x' (rn + β) + x (rp + (n + 1 - β)) = Cs := by
  obtain ⟨N₁, N₂, n, h1, h2, h3, h4, H⟩ := enum_reflect h' h hab hab hf hb
  refine ⟨N₂, N₁, n, h2, h1, h3, h4, fun β hβ1 hβn => ?_⟩
  have := H β hβ1 hβn
  rwa [show N₂ + n + 1 - β = N₂ + (n + 1 - β) by omega] at this

/-- **`lem:private-count`: the contradiction.** -/
theorem private_count_contradiction {q q' q₃ q₄ k m Cs D : ℕ} {x x' x₃ x₄ : ℕ → ℕ}
    (hfd : ∀ k, k ≤ q + q' → k ≤ q₃ + q₄ → ∃ i₀ j₀ i₁ j₁, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x i₀ + x' j₀ ≤ m → x₃ i₁ + x₄ j₁ ≤ m → x i₀ + x' j₀ = x₃ i₁ + x₄ j₁))
    (hk : k ≤ q + q') (hk₃ : k ≤ q₃ + q₄)
    (hsrc : ∀ i j, i + j = k → i ≤ q → j ≤ q' → Cs ≤ x i + x' j)
    (hsrc_le : ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ m)
    (hmate : ∃ i j, i + j = k ∧ i ≤ q₃ ∧ j ≤ q₄ ∧ x₃ i + x₄ j ≤ D) (hD : D < Cs) (hDm : D ≤ m) :
    False := by
  obtain ⟨i₀, j₀, i₁, j₁, h0, h0q, h0q', h1, h1q, h1q', hmin, hmin₃, heq⟩ := hfd k hk hk₃
  obtain ⟨i, j, hij, hiq, hjq, hle⟩ := hsrc_le
  obtain ⟨i', j', hij', hiq', hjq', hle'⟩ := hmate
  have h2 := hmin i j hij hiq hjq
  have h3 := hmin₃ i' j' hij' hiq' hjq'
  have h4 := heq (by omega) (by omega)
  have h5 := hsrc i₀ j₀ h0 h0q h0q'
  omega

end SkewRestorationClock.Ribbon
