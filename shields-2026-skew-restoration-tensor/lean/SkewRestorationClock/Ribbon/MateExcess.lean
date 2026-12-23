/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/MateExcess.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.SourceEstimate
import SkewRestorationClock.Ribbon.BoardThreshold
import SkewRestorationClock.Ribbon.FirstDegreeMate

/-!
# An excess on a private square of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): "An excess on one private square of the mate
gives order `r + m + 1` in `G` by degree at most `p - 1 - b + max(0, w - b) < C_* = p + w - b`: use
both entire initial heads and the first `m + 1` private occurrences on that side".

* `mate_excess_split`: if the mate's reading `+` has at least `n + 1` starts of the color of span `σ` in
  the first private window `[w + 1, p)` and the numbers of starts in the two initial heads add to
  `rp + rn` (common to source and mate), there is a split `i + j = rp + rn + n + 1` of the mate lists
  with `xH_i + xH'_j ≤ (p - 1 - σ) + (w - σ)`.
* `private_count_no_excess`: with the source bound (`source_split_bound`) and the agreement of the
  first degrees of source and mate (`first_degree_enum_mate`), no such excess exists.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

/-- **The mate split of an excess.** -/
theorem mate_excess_split {S S' : Finset ℕ} {q q' : ℕ} {x x' : ℕ → ℕ} (h : Enum S q x)
    (h' : Enum S' q' x') (hx0' : x' 0 = 0) {w p σ rp rn n : ℕ} (hwp : w + 1 ≤ p)
    (hS : ∀ u ∈ S, u < p → u + σ < p) (hS' : ∀ u ∈ S', u < w + 1 → u + σ < w + 1)
    (hr : (S.filter fun t => t < w + 1).card + (S'.filter fun t => t < w + 1).card = rp + rn)
    (hex : n + 1 ≤ (S.filter fun t => w + 1 ≤ t ∧ t < p).card) :
    ∃ i j, i + j = rp + rn + n + 1 ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ (p - 1 - σ) + (w - σ) := by
  classical
  set a := (S.filter fun t => t < w + 1).card with ha
  set b := (S'.filter fun t => t < w + 1).card with hb
  have hcp := card_below_add S hwp
  obtain ⟨Np, hNpq, hNp, hip⟩ := h.below p
  have hi1 : a + n + 1 ≤ Np := by rw [hNp, hcp]; omega
  have hiq : a + n + 1 ≤ q := by omega
  have hxi : x (a + n + 1) ≤ p - 1 - σ := by
    have h1 := (hip (a + n + 1) (by omega) hiq).mpr hi1
    have := hS _ (h.mem (by omega) hiq) h1
    omega
  obtain ⟨Nw, hNwq, hNw, hiw⟩ := h'.below (w + 1)
  have hbq : b ≤ q' := by omega
  refine ⟨a + n + 1, b, by omega, hiq, hbq, ?_⟩
  rcases Nat.eq_zero_or_pos b with hb0 | hb0
  · rw [hb0, hx0']; omega
  · have h1 := (hiw b hb0 hbq).mpr (by omega)
    have := hS' _ (h'.mem hb0 hbq) h1
    omega

/-- **`lem:private-count`: no excess on a private square of the mate.**  The first degrees of `G` of
source and mate agree whenever the mate's is at most `m` (`hfd`, the conclusion of
`first_degree_enum_mate`), every split of the source of order `rp + rn + n + 1` has degree `≥ C_*`
(`hsrc`, `source_split_bound`); then the mate cannot have `n + 1` starts in its first private
window. -/
theorem private_count_no_excess {q q' q₃ q₄ m w p σ rp rn n : ℕ} {x x' x₃ x₄ : ℕ → ℕ}
    {S₃ S₄ : Finset ℕ}
    (hfd : ∀ k, k ≤ q₃ + q₄ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x₃ i₁ + x₄ j₁ ≤ m → k ≤ q + q' ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
          x i₀ + x' j₀ = x₃ i₁ + x₄ j₁ ∧
          ∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j))
    (hsrc : ∀ i j, i + j = rp + rn + n + 1 → i ≤ q → j ≤ q' → p + w - σ ≤ x i + x' j)
    (hpm : p + w ≤ m) (hwp : w + 1 ≤ p)
    (h₃ : Enum S₃ q₃ x₃) (h₄ : Enum S₄ q₄ x₄) (hx0₄ : x₄ 0 = 0)
    (hS : ∀ u ∈ S₃, u < p → u + σ < p) (hS' : ∀ u ∈ S₄, u < w + 1 → u + σ < w + 1)
    (hr : (S₃.filter fun t => t < w + 1).card + (S₄.filter fun t => t < w + 1).card = rp + rn)
    (hex : n + 1 ≤ (S₃.filter fun t => w + 1 ≤ t ∧ t < p).card) : False := by
  obtain ⟨i, j, hij, hi, hj, hle⟩ := mate_excess_split h₃ h₄ hx0₄ hwp hS hS' hr hex
  obtain ⟨i₁, j₁, g1, g2, g3, hmin, himp⟩ := hfd (rp + rn + n + 1) (by omega)
  have hD := hmin i j hij hi hj
  obtain ⟨-, i₀, j₀, h1, h2, h3, heq, -⟩ := himp (by omega)
  have := hsrc i₀ j₀ h1 h2 h3
  obtain ⟨u, hu⟩ : (S₃.filter fun t => w + 1 ≤ t ∧ t < p).Nonempty :=
    Finset.card_pos.mp (by omega)
  rw [Finset.mem_filter] at hu
  have hup := hS u hu.1 hu.2.2
  omega

/-- The first-degree statement is symmetric in the two readings. -/
theorem hfd_swap {q q' q₃ q₄ m : ℕ} {x x' x₃ x₄ : ℕ → ℕ}
    (hfd : ∀ k, k ≤ q₃ + q₄ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x₃ i₁ + x₄ j₁ ≤ m → k ≤ q + q' ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
          x i₀ + x' j₀ = x₃ i₁ + x₄ j₁ ∧
          ∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j)) :
    ∀ k, k ≤ q₄ + q₃ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₄ ∧ j₁ ≤ q₃ ∧
        (∀ i j, i + j = k → i ≤ q₄ → j ≤ q₃ → x₄ i₁ + x₃ j₁ ≤ x₄ i + x₃ j) ∧
        (x₄ i₁ + x₃ j₁ ≤ m → k ≤ q' + q ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q' ∧ j₀ ≤ q ∧
          x' i₀ + x j₀ = x₄ i₁ + x₃ j₁ ∧
          ∀ i j, i + j = k → i ≤ q' → j ≤ q → x' i₀ + x j₀ ≤ x' i + x j) := by
  intro k hk
  obtain ⟨i₁, j₁, h1, h2, h3, hmin, himp⟩ := hfd k (by omega)
  refine ⟨j₁, i₁, by omega, h3, h2, fun i j hij hi hj => ?_, fun hle => ?_⟩
  · have := hmin j i (by omega) hj hi; omega
  · obtain ⟨hkq, i₀, j₀, g1, g2, g3, heq, hmin'⟩ := himp (by omega)
    refine ⟨by omega, j₀, i₀, by omega, g3, g2, by omega, fun i j hij hi hj => ?_⟩
    have := hmin' j i (by omega) hj hi; omega

end SkewRestorationClock.Ribbon
