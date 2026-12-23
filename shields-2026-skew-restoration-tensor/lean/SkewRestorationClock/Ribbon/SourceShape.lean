/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/SourceShape.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Ribbon.TotalDrop
import SkewRestorationClock.Ribbon.NeutralBeyond

/-!
# The initial lists of the source for the unique-end color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If the whole neutral list has `m + 1` copies, the initial lists
have starts `x_1 < ⋯ < x_{m+1} = c`, `c - x_m, …, c - x_1`."

For a board `e` with `m = M p + w`, a color of span `σ`, `c = w - σ`, cuts at `w + 1` and `M p`,
a start at `c` in the initial head, and the terminal head equal to the initial head without the
copy at `c` (`hterm`), the increasing lists of the starts of `e` and of the turned board have the
shape `hsrcShape` of `mate_total_drop` (`srcShape_of_terminal`): the initial plus list is
`x_1 < ⋯ < x_{m₀+1} = c`, the initial minus list is `c - x_{m₀}, …, c - x_1`, and no minus start
before `c` lies beyond the head.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

open Classical in
/-- **The source shape from the terminal head.** -/
theorem srcShape_of_terminal {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) {w c M p : ℕ} (hσ : σ + c = w) (hmM : m = M * p + w)
    (hcut1 : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < w + 1 → ((e c' : Fin (m + 1)) : ℕ) < w + 1)
    (hcutM : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < M * p → ((e c' : Fin (m + 1)) : ℕ) < M * p)
    (hown : c ∈ startsColor e s)
    (hterm : ∀ y, y ≤ w → (M * p + y ∈ startsColor e s ↔ (y ∈ startsColor e s ∧ y ≠ c))) :
    ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor e s) qf x →
      Enum (startsColor (turnPair e) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor e s).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair e) s).filter fun t => t < w + 1).card = m₀ := by
  intro qf qf' x x' hx hx' hx0 hx0'
  have hbd : ∀ u ∈ startsColor e s, u < w + 1 → u ≤ c := fun u hu hlt => by
    have := start_add_lt_of_cut he hweak hs hCS hu hcut1 hlt
    omega
  have hrefl : ∀ l, l ≤ w → (l ∈ startsColor (turnPair e) s ↔
      (l ≤ c ∧ M * p + (c - l) ∈ startsColor e s)) := fun l hl => by
    have := turn_indicator he hweak hs hCS (i := 0) (j := M) (p := p) (w := w) (l := l)
      (by omega) (by omega) hcutM hl
    simp only [zero_mul, zero_add] at this
    rw [this, show w - σ = c by omega]
  have hf : ∀ u ∈ startsColor e s, 0 ≤ u → u < c →
      ∃ t ∈ startsColor (turnPair e) s, 0 ≤ t ∧ t < w + 1 ∧ t + u = c := by
    intro u hu _ huc
    refine ⟨c - u, (hrefl (c - u) (by omega)).mpr ⟨by omega, ?_⟩, by omega, by omega, by omega⟩
    rw [show c - (c - u) = u by omega]
    exact (hterm u (by omega)).mpr ⟨hu, by omega⟩
  have hb : ∀ t ∈ startsColor (turnPair e) s, 0 ≤ t → t < w + 1 →
      ∃ u ∈ startsColor e s, 0 ≤ u ∧ u < c ∧ t + u = c := by
    intro t ht _ htw
    obtain ⟨htc, hM⟩ := (hrefl t (by omega)).mp ht
    obtain ⟨hu, hne⟩ := (hterm (c - t) (by omega)).mp hM
    refine ⟨c - t, hu, by omega, by omega, by omega⟩
  obtain ⟨N₁, N₂, n, hN₁, hN₂, hn, hn', hxx⟩ := enum_reflect hx' hx (a₁ := 0) (b₁ := w + 1)
    (a₂ := 0) (b₂ := c) (Cs := c) (by omega) (by omega) hf hb
  have hN1 : N₁ = 0 := by rw [hN₁]; simp
  have hN2 : N₂ = 0 := by rw [hN₂]; simp
  have hnc : n = ((startsColor e s).filter fun t => t < c).card := by
    rw [hn]; congr 1; ext t; simp
  have hnw : n = ((startsColor (turnPair e) s).filter fun t => t < w + 1).card := by
    rw [hn']; congr 1; ext t; simp
  have hplus := card_filter_le_c hbd (show c < w + 1 by omega)
  rw [if_pos hown, ← hnc] at hplus
  have hqf : n + 1 ≤ qf := by
    have h1 := Finset.card_filter_le (startsColor e s) (fun t => t < w + 1)
    have h2 := hx.card
    omega
  refine ⟨n, hqf, hx.eq_of_rank hown (by omega) hqf (by rw [← hnc]; omega), fun j hj1 hj2 => ?_,
    fun j hj hjq => ?_, hplus, hnw.symm⟩
  · have := hxx j hj1 hj2
    rw [hN1, hN2, zero_add] at this
    simpa [add_assoc] using this
  · obtain ⟨N, -, hN, hNi⟩ := hx'.below (w + 1)
    have hNn : N = n := by rw [hN, hnw]
    have := (hNi j (by omega) hjq).not.mpr (by omega)
    omega

end SkewRestorationClock.Ribbon
