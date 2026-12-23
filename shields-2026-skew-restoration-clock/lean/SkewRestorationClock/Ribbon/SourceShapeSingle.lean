/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Ribbon.TotalDrop

/-!
# The source shape when the owner has a single initial start

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "If the whole neutral list has `m + 1` copies, the initial lists have
starts `x_1 < ⋯ < x_{m+1} = c`, `c - x_m, …, c - x_1`."

The case `m = 0` (`m₀ = 0` in the shape of `hsrcShape`): the plus reading of the source has `c` as its
only start of the color in the window `[0, w]` and the minus reading has none (`SingleInitial`).
`srcShape_of_single` is then the conclusion of `hsrcShape` with `m₀ = 0`, with no input about the
terminal head.  The general `m₀ ≥ 1` stays an input of `mate_total_drop`; a census of two-slot
sources (`p ≤ 6`, `M ≤ 3`, `N ≤ 24`) finds only `m₀ = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- **`m₀ = 0`.**  The owning reading has the single start `c` of the color in `[0, w]`, the other
reading none. -/
def SingleInitial (e : C ≃ I) (s : Lambda) (w c : ℕ) : Prop :=
  (∀ y, y < w + 1 → (y ∈ startsColor e s ↔ y = c)) ∧
  (∀ y, y < w + 1 → y ∉ startsColor (turnPair e) s)

/-- **The shape `hsrcShape` for `m₀ = 0`.** -/
theorem srcShape_of_single {e : C ≃ I} {s : Lambda} {w c : ℕ} (hcw : c < w + 1)
    (h : SingleInitial e s w c) :
    ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor e s) qf x →
      Enum (startsColor (turnPair e) s) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = c ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = c) ∧
        (∀ j, m₀ < j → j ≤ qf' → c < x' j) ∧
        ((startsColor e s).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair e) s).filter fun t => t < w + 1).card = m₀ := by
  intro qf qf' x x' hx hx' _ _
  have hc : c ∈ startsColor e s := (h.1 c hcw).mpr rfl
  obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp (hx.2 ▸ hc)
  rw [Finset.mem_Icc] at hi
  have h1 : x 1 ∈ startsColor e s := hx.mem le_rfl (by omega)
  have h1le : x 1 ≤ c := by
    rcases Nat.eq_or_lt_of_le hi.1 with h' | h'
    · subst h'; omega
    · have := hx.1 1 i le_rfl h' hi.2; omega
  have h1c : x 1 = c := (h.1 _ (by omega)).mp h1
  refine ⟨0, by omega, h1c, fun j hj hj0 => by omega, fun j hj hjq => ?_, ?_, ?_⟩
  · by_contra hnot
    have hmem : x' j ∈ startsColor (turnPair e) s := hx'.mem (by omega) hjq
    exact h.2 _ (by omega) hmem
  · have : (startsColor e s).filter (fun t => t < w + 1) = {c} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hyw⟩; exact (h.1 y hyw).mp hy
      · rintro rfl; exact ⟨hc, hcw⟩
    rw [this]; rfl
  · have : (startsColor (turnPair e) s).filter (fun t => t < w + 1) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hy hyw
      exact h.2 y hyw hy
    rw [this]; rfl

end SkewRestorationClock.Ribbon
