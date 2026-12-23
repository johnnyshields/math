/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ChartLayout

/-!
# Source and mate layouts: the reflection and the transfer of free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads on a grid» (`lem:cell-blocks`, tex
l. 615): "Free heads have their two actual cuts.  The number of starts at a given position in the
two reads together is common to both boards."

`largeComp_reflect`: a large positive component `(a, l)` of a profile `P` with `span P = M p + w`
is, in the turned read (`P.rotate`), the component `(M - a - l, l)`.  `StartCount` is the number of
starts at a position in the two reads together (the count of the paper).  The count does not
determine the intervals covering a head, because it does not carry the lengths.  `ReflLayout P₁ P₂`
says that the large components of the source are the reflections of those of the mate; under it a
head that is free in both reads of the mate is free in both reads of the source
(`free_transfer_of_refl`), which is the comparison `hQ_of_free` needs.  At the four held charts
the large components of the source are the reflections of those of the mate
(`census/census_cover.py`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

variable {n₁ n₂ : ℕ}

/-- **A large positive component reflects in the turned read.** -/
theorem largeComp_reflect {P : Profile n₁} {p w M a l : ℕ} (hsp : Prof.span P = M * p + w)
    (h : LargeComp P p w a l) (hal : a + l ≤ M) : LargeComp P.rotate p w (M - a - l) l := by
  obtain ⟨A, B, hc, hp, hA, hB⟩ := h
  refine ⟨Prof.span P - B, Prof.span P - A, isPosComp_reflect P hc, ?_, ?_, ?_⟩
  · have hBs : B ≤ Prof.span P := (rows_lt_span P (posComp_b hc).1).le
    have : A < B := hc.1
    omega
  · subst hA hB
    have e1 : (a + l) * p ≤ M * p := Nat.mul_le_mul_right p hal
    have e2 : (M - a - l) * p = M * p - (a + l) * p := by
      rw [show M - a - l = M - (a + l) by omega, Nat.sub_mul]
    rw [hsp, e2]; omega
  · subst hA hB
    have e1 : a * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    have e3 : (M - a - l + l) * p = M * p - a * p := by
      rw [show M - a - l + l = M - a by omega, Nat.sub_mul]
    rw [hsp, e3]; omega

/-- The number of starts at the position `i` in the two reads together. -/
noncomputable def StartCount (P : Profile n₁) (p w i : ℕ) : ℕ := by
  classical
  exact (if ∃ l, LargeComp P p w i l then 1 else 0) +
    (if ∃ l, LargeComp P.rotate p w i l then 1 else 0)

/-- **The count statement of `lem:cell-blocks`**: the numbers of starts at each position in the two
reads together agree on the source and the mate. -/
def CellBlocksCount (P₁ : Profile n₁) (P₂ : Profile n₂) (p w : ℕ) : Prop :=
  ∀ i, StartCount P₁ p w i = StartCount P₂ p w i

/-- A head is covered in a read by a large interval. -/
def Covered (P : Profile n₁) (p w i : ℕ) : Prop :=
  ∃ a l, LargeComp P p w a l ∧ a ≤ i ∧ i ≤ a + l

/-- **The source layout is the reflection of the mate layout** (the form of the comparison that
`hQ_of_free` needs; it is not a consequence of the count statement). -/
def ReflLayout (P₁ : Profile n₁) (P₂ : Profile n₂) (p w M : ℕ) : Prop :=
  ∀ a l, LargeComp P₁ p w a l → a + l ≤ M ∧ LargeComp P₂ p w (M - a - l) l

/-- **A head free in both reads of the mate is free in both reads of the source.** -/
theorem free_transfer_of_refl {P₁ : Profile n₁} {P₂ : Profile n₂} {p w M : ℕ}
    (h : ReflLayout P₁ P₂ p w M) {i : ℕ} (hi : i ≤ M) (h1 : ¬ Covered P₂ p w i)
    (h2 : ¬ Covered P₂ p w (M - i)) : ¬ Covered P₁ p w i ∧ ¬ Covered P₁ p w (M - i) := by
  constructor
  · rintro ⟨a, l, hl, ha, hb⟩
    obtain ⟨hal, hl2⟩ := h a l hl
    exact h2 ⟨M - a - l, l, hl2, by omega, by omega⟩
  · rintro ⟨a, l, hl, ha, hb⟩
    obtain ⟨hal, hl2⟩ := h a l hl
    exact h1 ⟨M - a - l, l, hl2, by omega, by omega⟩

end SkewRestorationClock.Grid
