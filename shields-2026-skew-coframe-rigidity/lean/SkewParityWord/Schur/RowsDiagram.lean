/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Schur/RowsDiagram.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import Mathlib

/-!
# Young diagrams from a list of row lengths

Supports `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), the paragraph that
reads a flag pair as a pair of partitions: `rowsDiagram p` is the Young diagram whose row `u` has
length `p u` for an antitone `p : Fin r → ℕ`, with all later rows empty, and `strictMono_add_le_fin`
is the gap estimate `f i + (j - i) ≤ f j` for a strictly increasing `f` that makes
`u ↦ x_{r-1-u} + u` antitone.

Sorry-free.
-/

namespace SkewParityWord

variable {r : ℕ}

/-- For a strictly increasing `f : Fin r → ℕ`, `f i + (j - i) ≤ f j` for `i ≤ j`. -/
theorem strictMono_add_le_fin {f : Fin r → ℕ} (hf : StrictMono f) {i j : Fin r} (h : i ≤ j) :
    f i + (j - i : ℕ) ≤ f j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have h' : i ≤ j := h
  simp only
  induction j, h' using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega) (Fin.mk_le_mk.mpr hij)
    have h2 : f ⟨j, by omega⟩ < f ⟨j + 1, hj⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
    omega

/-- The Young diagram with row lengths `p 0 ≥ p 1 ≥ ⋯ ≥ p (r-1)`. -/
def rowsDiagram (p : Fin r → ℕ) (hp : Antitone p) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn p) (List.sortedGE_ofFn_iff.mpr hp)

/-- The cells of `rowsDiagram p`. -/
theorem mem_rowsDiagram {p : Fin r → ℕ} {hp : Antitone p} {u c : ℕ} :
    (u, c) ∈ rowsDiagram p hp ↔ ∃ h : u < r, c < p ⟨u, h⟩ := by
  simp [rowsDiagram, YoungDiagram.mem_ofRowLens]

/-- Row `u` of `rowsDiagram p` has length `p u`. -/
theorem rowLen_rowsDiagram {p : Fin r → ℕ} {hp : Antitone p} (u : Fin r) :
    (rowsDiagram p hp).rowLen u = p u := by
  have h := YoungDiagram.rowLen_ofRowLens (w := List.ofFn p)
    (hw := List.sortedGE_ofFn_iff.mpr hp) (Fin.cast (List.length_ofFn).symm u)
  simpa [rowsDiagram] using h

/-- Rows from `r` on are empty. -/
theorem rowLen_rowsDiagram_of_le {p : Fin r → ℕ} {hp : Antitone p} {u : ℕ} (hu : r ≤ u) :
    (rowsDiagram p hp).rowLen u = 0 := by
  by_contra h
  have hmem : (u, 0) ∈ rowsDiagram p hp := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  obtain ⟨h1, _⟩ := mem_rowsDiagram.mp hmem
  omega

/-- Containment of `rowsDiagram`s is containment of row lengths. -/
theorem rowsDiagram_le {p q : Fin r → ℕ} {hp : Antitone p} {hq : Antitone q}
    (h : ∀ u, p u ≤ q u) : rowsDiagram p hp ≤ rowsDiagram q hq := by
  intro c hc
  obtain ⟨u, c⟩ := c
  obtain ⟨h1, h2⟩ := mem_rowsDiagram.mp hc
  exact mem_rowsDiagram.mpr ⟨h1, lt_of_lt_of_le h2 (h _)⟩



end SkewParityWord
