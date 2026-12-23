/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers.Ideal

/-!
# The ideal of a displacement function

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), `prop:rank-cut`: the shortened state has displacements `e_i = (d_i - k)_+` on the
frame `[0, N - k]`, so its ideal is the set of intervals `[i, i + j - 1]` with `1 ≤ j ≤ e_i`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The ideal with displacement function `e` on the frame `[0, N]`. -/
def idealOfDisp (N : ℕ) (e : ℕ → ℕ) : Finset Ivl :=
  (range (N + 1)).biUnion fun i ↦ (Icc 1 (e i)).image fun j ↦ (i, j)

theorem mem_idealOfDisp {N : ℕ} {e : ℕ → ℕ} {a : Ivl} :
    a ∈ idealOfDisp N e ↔ a.1 ≤ N ∧ 1 ≤ a.2 ∧ a.2 ≤ e a.1 := by
  unfold idealOfDisp
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, j, ⟨h1, h2⟩, rfl⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a.1, by omega, a.2, ⟨h2, h3⟩, rfl⟩

/-- The number of intervals of `idealOfDisp N e` starting at `i ≤ N` is `e i`. -/
theorem card_filter_start_idealOfDisp {N : ℕ} (e : ℕ → ℕ) {i : ℕ} (hi : i ≤ N) :
    ((idealOfDisp N e).filter fun a ↦ a.1 = i).card = e i := by
  have : (idealOfDisp N e).filter (fun a ↦ a.1 = i) = (Icc 1 (e i)).image fun j ↦ (i, j) := by
    ext a
    simp only [Finset.mem_filter, mem_idealOfDisp, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, rfl⟩
      exact ⟨a.2, ⟨h2, h3⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨hi, h1, h2⟩, rfl⟩
  rw [this, Finset.card_image_of_injective _ (fun x y h ↦ by simpa using h)]
  simp

end SkewParityWord
