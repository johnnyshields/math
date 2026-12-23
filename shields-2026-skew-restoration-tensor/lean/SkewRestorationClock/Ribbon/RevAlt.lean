/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/RevAlt.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.CapSuffix
import SkewRestorationClock.Ribbon.BoardTurn

/-!
# The reflected terminal head against the reflected neutral heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`): "Turning sends the sets to their swapped reflections
in `w`, the contacts to `(w - s, w - t)`, and preserves the common neutral bit."  The initial head of
the turned reading is the reflection `revFlags w T` of the terminal head `T` of the table, and the
reflected neutral head `revFlags w Z_x` is an allowed alternative of it: `Alt (revFlags w T)
(revFlags w Z_x) a` with `a = w - s` for `Z_0` and `a = w - t` for `Z_1` (`altRev_HH_Z0`, …,
`altRev_VH_Z1`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

theorem mem_rev_rows {w : ℕ} {f : Flags} (hf : ∀ y ∈ f.2, y ≤ w) {x : ℕ} :
    x ∈ (revFlags w f).1 ↔ x ≤ w ∧ w - x ∈ f.2 := by
  simp only [revFlags, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := hf y hy
    exact ⟨by omega, by rwa [show w - (w - y) = y by omega]⟩
  · rintro ⟨hx, h⟩
    exact ⟨w - x, h, by omega⟩

theorem mem_rev_cols {w : ℕ} {f : Flags} (hf : ∀ y ∈ f.1, y ≤ w) {x : ℕ} :
    x ∈ (revFlags w f).2 ↔ x ≤ w ∧ w - x ∈ f.1 := by
  simp only [revFlags, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := hf y hy
    exact ⟨by omega, by rwa [show w - (w - y) = y by omega]⟩
  · rintro ⟨hx, h⟩
    exact ⟨w - x, h, by omega⟩

section Table

variable {R C : Finset ℕ} {s t w : ℕ}

theorem altRev_HH_Z0 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (hs : s ∈ R) (ht : t ∈ C) (hwR : w ∈ R) :
    Alt (revFlags w (R.erase w, C.erase t)) (revFlags w (R.erase s, C.erase t)) (w - s) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R.erase s, C.erase t) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R.erase s, C.erase t) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - s <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_HH_Z1 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (hs : s ∈ R) (ht : t ∈ C) (hwR : w ∈ R) :
    Alt (revFlags w (R.erase w, C.erase t)) (revFlags w (R, C)) (w - t) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - t <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_VV_Z0 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (ht : t ∉ R) (hs : s ∉ C) (hwR : w ∈ insert t R) :
    Alt (revFlags w ((insert t R).erase w, C)) (revFlags w (insert t R, insert s C)) (w - s) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ (((insert t R).erase w, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ (((insert t R).erase w, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((insert t R, insert s C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((insert t R, insert s C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - s <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_VV_Z1 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (ht : t ∉ R) (hs : s ∉ C) (hwR : w ∈ insert t R) :
    Alt (revFlags w ((insert t R).erase w, C)) (revFlags w (R, C)) (w - t) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ (((insert t R).erase w, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ (((insert t R).erase w, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - t <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_HV_Z0 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (hs : s ∈ R) (ht : t ∉ R) (hwR : w ∈ insert t R) :
    Alt (revFlags w ((insert t R).erase w, C)) (revFlags w (insert t (R.erase s), C)) (w - s) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ (((insert t R).erase w, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ (((insert t R).erase w, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((insert t (R.erase s), C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((insert t (R.erase s), C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - s <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_HV_Z1 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (hs : s ∈ R) (ht : t ∉ R) (hwR : w ∈ insert t R) :
    Alt (revFlags w ((insert t R).erase w, C)) (revFlags w (R, C)) (w - t) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ (((insert t R).erase w, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ (((insert t R).erase w, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - t <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_VH_Z0 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (ht : t ∈ C) (hs : s ∉ C) (hwR : w ∈ R) :
    Alt (revFlags w (R.erase w, C.erase t)) (revFlags w (R, insert s (C.erase t))) (w - s) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R, insert s (C.erase t)) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R, insert s (C.erase t)) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - s <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

theorem altRev_VH_Z1 (hR : R ⊆ Finset.range (w + 1)) (hC : C ⊆ Finset.range (w + 1))
    (hsw : s ≤ w) (htw : t ≤ w) (ht : t ∈ C) (hs : s ∉ C) (hwR : w ∈ R) :
    Alt (revFlags w (R.erase w, C.erase t)) (revFlags w (R, C)) (w - t) := by
  have hbR : ∀ y ∈ R, y ≤ w := fun y hy => by have := hR hy; simp at this; omega
  have hbC : ∀ y ∈ C, y ≤ w := fun y hy => by have := hC hy; simp at this; omega
  have hb1 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hb2 : ∀ y ∈ ((R.erase w, C.erase t) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc1 : ∀ y ∈ ((R, C) : Flags).2, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  have hc2 : ∀ y ∈ ((R, C) : Flags).1, y ≤ w := fun y hy => by
    simp only [Finset.mem_erase, Finset.mem_insert] at hy; grind
  refine alt_of_step (fun j => ?_) (fun k hk => ?_)
  · unfold step
    simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    by_cases hj0 : j = 0 <;> by_cases hja : j = w - t <;> simp [hj0, hja, *] <;> grind
  · simp only [mem_rev_rows hb1, mem_rev_cols hb2, mem_rev_rows hc1, mem_rev_cols hc2,
      Finset.mem_erase, Finset.mem_insert]
    constructor <;> constructor <;> intro h <;> grind

end Table

end SkewRestorationClock.Ribbon
