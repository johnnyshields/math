-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/WindowCards.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/WindowCards.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/WindowCards.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Flags

/-!
# Cardinalities of flag windows and the boundary height

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames): the numbers of rows and columns
of a window of the full flags differ by the change of the boundary height across it.

For a connected diagram `S` and a window of consecutive positions `lo, …, lo - 1 + m` inside
`1 ≤ k < N`, the number of column flags minus the number of row flags equals
`H(lo - 1 + m) - H(lo - 1)`, where `H(k)` is the height of the diagonal at content
`minContent S + k`.  Consequently two singleton endpoints give equal numbers.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

theorem card_window_eq (L : Finset ℤ) (lo hi off : ℤ) :
    (window L lo hi off).card = (L.filter fun x => lo ≤ x ∧ x ≤ hi).card := by
  unfold window
  exact Finset.card_image_of_injective _ (sub_left_injective)

theorem card_window_succ (L : Finset ℤ) (lo hi off : ℤ) (h : lo ≤ hi + 1) :
    (window L lo (hi + 1) off).card =
      (window L lo hi off).card + (if hi + 1 ∈ L then 1 else 0) := by
  rw [card_window_eq, card_window_eq]
  by_cases hm : hi + 1 ∈ L
  · have e : L.filter (fun x => lo ≤ x ∧ x ≤ hi + 1) =
        insert (hi + 1) (L.filter fun x => lo ≤ x ∧ x ≤ hi) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases hx : x = hi + 1
        · exact Or.inl hx
        · exact Or.inr ⟨h1, h2, by omega⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨hm, h, le_rfl⟩
        · exact ⟨h1, h2, by omega⟩
    rw [e, Finset.card_insert_of_notMem (by simp), if_pos hm]
  · have e : L.filter (fun x => lo ≤ x ∧ x ≤ hi + 1) = L.filter fun x => lo ≤ x ∧ x ≤ hi := by
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, ?_⟩
        by_contra hx
        have : x = hi + 1 := by omega
        exact hm (this ▸ h1)
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, by omega⟩
    rw [e, if_neg hm]; rfl

/-- The step of the boundary height: `A_k - B_k = H(k) - H(k - 1)`. -/
theorem wordA_sub_wordB (S : Diagram) (k : ℤ) :
    wordA S k - wordB S k = height S (minContent S + k) - height S (minContent S + (k - 1)) := by
  unfold wordA wordB bitA bitB height
  have e : minContent S + k - 1 = minContent S + (k - 1) := by ring
  rw [e]; ring

/-- The window cardinalities differ by the change of height. -/
theorem card_window_diff {S : Diagram} (hS : IsConnectedSkew S) {lo : ℤ} (hlo : 1 ≤ lo) :
    ∀ m : ℕ, lo - 1 + m < span S → ∀ off off' : ℤ,
      ((window (flagC S) lo (lo - 1 + m) off).card : ℤ) -
        (window (flagI S) lo (lo - 1 + m) off').card =
      height S (minContent S + (lo - 1 + m)) - height S (minContent S + (lo - 1)) := by
  have hb := isBitData_of_isConnectedSkew hS
  intro m
  induction m with
  | zero =>
    intro _ off off'
    have e1 : window (flagC S) lo (lo - 1 + ((0 : ℕ) : ℤ)) off = ∅ := by
      ext y; simp only [mem_window, Finset.notMem_empty, iff_false]; push_cast; omega
    have e2 : window (flagI S) lo (lo - 1 + ((0 : ℕ) : ℤ)) off' = ∅ := by
      ext y; simp only [mem_window, Finset.notMem_empty, iff_false]; push_cast; omega
    rw [e1, e2]; simp
  | succ m ih =>
    intro hm off off'
    have hm' : lo - 1 + m < span S := by push_cast at hm; omega
    have e : lo - 1 + ((m + 1 : ℕ) : ℤ) = (lo - 1 + m) + 1 := by push_cast; ring
    rw [e, card_window_succ _ _ _ _ (by omega), card_window_succ _ _ _ _ (by omega)]
    have ih' := ih hm' off off'
    have hk : 1 ≤ lo - 1 + m + 1 ∧ lo - 1 + m + 1 < span S := by
      push_cast at hm; omega
    have hbit := hb.2.1 (lo - 1 + m + 1).toNat (by omega) (by omega)
    have hz : (((lo - 1 + m + 1).toNat : ℕ) : ℤ) = lo - 1 + m + 1 := by omega
    have hA : wordA S (lo - 1 + m + 1) = bitA S (minContent S + ((lo - 1 + m + 1).toNat : ℕ)) := by
      unfold wordA; rw [hz]
    have hB : wordB S (lo - 1 + m + 1) = bitB S (minContent S + ((lo - 1 + m + 1).toNat : ℕ)) := by
      unfold wordB; rw [hz]
    have hstep := wordA_sub_wordB S (lo - 1 + m + 1)
    have e2 : lo - 1 + m + 1 - 1 = lo - 1 + m := by ring
    rw [e2] at hstep
    beta_reduce at hbit
    rw [← hA, ← hB] at hbit
    have mA : lo - 1 + m + 1 ∈ flagC S ↔ wordA S (lo - 1 + m + 1) = 1 := by
      rw [mem_flagC]; constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨hk.1, hk.2, h⟩
    have mB : lo - 1 + m + 1 ∈ flagI S ↔ wordB S (lo - 1 + m + 1) = 1 := by
      rw [mem_flagI]; constructor
      · rintro ⟨-, -, h⟩; exact h
      · intro h; exact ⟨hk.1, hk.2, h⟩
    by_cases a1 : wordA S (lo - 1 + m + 1) = 1 <;> by_cases b1 : wordB S (lo - 1 + m + 1) = 1 <;>
      simp only [mA, mB, a1, b1, if_true, if_false] <;> push_cast <;> omega

/-- Two singleton diagonals bounding a window give equal numbers of row and column flags. -/
theorem card_window_eq_of_singleton {S : Diagram} (hS : IsConnectedSkew S) {lo : ℤ} (hlo : 1 ≤ lo)
    {m : ℕ} (hm : lo - 1 + m < span S) (h0 : height S (minContent S + (lo - 1)) = 1)
    (h1 : height S (minContent S + (lo - 1 + m)) = 1) (off off' : ℤ) :
    (window (flagC S) lo (lo - 1 + m) off).card = (window (flagI S) lo (lo - 1 + m) off').card := by
  have := card_window_diff hS hlo m hm off off'
  omega

end SkewRibbonPeriod.Response
