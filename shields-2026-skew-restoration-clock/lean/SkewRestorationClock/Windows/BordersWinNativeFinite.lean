/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinNativeComposite

/-!
# The finite step of `lem:native-pair`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:native-pair`): "The evaluated coframe puts the spanning head inside the initial support of
`K` in that read.  Turning the opposite inclusion back exchanges and complements the labels, so the
head contains the terminal support.  The two caps differ in exactly the two descending slots.  The
balanced head has `w + 1` occupied seats, hence one of the two neutral choices."

`finite_native`: a set `S` of seats with `T ⊆ S ⊆ I`, `I \ T = {a, b}` (`a ≠ b`) and
`|S| = |T| + 1` is `T ∪ {a}` or `T ∪ {b}`.  `seats w (R, C)` is the labeled support
`(Y, 1 - X)` of a head list pair (`C` in the first copy, the complement of `R` in
`{0, …, w}` in the second); `card_seats_of_balanced`: a head with `|R| = |C|`, `R ⊆ {0, …, w}`, has
`w + 1` occupied seats.  `native_of_support_bounds` assembles them: a head list pair whose seats lie
between the seats of the terminal pair `T` and of the initial pair `I`, which differ by two seats, and
which is balanced, has the seats of one of the two neutral choices as soon as these are
`T ∪ {a}` and `T ∪ {b}`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

/-- **The finite step**: between `T` and `I`, with `I \ T` two elements, a set one element larger
than `T` is `T` plus one of them. -/
theorem finite_native {α : Type*} [DecidableEq α] {T S I : Finset α} {a b : α} (hab : a ≠ b)
    (hI : I \ T = {a, b}) (hTS : T ⊆ S) (hSI : S ⊆ I) (hcard : S.card = T.card + 1) :
    S = insert a T ∨ S = insert b T := by
  have hsub : S \ T ⊆ {a, b} := by
    rw [← hI]; exact Finset.sdiff_subset_sdiff hSI le_rfl
  have hc : (S \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTS]; omega
  obtain ⟨c, hc'⟩ := Finset.card_eq_one.1 hc
  have hcm : c ∈ ({a, b} : Finset α) := hsub (by rw [hc']; exact Finset.mem_singleton_self c)
  have hS : S = insert c T := by
    ext x
    constructor
    · intro hx
      by_cases hxT : x ∈ T
      · exact Finset.mem_insert_of_mem hxT
      · have : x ∈ S \ T := Finset.mem_sdiff.2 ⟨hx, hxT⟩
        rw [hc'] at this
        exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1 this))
    · intro hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · have : x ∈ S \ T := by rw [hc']; exact Finset.mem_singleton_self x
        exact (Finset.mem_sdiff.1 this).1
      · exact hTS hx
  rcases Finset.mem_insert.1 hcm with rfl | h
  · exact Or.inl hS
  · exact Or.inr (by rw [Finset.mem_singleton.1 h] at hS; exact hS)

/-- The labeled support `(Y, 1 - X)` of the head lists `(R, C)` of width `w`: the columns of `C`
in the first copy and the missing rows of `{0, …, w}` in the second. -/
def seats (w : ℕ) (R C : Finset ℕ) : Finset (ℕ ⊕ ℕ) :=
  C.image Sum.inl ∪ ((Finset.range (w + 1)) \ R).image Sum.inr

/-- A balanced head has `w + 1` occupied seats. -/
theorem card_seats_of_balanced {w : ℕ} {R C : Finset ℕ} (hR : R ⊆ Finset.range (w + 1))
    (hbal : R.card = C.card) : (seats w R C).card = w + 1 := by
  unfold seats
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_sdiff_of_subset hR,
      Finset.card_range]
    have := Finset.card_le_card hR
    rw [Finset.card_range] at this
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨r, -, h⟩ := Finset.mem_image.1 hx'
    exact absurd h (by simp)

/-- **A balanced head between the two caps is a neutral choice**: if `seats` of `(R, C)` lie between
those of the terminal pair `(Rt, Ct)` and of the initial pair `(Ri, Ci)`, the two caps differ by two
seats `a ≠ b`, the head is balanced, the terminal pair has `w` seats, and the two neutral choices
have the seats `T ∪ {a}`, `T ∪ {b}`, then the head has the seats of a neutral choice. -/
theorem native_of_support_bounds {w : ℕ} {R C Rt Ct Ri Ci : Finset ℕ}
    {a b : ℕ ⊕ ℕ} (hab : a ≠ b) (hI : seats w Ri Ci \ seats w Rt Ct = {a, b})
    (hT : (seats w Rt Ct).card = w) (hR : R ⊆ Finset.range (w + 1)) (hbal : R.card = C.card)
    (hTS : seats w Rt Ct ⊆ seats w R C) (hSI : seats w R C ⊆ seats w Ri Ci) :
    seats w R C = insert a (seats w Rt Ct) ∨ seats w R C = insert b (seats w Rt Ct) :=
  finite_native hab hI hTS hSI (by rw [card_seats_of_balanced hR hbal, hT])

end SkewRestorationClock.Windows
