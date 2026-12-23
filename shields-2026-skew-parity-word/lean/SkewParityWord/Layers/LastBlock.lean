/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers.Ideal

/-!
# The last block of equal letters in the word of a linear extension

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the opening of the paragraph leading to `eq:max-sum`: reading a suffix
`c^k` backwards, the last `k` removals specify a subset of the maximal intervals of color `c`,
in any of its `k!` orders.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The letter an interval contributes: `O` for odd length, `E` for even length. -/
def Ivl.color (x : Ivl) : Letter := if x.2 % 2 = 1 then Letter.O else Letter.E

/-- The parity word of a list of intervals is the list of their colors.

**No consumer here:** a definitional unfolding (`rfl`), stated so the identification of the word
with the colors can be cited by name. -/
theorem parityWord_eq_map_color (L : List Ivl) : parityWord L = L.map Ivl.color := rfl

/-- `V` contains every interval lying between two of its members. -/
def IsConvexIvl (V : Finset Ivl) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z : Ivl, 0 < z.2 → Ivl.sub x z → Ivl.sub z y → z ∈ V

theorem IsIvlIdeal.convex {J : Finset Ivl} (hJ : IsIvlIdeal J) : IsConvexIvl J :=
  fun _ _ y hy z hz _ hzy ↦ hJ.1 y hy z hz hzy

open Classical in
/-- The elements of `V` of color `c` that lie in no strictly larger element of `V`. -/
noncomputable def maxOf (V : Finset Ivl) (c : Letter) : Finset Ivl :=
  V.filter fun x ↦ x.color = c ∧ ∀ y ∈ V, ¬ Ivl.ssub x y

theorem Ivl.color_succ_ne (x y : Ivl) (h : y.2 = x.2 + 1) : x.color ≠ y.color := by
  unfold Ivl.color
  by_cases h1 : x.2 % 2 = 1 <;> by_cases h2 : y.2 % 2 = 1 <;> simp [h1, h2] <;> omega

theorem mem_maxOf {V : Finset Ivl} {c : Letter} {x : Ivl} :
    x ∈ maxOf V c ↔ x ∈ V ∧ x.color = c ∧ ∀ y ∈ V, ¬ Ivl.ssub x y := by
  simp [maxOf]

theorem Ivl.color_eq_O_iff (x : Ivl) : x.color = Letter.O ↔ x.2 % 2 = 1 := by
  unfold Ivl.color
  split_ifs with h <;> simp [h]

theorem Ivl.color_eq_E_iff (x : Ivl) : x.color = Letter.E ↔ x.2 % 2 = 0 := by
  unfold Ivl.color
  split_ifs with h <;> simp [h]
  omega

theorem convex_sdiff {J : Finset Ivl} (hJ : IsConvexIvl J) {a : Letter} {S : Finset Ivl}
    (hS : S ⊆ maxOf J a) : IsConvexIvl (J \ S) := by
  intro x hx y hy z hz hxz hzy
  have hxJ := (Finset.mem_sdiff.1 hx).1
  have hyJ := (Finset.mem_sdiff.1 hy).1
  have hzJ := hJ x hxJ y hyJ z hz hxz hzy
  refine Finset.mem_sdiff.2 ⟨hzJ, fun hzS ↦ ?_⟩
  by_cases hzy' : z = y
  · exact (Finset.mem_sdiff.1 hy).2 (hzy' ▸ hzS)
  · exact (mem_maxOf.1 (hS hzS)).2.2 y hyJ ⟨hzy, hzy'⟩

theorem color_getElem {L : List Ivl} {u : List Letter} {k : ℕ} {c : Letter}
    (hw : parityWord L = u ++ List.replicate k c) {p : ℕ} (hp : p < L.length)
    (hn : u.length ≤ p) : (L[p]'hp).color = c := by
  have hlen : p < (parityWord L).length := by simpa [length_parityWord] using hp
  have h1 := List.getElem_of_eq hw hlen
  have hlt : p < (u ++ List.replicate k c).length := by rw [← hw]; exact hlen
  rw [List.getElem_append_right hn, List.getElem_replicate] at h1
  simpa [parityWord, Ivl.color] using h1

theorem length_of_parityWord_eq {L : List Ivl} {u : List Letter} {k : ℕ} {c : Letter}
    (hw : parityWord L = u ++ List.replicate k c) : L.length = u.length + k := by
  have := congrArg List.length hw
  simpa [length_parityWord] using this

/-- If `x` occurs before `y` in a linear extension is forced by `x ⊊ y`: the larger element comes
later. -/
theorem lt_of_ssub {V : Finset Ivl} {L : List Ivl} (hL : IsLinExt V L) {p q : ℕ}
    (hp : p < L.length) (hq : q < L.length) (h : Ivl.ssub (L[p]'hp) (L[q]'hq)) : p < q := by
  by_contra hle
  rw [not_lt] at hle
  rcases hle.lt_or_eq with hlt | heq
  · exact (List.pairwise_iff_getElem.1 hL.2.2 q p hq hp hlt) h
  · subst heq
    exact h.2 rfl

/-- An interval strictly inside another can be enlarged by one step inside it. -/
theorem exists_cover_between {x y : Ivl} (h : Ivl.ssub x y) :
    y.2 = x.2 + 1 ∨ ∃ z : Ivl, z.2 = x.2 + 1 ∧ Ivl.sub x z ∧ Ivl.sub z y ∧ z ≠ y := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hlt : x.2 < y.2 := Ivl.ssub_length_lt ⟨⟨h1, h2⟩, h3⟩
  by_cases hy : y.2 = x.2 + 1
  · exact Or.inl hy
  · right
    by_cases hs : y.1 < x.1
    · refine ⟨(x.1 - 1, x.2 + 1), rfl, ⟨by dsimp only; omega, by dsimp only; omega⟩,
        ⟨by dsimp only; omega, by dsimp only; omega⟩, fun h ↦ ?_⟩
      have := congrArg Prod.snd h
      simp at this
      omega
    · refine ⟨(x.1, x.2 + 1), rfl, ⟨le_rfl, by simp⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun h ↦ ?_⟩
      have := congrArg Prod.snd h
      simp at this
      omega

/-- The last `k` elements of a linear extension whose word ends in `c^k` are maximal of color `c`.
Convexity of `V` supplies the intermediate interval when two elements of the same color are
nested. -/
theorem lastBlock_mem_maxOf {V : Finset Ivl} (hV : IsConvexIvl V) {L : List Ivl}
    (hL : IsLinExt V L) {u : List Letter} {k : ℕ} {c : Letter}
    (hw : parityWord L = u ++ List.replicate k c) {x : Ivl} (hx : x ∈ L.drop u.length) :
    x ∈ maxOf V c := by
  have hlenL := length_of_parityWord_eq hw
  obtain ⟨p', hp', hpx⟩ := List.mem_iff_getElem.1 hx
  rw [List.getElem_drop] at hpx
  have hp : u.length + p' < L.length := by
    rw [List.length_drop] at hp'
    omega
  have hxV : x ∈ V := by
    have : x ∈ L.toFinset := by simpa using List.mem_of_mem_drop hx
    rwa [hL.2.1] at this
  have hxc : x.color = c := by
    rw [← hpx]
    exact color_getElem hw hp (by omega)
  rw [mem_maxOf]
  refine ⟨hxV, hxc, fun y hy hxy ↦ ?_⟩
  have hyL : y ∈ L := by
    have : y ∈ L.toFinset := by rw [hL.2.1]; exact hy
    simpa using this
  obtain ⟨q, hq, hqy⟩ := List.mem_iff_getElem.1 hyL
  have hlt : u.length + p' < q := lt_of_ssub hL hp hq (by rw [hpx, hqy]; exact hxy)
  have hyc : y.color = c := by
    rw [← hqy]
    exact color_getElem hw hq (by omega)
  have hlen := Ivl.ssub_length_lt hxy
  rcases exists_cover_between hxy with h1 | ⟨z, hz1, hz2, hz3, hz4⟩
  · -- adjacent lengths have different colors
    exact absurd (hxc.trans hyc.symm) (Ivl.color_succ_ne x y h1)
  · have hzV : z ∈ V := hV x hxV y hy z (by omega) hz2 hz3
    have hzL : z ∈ L := by
      have : z ∈ L.toFinset := by rw [hL.2.1]; exact hzV
      simpa using this
    obtain ⟨s, hs, hsz⟩ := List.mem_iff_getElem.1 hzL
    have hxz : Ivl.ssub x z := ⟨hz2, fun h ↦ by rw [← h] at hz1; omega⟩
    have hzy : Ivl.ssub z y := ⟨hz3, hz4⟩
    have h1 : u.length + p' < s := lt_of_ssub hL hp hs (by rw [hpx, hsz]; exact hxz)
    have hzc : z.color = c := by
      rw [← hsz]
      exact color_getElem hw hs (by omega)
    exact absurd (hxc.trans hzc.symm) (Ivl.color_succ_ne x z hz1)


/-- The linear extensions whose word ends in `c^k` are the linear extensions of the complement of a
`k`-subset of the maximal elements of color `c`, followed by that subset in any of its `k!`
orders. -/
theorem card_filter_linExts_lastBlock {V : Finset Ivl} (hV : IsConvexIvl V) (c : Letter) (k : ℕ)
    (u : List Letter) :
    ((linExts V).filter fun L ↦ parityWord L = u ++ List.replicate k c).card =
      k.factorial * ∑ S ∈ (maxOf V c).powersetCard k,
        ((linExts (V \ S)).filter fun L ↦ parityWord L = u).card := by
  classical
  set n := u.length with hn
  have hf : ∀ L ∈ (linExts V).filter (fun L ↦ parityWord L = u ++ List.replicate k c),
      (L.drop n).toFinset ∈ (maxOf V c).powersetCard k := by
    intro L hL
    rw [Finset.mem_filter, mem_linExts] at hL
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ lastBlock_mem_maxOf hV hL.1 hL.2 (by simpa using hx), ?_⟩
    rw [List.toFinset_card_of_nodup (hL.1.1.sublist (List.drop_sublist _ _)), List.length_drop,
      length_of_parityWord_eq hL.2]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  have hperm : (permsOf S).card = k.factorial := by rw [card_permsOf, hS.2]
  rw [← hperm, ← Finset.card_product]
  apply Finset.card_nbij' (fun L ↦ (L.drop n, L.take n)) (fun p ↦ p.2 ++ p.1)
  · intro L hL
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hL
    obtain ⟨⟨hLe, hLw⟩, hLS⟩ := hL
    have hlen := length_of_parityWord_eq hLw
    have hnd := hLe.1
    rw [← List.take_append_drop n L] at hnd
    have hdisj := List.nodup_append.1 hnd
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_permsOf, Finset.mem_filter,
      mem_linExts]
    refine ⟨⟨hdisj.2.1, hLS⟩, ⟨⟨hdisj.1, ?_, ?_⟩, ?_⟩⟩
    · ext x
      simp only [List.mem_toFinset, Finset.mem_sdiff]
      constructor
      · intro hx
        refine ⟨?_, fun hxS ↦ ?_⟩
        · have : x ∈ L.toFinset := by simpa using List.mem_of_mem_take hx
          rwa [hLe.2.1] at this
        · rw [← hLS] at hxS
          exact hdisj.2.2 x hx x (by simpa using hxS) rfl
      · rintro ⟨hxV, hxS⟩
        have hxL : x ∈ L := by
          have : x ∈ L.toFinset := by rw [hLe.2.1]; exact hxV
          simpa using this
        rw [← List.take_append_drop n L, List.mem_append] at hxL
        rcases hxL with h | h
        · exact h
        · exact absurd (by rw [← hLS]; simpa using h) hxS
    · exact hLe.2.2.sublist (List.take_sublist _ _)
    · have := congrArg (List.take n) hLw
      rw [List.take_left' (by simp [hn])] at this
      simpa [parityWord, List.map_take, hn] using this
  · rintro ⟨P, L'⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_permsOf, Finset.mem_filter,
      mem_linExts] at hp
    obtain ⟨⟨hPn, hPS⟩, ⟨⟨hL'n, hL's, hL'p⟩, hL'w⟩⟩ := hp
    have hSmax : ∀ x ∈ P, x ∈ maxOf V c := fun x hx ↦ by
      have : x ∈ P.toFinset := by simpa using hx
      rw [hPS] at this
      exact hS.1 this
    have hPlen : P.length = k := by
      rw [← hS.2, ← hPS, List.toFinset_card_of_nodup hPn]
    have hL'len : L'.length = n := by
      have := congrArg List.length hL'w
      simpa [length_parityWord] using this
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hL'n, hPn, fun a ha b hb hab ↦ ?_⟩
      have h1 : a ∈ L'.toFinset := by simpa using ha
      rw [hL's, Finset.mem_sdiff] at h1
      have h2 := hSmax b hb
      have h3 : b ∈ P.toFinset := by simpa using hb
      rw [hPS] at h3
      exact h1.2 (hab ▸ h3)
    · rw [List.toFinset_append, hL's, hPS]
      exact Finset.sdiff_union_of_subset (fun x hx ↦ (mem_maxOf.1
        (hS.1 hx)).1)
    · rw [List.pairwise_append]
      refine ⟨hL'p, List.pairwise_of_forall_mem_list fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
      · exact (mem_maxOf.1 (hSmax b hb)).2.2 a (mem_maxOf.1 (hSmax a ha)).1
      · have h1 : a ∈ L'.toFinset := by simpa using ha
        rw [hL's, Finset.mem_sdiff] at h1
        exact (mem_maxOf.1 (hSmax b hb)).2.2 a h1.1
    · rw [parityWord_append, hL'w]
      congr 1
      rw [List.eq_replicate_iff]
      refine ⟨by rw [length_parityWord, hPlen], fun l hl ↦ ?_⟩
      simp only [parityWord, List.mem_map] at hl
      obtain ⟨x, hx, rfl⟩ := hl
      exact (mem_maxOf.1 (hSmax x hx)).2.1
    · rw [List.drop_left' hL'len]
      rw [hPS]
  · intro L hL
    simp
  · rintro ⟨P, L'⟩ hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_permsOf, Finset.mem_filter,
      mem_linExts] at hp
    obtain ⟨⟨hPn, hPS⟩, ⟨-, hL'w⟩⟩ := hp
    have hL'len : L'.length = n := by
      have := congrArg List.length hL'w
      simpa [length_parityWord] using this
    simp [List.drop_left' hL'len, List.take_left' hL'len]

end SkewParityWord
