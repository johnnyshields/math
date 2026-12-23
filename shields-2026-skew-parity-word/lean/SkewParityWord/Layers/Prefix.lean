/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers
import SkewParityWord.Layers.LastBlock

/-!
# The greedy blocks leave a unique subideal

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the opening paragraph: a linear extension whose word begins with the full layers
`1, …, k` has, as its first elements, exactly the intervals of length at most `k`, in some order
within each layer; the subideal left is therefore unique.

Sorry-free.
-/

namespace SkewParityWord

open Finset

theorem length_layerWord_succ (J : Finset Ivl) (k : ℕ) :
    (layerWord J (k + 1)).length = (layerWord J k).length + (layerOf J (k + 1)).card := by
  rw [layerWord_succ_right, List.length_append, List.length_replicate]

theorem layerWord_zero (J : Finset Ivl) : layerWord J 0 = [] := by
  simp [layerWord]

theorem color_getElem_mid {L : List Ivl} {u : List Letter} {m : ℕ} {c : Letter} {w : List Letter}
    (hw : parityWord L = u ++ (List.replicate m c ++ w)) {p : ℕ} (hp : p < L.length)
    (h1 : u.length ≤ p) (h2 : p < u.length + m) : (L[p]'hp).color = c := by
  have hlen : p < (parityWord L).length := by simpa [length_parityWord] using hp
  have h := List.getElem_of_eq hw hlen
  rw [List.getElem_append_right h1,
    List.getElem_append_left (by simpa using (by omega : p - u.length < m)),
    List.getElem_replicate] at h
  simpa [parityWord, Ivl.color] using h

/-- A linear extension whose word begins with the full layers `1, …, k` begins with exactly the
intervals of length at most `k`. -/
theorem take_layerWord {J : Finset Ivl} (hJ : IsIvlIdeal J) (k : ℕ) {L : List Ivl}
    (hL : IsLinExt J L) {w : List Letter} (hw : parityWord L = layerWord J k ++ w) :
    (L.take (layerWord J k).length).toFinset = J.filter fun a ↦ a.2 ≤ k := by
  classical
  induction k generalizing L w with
  | zero =>
    rw [layerWord_zero]
    simp only [List.length_nil, List.take_zero, List.toFinset_nil]
    symm
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    have := hJ.2 x hx
    omega
  | succ k ih =>
    set m := (layerOf J (k + 1)).card with hm
    set n := (layerWord J k).length with hn
    have hw' : parityWord L = layerWord J k ++ (List.replicate m (layerColor (k + 1)) ++ w) := by
      rw [← List.append_assoc, ← layerWord_succ_right]
      exact hw
    have hIH := ih hL hw'
    have hlenL : L.length = n + (m + w.length) := by
      have := congrArg List.length hw'
      simpa [length_parityWord] using this
    have hnd : L.Nodup := hL.1
    -- the block of the `m` letters after the first `n`
    set B := (L.drop n).take m with hB
    have hBnd : B.Nodup := hnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
    have hBlen : B.length = m := by
      simp only [hB, List.length_take, List.length_drop]
      omega
    have hLJ : ∀ x ∈ L, x ∈ J := fun x hx ↦ by
      have : x ∈ L.toFinset := List.mem_toFinset.2 hx
      rwa [hL.2.1] at this
    have hdisj : ∀ x ∈ L.take n, x ∉ L.drop n := fun x hx hx' ↦ by
      have := List.nodup_append.1 (by rw [List.take_append_drop]; exact hnd :
        (L.take n ++ L.drop n).Nodup)
      exact this.2.2 x hx x hx' rfl
    have hT : ∀ x ∈ L.take n, x.2 ≤ k := fun x hx ↦ by
      have : x ∈ (L.take n).toFinset := List.mem_toFinset.2 hx
      rw [hIH, Finset.mem_filter] at this
      exact this.2
    have hBlock : ∀ x ∈ B, x ∈ J ∧ x.2 = k + 1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [hBlen] at hj
      have hjL : n + j < L.length := by omega
      simp only [hB, List.getElem_take, List.getElem_drop]
      set x := L[n + j]'hjL with hxdef
      have hxJ : x ∈ J := hLJ x (List.getElem_mem hjL)
      have hxdrop : x ∈ L.drop n := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp only [List.length_drop]; omega, by simp [hxdef, List.getElem_drop]⟩
      have hxlt : k < x.2 := by
        by_contra hcon
        have hxT : x ∈ (L.take n).toFinset := by
          rw [hIH]
          exact Finset.mem_filter.2 ⟨hxJ, by omega⟩
        exact hdisj x (List.mem_toFinset.1 hxT) hxdrop
      have hxc : x.color = layerColor (k + 1) :=
        color_getElem_mid hw' hjL (by omega) (by omega)
      have hpar : x.2 % 2 = (k + 1) % 2 := by
        unfold Ivl.color layerColor at hxc
        by_cases h1 : x.2 % 2 = 1 <;> by_cases h2 : (k + 1) % 2 = 1 <;> simp [h1, h2] at hxc <;>
          omega
      refine ⟨hxJ, ?_⟩
      by_contra hne
      have h3 : k + 3 ≤ x.2 := by omega
      have hz : ((x.1, k + 2) : Ivl) ∈ J := hJ.mem_of_le hxJ (by omega) (by omega)
      have hss : Ivl.ssub ((x.1, k + 2) : Ivl) x := ⟨⟨le_rfl, by simp only; omega⟩, fun h ↦ by
        have := congrArg Prod.snd h
        simp only at this
        omega⟩
      have hzL : ((x.1, k + 2) : Ivl) ∈ L := by
        have : ((x.1, k + 2) : Ivl) ∈ L.toFinset := by rw [hL.2.1]; exact hz
        simpa using this
      obtain ⟨q, hq, hqz⟩ := List.mem_iff_getElem.1 hzL
      have hqlt : q < n + j := lt_of_ssub hL hq hjL (by rw [hqz]; exact hss)
      by_cases hqn : q < n
      · have : ((x.1, k + 2) : Ivl) ∈ L.take n := by
          rw [← hqz]
          exact List.mem_iff_getElem.2 ⟨q, by simp [List.length_take]; omega, by
            rw [List.getElem_take]⟩
        have := hT _ this
        simp only at this
        omega
      · have hzc : (L[q]'hq).color = layerColor (k + 1) :=
          color_getElem_mid hw' hq (by omega) (by omega)
        rw [hqz] at hzc
        have h4 : Ivl.color ((x.1, k + 2) : Ivl) ≠ layerColor (k + 1) := by
          unfold Ivl.color layerColor
          by_cases h1 : (k + 2) % 2 = 1 <;> by_cases h2 : (k + 1) % 2 = 1 <;>
            simp [h1, h2] <;> omega
        exact h4 hzc
    -- the block is the whole layer
    have hBeq : B.toFinset = layerOf J (k + 1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hx' := hBlock x (List.mem_toFinset.1 hx)
        exact mem_layerOf.2 hx'
      · rw [List.toFinset_card_of_nodup hBnd, hBlen]
    have hlen' : (layerWord J (k + 1)).length = n + m := length_layerWord_succ J k
    rw [hlen']
    have hsplit : L.take (n + m) = L.take n ++ B := by
      rw [hB, List.take_add]
    rw [hsplit, List.toFinset_append, hIH, hBeq]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, mem_layerOf]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, by omega⟩
      · exact ⟨h.1, by omega⟩
    · rintro ⟨hx, hle⟩
      by_cases h : x.2 ≤ k
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩


variable {N r : ℕ}

/-- The greedy blocks leave a unique subideal: after the full layers `1, …, k` the intervals taken
are exactly those of length at most `k`, whatever the order within each layer. -/
theorem FlagPair.take_gamma (F : FlagPair N r) (k : ℕ) {L : List Ivl} (hL : L ∈ linExts F.ideal)
    {w : List Letter} (hw : parityWord L = F.gamma k ++ w) :
    (L.take (F.gamma k).length).toFinset = F.ideal.filter fun a ↦ a.2 ≤ k := by
  rw [F.gamma_eq_layerWord] at hw ⊢
  exact take_layerWord F.ideal_isIvlIdeal k (mem_linExts.1 hL) hw

end SkewParityWord
