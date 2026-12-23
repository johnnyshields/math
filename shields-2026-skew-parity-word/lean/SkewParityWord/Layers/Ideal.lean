/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Intervals

/-!
# Layers of an interval ideal and linear extensions

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the greedy block structure at the head of the section: the layers
`A_j` of lengths, the shift `[i, j] ↦ [i, j - k]`, and the count of linear extensions whose
chronological word begins with the full layers.

Everything here is stated for an abstract ideal `J` of nonempty intervals; `FlagPair.ideal` is
one.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-! ## Ideals, layers and shifts -/

/-- A lower ideal of nonempty intervals. -/
def IsIvlIdeal (J : Finset Ivl) : Prop := IsLowerIdeal J ∧ ∀ a ∈ J, 0 < a.2

/-- The elements of length `j`. -/
def layerOf (J : Finset Ivl) (j : ℕ) : Finset Ivl := J.filter fun a ↦ a.2 = j

/-- The shift `[i, j] ↦ [i, j - k]` (start kept, length decreased by `k`) of the elements of
length greater than `k`. -/
def shiftN (k : ℕ) (J : Finset Ivl) : Finset Ivl :=
  (J.filter fun a ↦ k < a.2).image fun a ↦ (a.1, a.2 - k)

/-- Interchange `O` and `E`. -/
def Letter.swap : Letter → Letter
  | Letter.O => Letter.E
  | Letter.E => Letter.O

/-- `σ_k`: interchange `O` and `E` in a word for odd `k`, fix it for even `k`. -/
def sigmaWord (k : ℕ) (w : List Letter) : List Letter :=
  if k % 2 = 1 then w.map Letter.swap else w

theorem Letter.swap_swap (c : Letter) : c.swap.swap = c := by cases c <;> rfl

theorem map_swap_swap (w : List Letter) : (w.map Letter.swap).map Letter.swap = w := by
  simp [List.map_map, Function.comp_def, Letter.swap_swap]

theorem sigmaWord_succ (k : ℕ) (w : List Letter) :
    sigmaWord (k + 1) w = sigmaWord k (w.map Letter.swap) := by
  unfold sigmaWord
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have : (k + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (k + 1) % 2 = 0 := by omega
    simp [h, this, Function.comp_def, Letter.swap_swap]

theorem mem_layerOf {J : Finset Ivl} {j : ℕ} {a : Ivl} : a ∈ layerOf J j ↔ a ∈ J ∧ a.2 = j := by
  simp [layerOf]

theorem mem_shiftN {k : ℕ} {J : Finset Ivl} {a : Ivl} :
    a ∈ shiftN k J ↔ 0 < a.2 ∧ (a.1, a.2 + k) ∈ J := by
  unfold shiftN
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hk⟩, rfl⟩
    refine ⟨by simpa using hk, ?_⟩
    have : b.2 - k + k = b.2 := by omega
    simpa [this] using hb
  · rintro ⟨h0, hJ⟩
    exact ⟨(a.1, a.2 + k), ⟨hJ, by simp; omega⟩, by simp⟩

theorem shiftN_shiftN (k l : ℕ) (J : Finset Ivl) : shiftN l (shiftN k J) = shiftN (k + l) J := by
  ext a
  simp only [mem_shiftN]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by simpa [Nat.add_assoc, Nat.add_comm l k] using h2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨h0, by omega, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm l k] using h1

theorem IsIvlIdeal.shiftN {J : Finset Ivl} (hJ : IsIvlIdeal J) (k : ℕ) :
    IsIvlIdeal (shiftN k J) := by
  refine ⟨fun a ha b hb hba ↦ ?_, fun a ha ↦ (mem_shiftN.1 ha).1⟩
  rw [mem_shiftN] at ha ⊢
  refine ⟨hb, hJ.1 _ ha.2 (b.1, b.2 + k) (by omega) ?_⟩
  unfold Ivl.sub at hba ⊢
  simp only at hba ⊢
  omega

theorem mem_layerOf_shiftN {k j : ℕ} {J : Finset Ivl} {a : Ivl} :
    a ∈ layerOf (shiftN k J) j ↔ a.2 = j ∧ 0 < j ∧ (a.1, j + k) ∈ J := by
  rw [mem_layerOf, mem_shiftN]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    subst h2
    exact ⟨rfl, h0, h1⟩
  · rintro ⟨h2, h0, h1⟩
    subst h2
    exact ⟨⟨h0, h1⟩, rfl⟩

/-- The layer of length `j + 1` of `J` has as many elements as the layer of length `j` of the
`1`-shift of `J`. -/
theorem card_layerOf_shiftN {k j : ℕ} {J : Finset Ivl} (hj : 0 < j) :
    (layerOf (shiftN k J) j).card = (layerOf J (j + k)).card := by
  apply Finset.card_nbij' (fun a ↦ (a.1, a.2 + k)) (fun a ↦ (a.1, a.2 - k))
  · intro a ha
    rw [Finset.mem_coe, mem_layerOf_shiftN] at ha
    rw [Finset.mem_coe, mem_layerOf]
    obtain ⟨h1, -, h3⟩ := ha
    refine ⟨?_, by simp [h1]⟩
    simpa [h1] using h3
  · intro a ha
    rw [Finset.mem_coe, mem_layerOf] at ha
    rw [Finset.mem_coe, mem_layerOf_shiftN]
    obtain ⟨h1, h2⟩ := ha
    refine ⟨by simp; omega, hj, ?_⟩
    have : (a.1, j + k) = a := Prod.ext rfl h2.symm
    simpa [this] using h1
  · intro a ha
    simp
  · intro a ha
    rw [Finset.mem_coe, mem_layerOf] at ha
    have : a.2 - k + k = a.2 := by
      have := ha.2; omega
    simp [this]

/-! ## Linear extensions -/


theorem parityWord_append (L L' : List Ivl) :
    parityWord (L ++ L') = parityWord L ++ parityWord L' := by
  simp [parityWord]

theorem length_parityWord (L : List Ivl) : (parityWord L).length = L.length := by
  simp [parityWord]

/-- The permutations of the elements of a finite set. -/
noncomputable def permsOf (S : Finset Ivl) : Finset (List Ivl) :=
  open Classical in S.toList.permutations.toFinset

theorem mem_permsOf {S : Finset Ivl} {P : List Ivl} :
    P ∈ permsOf S ↔ P.Nodup ∧ P.toFinset = S := by
  classical
  unfold permsOf
  simp only [List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 (Finset.nodup_toList S), ?_⟩
    ext x
    simp [h.mem_iff]
  · rintro ⟨h1, h2⟩
    exact List.perm_of_nodup_nodup_toFinset_eq h1 (Finset.nodup_toList S)
      (by rw [h2]; ext; simp)

theorem card_permsOf (S : Finset Ivl) : (permsOf S).card = S.card.factorial := by
  classical
  unfold permsOf
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList S)),
    List.length_permutations, Finset.length_toList]

theorem length_of_mem_permsOf {S : Finset Ivl} {P : List Ivl} (h : P ∈ permsOf S) :
    P.length = S.card := by
  classical
  rw [mem_permsOf] at h
  rw [← h.2, List.toFinset_card_of_nodup h.1]


/-- In a lower ideal, every shorter interval at the same start is present. -/
theorem IsIvlIdeal.mem_of_le {J : Finset Ivl} (hJ : IsIvlIdeal J) {a : Ivl} (ha : a ∈ J)
    {l : ℕ} (hl0 : 0 < l) (hl : l ≤ a.2) : (a.1, l) ∈ J :=
  hJ.1 a ha (a.1, l) hl0 ⟨le_rfl, by simp; omega⟩

theorem letter_of_parity {L : List Ivl} {m : ℕ} {w : List Letter}
    (hw : parityWord L = List.replicate m Letter.O ++ w) {q : ℕ} (hq : q < m)
    (hq' : q < L.length) : (L[q]'hq').2 % 2 = 1 := by
  have hlen : q < (parityWord L).length := by simpa [length_parityWord] using hq'
  have h1 := List.getElem_of_eq hw hlen
  rw [List.getElem_append_left (by simpa using hq), List.getElem_replicate] at h1
  simp only [parityWord, List.getElem_map] at h1
  by_contra hne
  simp [hne] at h1

theorem take_O_length_one {J : Finset Ivl} (hJ : IsIvlIdeal J) {L : List Ivl}
    (hL : IsLinExt J L) {m : ℕ} {w : List Letter}
    (hw : parityWord L = List.replicate m Letter.O ++ w) (a : Ivl) (ha : a ∈ L.take m) :
    a.2 = 1 := by
  obtain ⟨p, hp, hpa⟩ := List.mem_iff_getElem.1 ha
  rw [List.length_take, lt_min_iff] at hp
  obtain ⟨hpm, hpL⟩ := hp
  have hpa' : L[p]'hpL = a := by rwa [List.getElem_take] at hpa
  have haL : a ∈ L := hpa' ▸ List.getElem_mem hpL
  have haJ : a ∈ J := by
    have : a ∈ L.toFinset := by simpa using haL
    rwa [hL.2.1] at this
  have hodd : a.2 % 2 = 1 := by
    have := letter_of_parity hw hpm hpL
    rwa [hpa'] at this
  by_contra hne
  have h0 := hJ.2 a haJ
  have h3 : 3 ≤ a.2 := by omega
  have hzJ : (a.1, 2) ∈ J := hJ.mem_of_le haJ (by omega) (by omega)
  have hzL : (a.1, 2) ∈ L := by
    have : (a.1, 2) ∈ L.toFinset := by rw [hL.2.1]; exact hzJ
    simpa using this
  obtain ⟨q, hq, hqz⟩ := List.mem_iff_getElem.1 hzL
  rcases lt_trichotomy q p with hlt | heq | hgt
  · have := letter_of_parity hw (by omega) hq
    rw [hqz] at this
    simp at this
  · obtain rfl := heq
    have h2 : a = (a.1, 2) := hpa'.symm.trans hqz
    have h2' := congrArg Prod.snd h2
    simp at h2'
    omega
  · have hpw := List.pairwise_iff_getElem.1 hL.2.2 p q hpL hq hgt
    rw [hpa', hqz] at hpw
    apply hpw
    refine ⟨⟨le_rfl, by simp; omega⟩, ?_⟩
    intro h
    have h2 := congrArg Prod.snd h
    simp at h2
    omega


theorem parityWord_eq_replicate_O {P : List Ivl} (h : ∀ a ∈ P, a.2 = 1) :
    parityWord P = List.replicate P.length Letter.O := by
  rw [List.eq_replicate_iff]
  refine ⟨length_parityWord P, ?_⟩
  intro b hb
  simp only [parityWord, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  simp [h a ha]

/-- The linear extensions whose word starts with `O^m`, `m` the size of the first layer, are the
permutations of the first layer followed by a linear extension of the rest. -/
theorem card_filter_linExts_layerOne {J : Finset Ivl} (hJ : IsIvlIdeal J) (w : List Letter) :
    ((linExts J).filter fun L ↦
        parityWord L = List.replicate (layerOf J 1).card Letter.O ++ w).card
      = (layerOf J 1).card.factorial *
        ((linExts (J.filter fun a ↦ 1 < a.2)).filter fun L ↦ parityWord L = w).card := by
  classical
  rw [← card_permsOf, ← Finset.card_product]
  symm
  apply Finset.card_nbij' (fun p ↦ p.1 ++ p.2)
    (fun L ↦ (L.take (layerOf J 1).card, L.drop (layerOf J 1).card))
  · rintro ⟨P, Q⟩ hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      mem_linExts, mem_permsOf] at hpq
    obtain ⟨⟨hPn, hPs⟩, ⟨⟨hQn, hQs, hQp⟩, hQw⟩⟩ := hpq
    have hP1 : ∀ a ∈ P, a ∈ J ∧ a.2 = 1 := fun a ha ↦ by
      have : a ∈ P.toFinset := by simpa using ha
      rw [hPs] at this
      exact mem_layerOf.1 this
    have hQ1 : ∀ a ∈ Q, a ∈ J ∧ 1 < a.2 := fun a ha ↦ by
      have : a ∈ Q.toFinset := by simpa using ha
      rw [hQs] at this
      simpa using this
    have hlen : P.length = (layerOf J 1).card := by
      rw [← hPs, List.toFinset_card_of_nodup hPn]
    simp only [Finset.coe_filter, mem_linExts]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hPn, hQn, fun a ha b hb hab ↦ ?_⟩
      have := (hP1 a ha).2
      have := (hQ1 b hb).2
      subst hab
      omega
    · rw [List.toFinset_append, hPs, hQs]
      ext x
      simp only [Finset.mem_union, mem_layerOf, Finset.mem_filter]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hx
        have := hJ.2 x hx
        by_cases h1 : x.2 = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    · rw [List.pairwise_append]
      refine ⟨List.pairwise_of_forall_mem_list fun a ha b hb ↦ ?_, hQp, fun a ha b hb ↦ ?_⟩
      · have h1 := (hP1 a ha).2
        have h2 := (hP1 b hb).2
        intro h
        have := Ivl.ssub_length_lt h
        omega
      · have h1 := (hP1 a ha).2
        have h2 := (hQ1 b hb).2
        intro h
        have := Ivl.ssub_length_lt h
        omega
    · rw [parityWord_append, hQw, parityWord_eq_replicate_O fun a ha ↦ (hP1 a ha).2, hlen]
  · intro L hL
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hL
    obtain ⟨hLe, hLw⟩ := hL
    have h1 := take_O_length_one hJ hLe hLw
    set m := (layerOf J 1).card with hm
    have hlenL : m ≤ L.length := by
      have := congrArg List.length hLw
      simp [length_parityWord] at this
      omega
    have hPn : (L.take m).Nodup := hLe.1.sublist (List.take_sublist _ _)
    have hQn : (L.drop m).Nodup := hLe.1.sublist (List.drop_sublist _ _)
    have hPJ : (L.take m).toFinset ⊆ layerOf J 1 := by
      intro a ha
      have haL : a ∈ L.take m := by simpa using ha
      have haL' : a ∈ L := List.mem_of_mem_take haL
      have : a ∈ L.toFinset := by simpa using haL'
      rw [hLe.2.1] at this
      exact mem_layerOf.2 ⟨this, h1 a haL⟩
    have hPcard : (L.take m).toFinset.card = m := by
      rw [List.toFinset_card_of_nodup hPn, List.length_take]
      omega
    have hPs : (L.take m).toFinset = layerOf J 1 :=
      Finset.eq_of_subset_of_card_le hPJ (by rw [hPcard])
    have hdisj := List.nodup_append.1 (by rw [List.take_append_drop]; exact hLe.1 :
      (L.take m ++ L.drop m).Nodup)
    have hQs : (L.drop m).toFinset = J.filter fun a ↦ 1 < a.2 := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_filter]
      constructor
      · intro hx
        have hxL : x ∈ L := List.mem_of_mem_drop hx
        have hxJ : x ∈ J := by
          have : x ∈ L.toFinset := by simpa using hxL
          rwa [hLe.2.1] at this
        refine ⟨hxJ, ?_⟩
        have hne : x.2 ≠ 1 := fun h1' ↦ by
          have hxP : x ∈ L.take m := by
            have : x ∈ (layerOf J 1) := mem_layerOf.2 ⟨hxJ, h1'⟩
            rw [← hPs] at this
            simpa using this
          exact hdisj.2.2 x hxP x hx rfl
        have := hJ.2 x hxJ
        omega
      · rintro ⟨hxJ, hx1⟩
        have hxL : x ∈ L := by
          have : x ∈ L.toFinset := by rw [hLe.2.1]; exact hxJ
          simpa using this
        rw [← List.take_append_drop m L, List.mem_append] at hxL
        rcases hxL with hxP | hxQ
        · have := h1 x hxP
          omega
        · exact hxQ
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, mem_linExts,
      mem_permsOf]
    refine ⟨⟨hPn, hPs⟩, ⟨hQn, hQs, ?_⟩, ?_⟩
    · exact hLe.2.2.sublist (List.drop_sublist _ _)
    · have := congrArg (List.drop m) hLw
      rw [List.drop_append_of_le_length (by simp)] at this
      simpa [parityWord, List.map_drop, hm] using this
  · rintro ⟨P, Q⟩ hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_permsOf] at hpq
    have hlen : P.length = (layerOf J 1).card := by
      rw [← hpq.1.2, List.toFinset_card_of_nodup hpq.1.1]
    simp [hlen]
  · intro L hL
    simp


/-! ## Shifting the interval ideal by one -/

/-- Lengthen an interval by one, keeping the start. -/
def ivlUp (a : Ivl) : Ivl := (a.1, a.2 + 1)

/-- Shorten an interval by one, keeping the start. -/
def ivlDn (a : Ivl) : Ivl := (a.1, a.2 - 1)

theorem ivlUp_injective : Function.Injective ivlUp := by
  intro a b h
  simp only [ivlUp, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

theorem ivlDn_ivlUp (a : Ivl) : ivlDn (ivlUp a) = a := by simp [ivlDn, ivlUp]

theorem ivlUp_ivlDn {a : Ivl} (h : 1 ≤ a.2) : ivlUp (ivlDn a) = a := by
  refine Prod.ext rfl ?_
  simp only [ivlDn, ivlUp]
  omega

theorem ssub_ivlUp_iff (a b : Ivl) : Ivl.ssub (ivlUp b) (ivlUp a) ↔ Ivl.ssub b a := by
  unfold Ivl.ssub Ivl.sub ivlUp
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by simp at h2; omega⟩, fun h ↦ h3 (by rw [h])⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, by simp; omega⟩, fun h ↦ h3 ?_⟩
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)

theorem parityWord_map_ivlUp (Q : List Ivl) :
    parityWord (Q.map ivlUp) = (parityWord Q).map Letter.swap := by
  simp only [parityWord, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, ivlUp]
  by_cases h1 : (a.2 + 1) % 2 = 1 <;> by_cases h2 : a.2 % 2 = 1 <;>
    simp [h1, h2, Letter.swap] <;> omega

theorem parityWord_map_ivlDn {Q : List Ivl} (h : ∀ a ∈ Q, 1 ≤ a.2) :
    parityWord (Q.map ivlDn) = (parityWord Q).map Letter.swap := by
  simp only [parityWord, List.map_map]
  apply List.map_congr_left
  intro a ha
  have := h a ha
  simp only [Function.comp_apply, ivlDn]
  by_cases h1 : (a.2 - 1) % 2 = 1 <;> by_cases h2 : a.2 % 2 = 1 <;>
    simp [h1, h2, Letter.swap] <;> omega

theorem filter_one_lt_eq_image (J : Finset Ivl) :
    (J.filter fun a ↦ 1 < a.2) = (shiftN 1 J).image ivlUp := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_image, mem_shiftN]
  constructor
  · rintro ⟨ha, h1⟩
    refine ⟨ivlDn a, ⟨by simp [ivlDn]; omega, ?_⟩, ivlUp_ivlDn (by omega)⟩
    simpa [ivlDn, show a.2 - 1 + 1 = a.2 by omega] using ha
  · rintro ⟨b, ⟨hb0, hb⟩, rfl⟩
    exact ⟨hb, by simp [ivlUp]; omega⟩

theorem isLinExt_shiftN_one_iff {J : Finset Ivl} {Q : List Ivl} :
    IsLinExt (shiftN 1 J) Q ↔ IsLinExt (J.filter fun a ↦ 1 < a.2) (Q.map ivlUp) := by
  classical
  unfold IsLinExt
  rw [filter_one_lt_eq_image, List.nodup_map_iff ivlUp_injective, List.pairwise_map]
  have hts : (Q.map ivlUp).toFinset = Q.toFinset.image ivlUp := by
    ext a; simp
  rw [hts, (Finset.image_injective ivlUp_injective).eq_iff]
  simp only [ssub_ivlUp_iff]

/-- The linear extensions of the part of `J` above length one, with word `w`, correspond to the
linear extensions of the shift of `J`, with the colors interchanged. -/
theorem card_filter_linExts_shiftN_one {J : Finset Ivl} (w : List Letter) :
    ((linExts (J.filter fun a ↦ 1 < a.2)).filter fun L ↦ parityWord L = w).card =
      ((linExts (shiftN 1 J)).filter fun L ↦ parityWord L = w.map Letter.swap).card := by
  classical
  have hlen : ∀ {Q : List Ivl}, IsLinExt (shiftN 1 J) Q → ∀ a ∈ Q, 1 ≤ a.2 := by
    intro Q hQ a ha
    have : a ∈ Q.toFinset := by simpa using ha
    rw [hQ.2.1, mem_shiftN] at this
    exact this.1
  have hlen' : ∀ {Q : List Ivl}, IsLinExt (J.filter fun a ↦ 1 < a.2) Q → ∀ a ∈ Q, 1 < a.2 := by
    intro Q hQ a ha
    have : a ∈ Q.toFinset := by simpa using ha
    rw [hQ.2.1, Finset.mem_filter] at this
    exact this.2
  apply Finset.card_nbij' (fun Q ↦ Q.map ivlDn) (fun Q ↦ Q.map ivlUp)
  · intro Q hQ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hQ ⊢
    obtain ⟨hQe, hQw⟩ := hQ
    have h1 : ∀ a ∈ Q, 1 ≤ a.2 := fun a ha ↦ by have := hlen' hQe a ha; omega
    have hmm : (Q.map ivlDn).map ivlUp = Q := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id Q]
      apply List.map_congr_left
      intro a ha
      exact ivlUp_ivlDn (h1 a ha)
    refine ⟨isLinExt_shiftN_one_iff.2 (by rw [hmm]; exact hQe), ?_⟩
    rw [parityWord_map_ivlDn h1, hQw]
  · intro Q hQ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hQ ⊢
    obtain ⟨hQe, hQw⟩ := hQ
    refine ⟨isLinExt_shiftN_one_iff.1 hQe, ?_⟩
    rw [parityWord_map_ivlUp, hQw, map_swap_swap]
  · intro Q hQ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hQ
    have h1 : ∀ a ∈ Q, 1 ≤ a.2 := fun a ha ↦ by have := hlen' hQ.1 a ha; omega
    beta_reduce
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Q]
    apply List.map_congr_left
    intro a ha
    exact ivlUp_ivlDn (h1 a ha)
  · intro Q hQ
    simp only [Finset.mem_coe, Finset.mem_filter, mem_linExts] at hQ
    beta_reduce
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Q]
    apply List.map_congr_left
    intro a ha
    exact ivlDn_ivlUp a


/-- Removing the first layer and shifting: the linear extensions of `J` whose word starts with the
full first layer. -/
theorem card_filter_linExts_layerOne_shift {J : Finset Ivl} (hJ : IsIvlIdeal J)
    (w : List Letter) :
    ((linExts J).filter fun L ↦
        parityWord L = List.replicate (layerOf J 1).card Letter.O ++ w).card =
      (layerOf J 1).card.factorial *
        ((linExts (shiftN 1 J)).filter fun L ↦ parityWord L = w.map Letter.swap).card := by
  rw [card_filter_linExts_layerOne hJ, card_filter_linExts_shiftN_one]

/-! ## The word of the full layers -/

/-- The word of the full layers of lengths `1, …, k`: layer `a` contributes `|A_a|` letters, `O`
for odd `a` and `E` for even `a`. -/
def layerWord (J : Finset Ivl) (k : ℕ) : List Letter :=
  (List.range k).flatMap fun a ↦
    List.replicate (layerOf J (a + 1)).card (if a % 2 = 0 then Letter.O else Letter.E)

theorem layerWord_succ (J : Finset Ivl) (k : ℕ) :
    layerWord J (k + 1) =
      List.replicate (layerOf J 1).card Letter.O ++ (layerWord (shiftN 1 J) k).map Letter.swap := by
  unfold layerWord
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro a _
  rw [List.map_replicate, card_layerOf_shiftN (by omega)]
  have : (a + 1 + 1) = (a + 1) + 1 := rfl
  by_cases h : a % 2 = 0
  · have h' : (a + 1) % 2 ≠ 0 := by omega
    simp [h, h', Letter.swap]
  · have h' : (a + 1) % 2 = 0 := by omega
    simp [h, h', Letter.swap]

theorem shiftN_zero {J : Finset Ivl} (hJ : IsIvlIdeal J) : shiftN 0 J = J := by
  ext a
  rw [mem_shiftN]
  simp only [add_zero, Prod.mk.eta]
  constructor
  · exact fun h ↦ h.2
  · exact fun h ↦ ⟨hJ.2 a h, h⟩

/-- The linear extensions of an ideal whose word begins with the full layers `1, …, k`, with
tail word `w`, number `∏ |A_a|!` times the linear extensions of the `k`-shift with the word
`σ_k w`. -/
theorem card_filter_linExts_layerWord {J : Finset Ivl} (hJ : IsIvlIdeal J) (k : ℕ)
    (w : List Letter) :
    ((linExts J).filter fun L ↦ parityWord L = layerWord J k ++ w).card =
      (∏ a ∈ range k, (layerOf J (a + 1)).card.factorial) *
        ((linExts (shiftN k J)).filter fun L ↦ parityWord L = sigmaWord k w).card := by
  induction k generalizing J w with
  | zero => simp [layerWord, shiftN_zero hJ, sigmaWord]
  | succ k ih =>
    have hK := hJ.shiftN 1
    rw [layerWord_succ, List.append_assoc,
      card_filter_linExts_layerOne_shift hJ, List.map_append, map_swap_swap]
    have := ih hK (w.map Letter.swap)
    have hprod : ∏ a ∈ range k, (layerOf (shiftN 1 J) (a + 1)).card.factorial =
        ∏ a ∈ range k, (layerOf J (a + 1 + 1)).card.factorial :=
      Finset.prod_congr rfl fun a _ ↦ by rw [card_layerOf_shiftN (by omega)]
    rw [this, hprod, shiftN_shiftN, Nat.add_comm 1 k, sigmaWord_succ, Finset.prod_range_succ',
      zero_add]
    ring


/-! ## Existence of linear extensions and of their words -/

/-- Every finite set of intervals has a linear extension: list it by increasing length. -/
theorem exists_mem_linExts (J : Finset Ivl) : ∃ L, L ∈ linExts J :=
  (exists_isLinExt J).imp fun _ h ↦ mem_linExts.2 h

theorem sigmaWord_sigmaWord (k : ℕ) (w : List Letter) : sigmaWord k (sigmaWord k w) = w := by
  unfold sigmaWord
  split_ifs <;> simp [Function.comp_def, Letter.swap_swap]


/-! ## The greedy blocks -/

/-- The color of the layer of length `j`: `O` for odd `j`, `E` for even `j`. -/
def layerColor (j : ℕ) : Letter := if j % 2 = 1 then Letter.O else Letter.E

theorem layerWord_succ_right (J : Finset Ivl) (k : ℕ) :
    layerWord J (k + 1) =
      layerWord J k ++ List.replicate (layerOf J (k + 1)).card (layerColor (k + 1)) := by
  unfold layerWord
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  congr 2
  unfold layerColor
  by_cases h : k % 2 = 0
  · have : (k + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (k + 1) % 2 ≠ 1 := by omega
    simp [h, this]

theorem sigmaWord_append (k : ℕ) (u v : List Letter) :
    sigmaWord k (u ++ v) = sigmaWord k u ++ sigmaWord k v := by
  unfold sigmaWord
  split_ifs <;> simp

theorem sigmaWord_replicate_layerColor (k m : ℕ) :
    sigmaWord k (List.replicate m (layerColor (k + 1))) = List.replicate m Letter.O := by
  unfold sigmaWord layerColor
  by_cases h : k % 2 = 1
  · have : (k + 1) % 2 ≠ 1 := by omega
    simp [h, this, Letter.swap]
  · have : (k + 1) % 2 = 1 := by omega
    simp [h, this]

/-- Some linear extension has a word beginning with the full layers `1, …, k`. -/
theorem exists_prefix_layerWord {J : Finset Ivl} (hJ : IsIvlIdeal J) (k : ℕ) :
    ∃ w, ∃ L ∈ linExts J, parityWord L = layerWord J k ++ w := by
  classical
  obtain ⟨L'', hL''⟩ := exists_mem_linExts (shiftN k J)
  have hcount := card_filter_linExts_layerWord hJ k (sigmaWord k (parityWord L''))
  rw [sigmaWord_sigmaWord] at hcount
  have hpos : 0 < ((linExts J).filter fun L ↦
      parityWord L = layerWord J k ++ sigmaWord k (parityWord L'')).card := by
    rw [hcount]
    refine Nat.mul_pos (Finset.prod_pos fun a _ ↦ Nat.factorial_pos _) ?_
    exact Finset.card_pos.2 ⟨L'', Finset.mem_filter.2 ⟨hL'', rfl⟩⟩
  obtain ⟨L, hL⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter] at hL
  exact ⟨_, L, hL⟩

/-- Maximality of the greedy block: after the full layers `1, …, k`, a run of `m` letters of the
color of layer `k + 1` that begins a word of a linear extension has `m ≤ |A_{k+1}|`. -/
theorem le_card_layer_of_prefix {J : Finset Ivl} (hJ : IsIvlIdeal J) (k m : ℕ) (w : List Letter)
    {L : List Ivl} (hL : L ∈ linExts J)
    (hw : parityWord L = layerWord J k ++ (List.replicate m (layerColor (k + 1)) ++ w)) :
    m ≤ (layerOf J (k + 1)).card := by
  classical
  have hK := hJ.shiftN k
  have hne : ((linExts J).filter fun L ↦ parityWord L =
      layerWord J k ++ (List.replicate m (layerColor (k + 1)) ++ w)).Nonempty :=
    ⟨L, Finset.mem_filter.2 ⟨hL, hw⟩⟩
  have hcount := card_filter_linExts_layerWord hJ k (List.replicate m (layerColor (k + 1)) ++ w)
  have hpos : 0 < ((linExts (shiftN k J)).filter fun L' ↦
      parityWord L' = sigmaWord k (List.replicate m (layerColor (k + 1)) ++ w)).card := by
    have h1 := Finset.card_pos.2 hne
    rw [hcount] at h1
    exact Nat.pos_of_mul_pos_left h1
  obtain ⟨L', hL'⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter, sigmaWord_append, sigmaWord_replicate_layerColor] at hL'
  obtain ⟨hL'm, hL'w⟩ := hL'
  have hL'e := mem_linExts.1 hL'm
  have h1 := take_O_length_one hK hL'e hL'w
  have hlen : m ≤ L'.length := by
    have := congrArg List.length hL'w
    simp [length_parityWord] at this
    omega
  have hnd : (L'.take m).Nodup := hL'e.1.sublist (List.take_sublist _ _)
  have hsub : (L'.take m).toFinset ⊆ layerOf (shiftN k J) 1 := by
    intro a ha
    have haL : a ∈ L'.take m := by simpa using ha
    have : a ∈ L'.toFinset := by simpa using List.mem_of_mem_take haL
    rw [hL'e.2.1] at this
    exact mem_layerOf.2 ⟨this, h1 a haL⟩
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_take,
    card_layerOf_shiftN (by omega : 0 < 1), Nat.add_comm 1 k] at this
  omega

end SkewParityWord
