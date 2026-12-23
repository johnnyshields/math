/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers
import SkewParityWord.Layers.Paths
import SkewParityWord.Layers.LastBlock

/-!
# Run sizes: the opposite block after a partial layer

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), `eq:runs`: after exhausting lengths below `j`, take `k ≤ |A_j|` moves of the
current color; the available opposite moves are the edges of the graph on `A_j` whose two
children were chosen, and the maximum next block is `k - min{t : l_1 + ⋯ + l_t ≥ k}`.

This module proves the statement about linear extensions of an ideal whose first layer is
the vertex set and whose second layer is the edge set; `SkewParityWord.Layers.Paths` holds the
combinatorics of induced edges.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-- The starts of the intervals of length `j` in `K`. -/
def starts (K : Finset Ivl) (j : ℕ) : Finset ℕ := (layerOf K j).image Prod.fst

theorem mem_starts {K : Finset Ivl} {j i : ℕ} : i ∈ starts K j ↔ (i, j) ∈ K := by
  unfold starts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_layerOf] at ha
    have : a = (a.1, j) := Prod.ext rfl ha.2
    rw [this] at ha
    exact ha.1
  · intro h
    exact ⟨(i, j), mem_layerOf.2 ⟨h, rfl⟩, rfl⟩

/-- Concatenation of linear extensions of two disjoint sets, no element of the second strictly
below an element of the first. -/
theorem isLinExt_append {V V1 V2 : Finset Ivl} {P Q : List Ivl} (h1 : IsLinExt V1 P)
    (h2 : IsLinExt V2 Q) (hd : Disjoint V1 V2) (hU : V1 ∪ V2 = V)
    (hc : ∀ a ∈ V1, ∀ b ∈ V2, ¬ Ivl.ssub b a) : IsLinExt V (P ++ Q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h1.1, h2.1, fun a ha b hb hab ↦ ?_⟩
    have ha' : a ∈ V1 := by rw [← h1.2.1]; simpa using ha
    have hb' : b ∈ V2 := by rw [← h2.2.1]; simpa using hb
    exact Finset.disjoint_left.1 hd ha' (hab ▸ hb')
  · rw [List.toFinset_append, h1.2.1, h2.2.1, hU]
  · rw [List.pairwise_append]
    refine ⟨h1.2.2, h2.2.2, fun a ha b hb ↦ ?_⟩
    have ha' : a ∈ V1 := by rw [← h1.2.1]; simpa using ha
    have hb' : b ∈ V2 := by rw [← h2.2.1]; simpa using hb
    exact hc a ha' b hb'

/-- A permutation of a set of intervals of one length is a linear extension of it. -/
theorem isLinExt_of_uniform {S : Finset Ivl} {P : List Ivl} (hP : P ∈ permsOf S) {l : ℕ}
    (hl : ∀ a ∈ S, a.2 = l) : IsLinExt S P := by
  rw [mem_permsOf] at hP
  refine ⟨hP.1, hP.2, List.pairwise_of_forall_mem_list fun a ha b hb hs ↦ ?_⟩
  have h1 : a ∈ S := by rw [← hP.2]; simpa using ha
  have h2 : b ∈ S := by rw [← hP.2]; simpa using hb
  have := Ivl.ssub_length_lt hs
  rw [hl a h1, hl b h2] at this
  omega

theorem parityWord_eq_replicate_E {P : List Ivl} (h : ∀ a ∈ P, a.2 = 2) :
    parityWord P = List.replicate P.length Letter.E := by
  rw [List.eq_replicate_iff]
  refine ⟨length_parityWord P, ?_⟩
  intro b hb
  simp only [parityWord, List.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  simp [h a ha]

theorem exists_mem_permsOf (S : Finset Ivl) : ∃ P, P ∈ permsOf S := by
  classical
  exact ⟨S.toList, mem_permsOf.2 ⟨Finset.nodup_toList S, by simp⟩⟩

/-- The blocks `O^k E^m` are possible exactly when `k` vertices of the first layer induce at
least `m` edges: an even interval of length `2` needs both of its length-one children chosen. -/
theorem exists_linExt_blocks_of_edges {K : Finset Ivl} (hK : IsIvlIdeal K) {k m : ℕ}
    {S : Finset ℕ} (hS : S ⊆ starts K 1) (hSc : S.card = k)
    (hm : m ≤ Paths.edgesIn (starts K 2) S) :
    ∃ (w : List Letter) (L : List Ivl), L ∈ linExts K ∧
      parityWord L = List.replicate k Letter.O ++ (List.replicate m Letter.E ++ w) := by
  classical
  set E0 := (starts K 2).filter fun i ↦ i ∈ S ∧ i + 1 ∈ S with hE0
  obtain ⟨B, hBsub, hBc⟩ := Finset.exists_subset_card_eq (show m ≤ E0.card from hm)
  set S' := S.image fun i ↦ ((i, 1) : Ivl) with hS'
  set B' := B.image fun i ↦ ((i, 2) : Ivl) with hB'
  have hinj1 : Function.Injective fun i : ℕ ↦ ((i, 1) : Ivl) := fun a b h ↦ by
    simpa using congrArg Prod.fst h
  have hinj2 : Function.Injective fun i : ℕ ↦ ((i, 2) : Ivl) := fun a b h ↦ by
    simpa using congrArg Prod.fst h
  have hS'K : S' ⊆ K := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact mem_starts.1 (hS hi)
  have hB'K : B' ⊆ K := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    have := (Finset.mem_filter.1 (hBsub hi)).1
    exact mem_starts.1 this
  have hS'1 : ∀ a ∈ S', a.2 = 1 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    rfl
  have hB'2 : ∀ a ∈ B', a.2 = 2 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ha
    rfl
  have hS'card : S'.card = k := by rw [hS', Finset.card_image_of_injective _ hinj1, hSc]
  have hB'card : B'.card = m := by rw [hB', Finset.card_image_of_injective _ hinj2, hBc]
  obtain ⟨P1, hP1⟩ := exists_mem_permsOf S'
  obtain ⟨P2, hP2⟩ := exists_mem_permsOf B'
  obtain ⟨L'', hL''⟩ := exists_mem_linExts (K \ (S' ∪ B'))
  have hd12 : Disjoint S' B' := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have := hS'1 a ha
    have := hB'2 a hb
    omega
  have hL1 : IsLinExt S' P1 := isLinExt_of_uniform hP1 hS'1
  have hL2 : IsLinExt B' P2 := isLinExt_of_uniform hP2 hB'2
  have hL12 : IsLinExt (S' ∪ B') (P1 ++ P2) := by
    refine isLinExt_append hL1 hL2 hd12 rfl fun a ha b hb hab ↦ ?_
    have := Ivl.ssub_length_lt hab
    rw [hS'1 a ha, hB'2 b hb] at this
    omega
  have hL : IsLinExt K ((P1 ++ P2) ++ L'') := by
    refine isLinExt_append hL12 (mem_linExts.1 hL'') Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset (Finset.union_subset hS'K hB'K)) fun a ha b hb hab ↦ ?_
    rw [Finset.mem_sdiff] at hb
    have hbK := hb.1
    have hb1 := hK.2 b hbK
    have hlt := Ivl.ssub_length_lt hab
    rcases Finset.mem_union.1 ha with ha | ha
    · rw [hS'1 a ha] at hlt
      omega
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hiW, hiS, hiS1⟩ := Finset.mem_filter.1 (hBsub hi)
      have hb2 : b.2 = 1 := by simp only at hlt; omega
      obtain ⟨⟨hsub1, hsub2⟩, -⟩ := hab
      simp only at hsub1 hsub2
      apply hb.2
      by_cases hb1' : b.1 = i
      · apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨i, hiS, Prod.ext hb1'.symm hb2.symm⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨i + 1, hiS1, Prod.ext (by simp only; omega) hb2.symm⟩
  have hP1m : ∀ a ∈ P1, a ∈ S' := fun a ha ↦ by
    have : a ∈ P1.toFinset := by simpa using ha
    rwa [(mem_permsOf.1 hP1).2] at this
  have hP2m : ∀ a ∈ P2, a ∈ B' := fun a ha ↦ by
    have : a ∈ P2.toFinset := by simpa using ha
    rwa [(mem_permsOf.1 hP2).2] at this
  refine ⟨parityWord L'', P1 ++ P2 ++ L'', mem_linExts.2 hL, ?_⟩
  rw [parityWord_append, parityWord_append,
    parityWord_eq_replicate_O fun a ha ↦ hS'1 a (hP1m a ha),
    parityWord_eq_replicate_E fun a ha ↦ hB'2 a (hP2m a ha),
    length_of_mem_permsOf hP1, length_of_mem_permsOf hP2, hS'card, hB'card, List.append_assoc]


theorem even_of_mid {L : List Ivl} {k m : ℕ} {w : List Letter}
    (hw : parityWord L = List.replicate k Letter.O ++ (List.replicate m Letter.E ++ w)) {p : ℕ}
    (hp : p < L.length) (h1 : k ≤ p) (h2 : p < k + m) : (L[p]'hp).2 % 2 = 0 := by
  have hlen : p < (parityWord L).length := by simpa [length_parityWord] using hp
  have h := List.getElem_of_eq hw hlen
  rw [List.getElem_append_right (by simpa using h1),
    List.getElem_append_left (by simpa using (by omega : p - k < m)), List.getElem_replicate] at h
  simp only [parityWord, List.getElem_map] at h
  by_contra hne
  have : (L[p]'hp).2 % 2 = 1 := by omega
  simp [this] at h

/-- Conversely, if a linear extension has a word beginning `O^k E^m`, then the first `k` elements
are `k` vertices of the first layer inducing at least `m` edges. -/
theorem edges_of_linExt_blocks {K : Finset Ivl} (hK : IsIvlIdeal K) {k m : ℕ} {w : List Letter}
    {L : List Ivl} (hL : L ∈ linExts K)
    (hw : parityWord L = List.replicate k Letter.O ++ (List.replicate m Letter.E ++ w)) :
    ∃ S ⊆ starts K 1, S.card = k ∧ m ≤ Paths.edgesIn (starts K 2) S := by
  classical
  have hLe := mem_linExts.1 hL
  have hlen : L.length = k + (m + w.length) := by
    have := congrArg List.length hw
    simpa [length_parityWord] using this
  have h1 := take_O_length_one hK hLe hw
  set S' := (L.take k).toFinset with hS'
  have hnd : L.Nodup := hLe.1
  have hS'K : ∀ a ∈ S', a ∈ K := fun a ha ↦ by
    have h0 : a ∈ L.take k := List.mem_toFinset.1 ha
    have : a ∈ L.toFinset := List.mem_toFinset.2 (List.mem_of_mem_take h0)
    rwa [hLe.2.1] at this
  -- an odd interval strictly below the `p`-th element, `k ≤ p < k + m`, is among the first `k`
  have before_mid : ∀ (p : ℕ) (hp : p < L.length), k ≤ p → p < k + m → ∀ z ∈ K,
      Ivl.ssub z (L[p]'hp) → z.2 % 2 = 1 → z ∈ L.take k := by
    intro p hp hp1 hp2 z hz hss hodd
    have hzL : z ∈ L := by
      have : z ∈ L.toFinset := by rw [hLe.2.1]; exact hz
      simpa using this
    obtain ⟨q, hq, hqz⟩ := List.mem_iff_getElem.1 hzL
    have hqp : q < p := lt_of_ssub hLe hq hp (by rw [hqz]; exact hss)
    by_cases hqk : q < k
    · rw [← hqz]
      exact List.mem_iff_getElem.2 ⟨q, by simpa [List.length_take] using ⟨hqk, hq⟩, by
        rw [List.getElem_take]⟩
    · exfalso
      have := even_of_mid hw hq (by omega) (by omega)
      rw [hqz] at this
      omega
  have claim : ∀ (p : ℕ) (hp : p < L.length), k ≤ p → p < k + m →
      (L[p]'hp).2 = 2 ∧ ((L[p]'hp).1, 1) ∈ S' ∧ ((L[p]'hp).1 + 1, 1) ∈ S' := by
    intro p hp hp1 hp2
    set x := L[p]'hp with hx
    have hxK : x ∈ K := by
      have : x ∈ L.toFinset := List.mem_toFinset.2 (List.getElem_mem hp)
      rwa [hLe.2.1] at this
    have hx0 := hK.2 x hxK
    have hxe : x.2 % 2 = 0 := even_of_mid hw hp hp1 hp2
    have hx2 : x.2 = 2 := by
      by_contra hne
      have h3 : 3 ≤ x.2 := by omega
      have hz : ((x.1, 3) : Ivl) ∈ K := hK.mem_of_le hxK (by omega) h3
      have hss : Ivl.ssub ((x.1, 3) : Ivl) x := ⟨⟨le_rfl, by simp only; omega⟩, fun h ↦ by
        have := congrArg Prod.snd h
        simp only at this
        omega⟩
      have := before_mid p hp hp1 hp2 _ hz hss (by simp)
      have := h1 _ this
      simp at this
    refine ⟨hx2, ?_, ?_⟩
    · have hz : ((x.1, 1) : Ivl) ∈ K := hK.mem_of_le hxK (by omega) (by omega)
      have hss : Ivl.ssub ((x.1, 1) : Ivl) x := ⟨⟨le_rfl, by simp only; omega⟩, fun h ↦ by
        have := congrArg Prod.snd h
        simp only at this
        omega⟩
      have := before_mid p hp hp1 hp2 _ hz hss (by simp)
      simpa [hS'] using this
    · have hz : ((x.1 + 1, 1) : Ivl) ∈ K := hK.1 x hxK _ (by simp) ⟨by simp, by simp only; omega⟩
      have hss : Ivl.ssub ((x.1 + 1, 1) : Ivl) x := ⟨⟨by simp, by simp only; omega⟩, fun h ↦ by
        have := congrArg Prod.snd h
        simp only at this
        omega⟩
      have := before_mid p hp hp1 hp2 _ hz hss (by simp)
      simpa [hS'] using this
  have hS'1 : ∀ a ∈ S', a.2 = 1 := fun a ha ↦ h1 a (List.mem_toFinset.1 ha)
  set S := S'.image Prod.fst with hS
  have hS'sub : S ⊆ starts K 1 := by
    intro i hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
    have : a = (a.1, 1) := Prod.ext rfl (hS'1 a ha)
    rw [mem_starts, ← this]
    exact hS'K a ha
  have hS'card : S'.card = k := by
    rw [hS', List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have hScard : S.card = k := by
    rw [hS, Finset.card_image_of_injOn, hS'card]
    intro a ha b hb hab
    exact Prod.ext hab (by rw [hS'1 a ha, hS'1 b hb])
  refine ⟨S, hS'sub, hScard, ?_⟩
  set Bl := (L.drop k).take m with hBl
  have hBlnd : Bl.Nodup := hnd.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hBllen : Bl.length = m := by
    simp only [hBl, List.length_take, List.length_drop]
    omega
  have hmem : ∀ x ∈ Bl, x.2 = 2 ∧ (x.1, 1) ∈ S' ∧ (x.1 + 1, 1) ∈ S' ∧ x ∈ K := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j < m := by
      rw [hBllen] at hj
      exact hj
    have hjL : k + j < L.length := by omega
    simp only [hBl, List.getElem_take, List.getElem_drop]
    obtain ⟨h2, h3, h4⟩ := claim (k + j) hjL (by omega) (by omega)
    refine ⟨h2, h3, h4, ?_⟩
    have : L[k + j]'hjL ∈ L.toFinset := List.mem_toFinset.2 (List.getElem_mem hjL)
    rwa [hLe.2.1] at this
  set B := Bl.toFinset.image Prod.fst with hB
  have hBsub : B ⊆ (starts K 2).filter fun i ↦ i ∈ S ∧ i + 1 ∈ S := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    have hx' := hmem x (List.mem_toFinset.1 hx)
    refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
    · rw [mem_starts]
      have : x = (x.1, 2) := Prod.ext rfl hx'.1
      rw [← this]
      exact hx'.2.2.2
    · exact Finset.mem_image.2 ⟨_, hx'.2.1, rfl⟩
    · exact Finset.mem_image.2 ⟨_, hx'.2.2.1, rfl⟩
  have hBcard : B.card = m := by
    rw [hB, Finset.card_image_of_injOn, List.toFinset_card_of_nodup hBlnd, hBllen]
    intro a ha b hb hab
    have h2a := (hmem a (List.mem_toFinset.1 ha)).1
    have h2b := (hmem b (List.mem_toFinset.1 hb)).1
    exact Prod.ext hab (by rw [h2a, h2b])
  unfold Paths.edgesIn
  calc m = B.card := hBcard.symm
    _ ≤ _ := Finset.card_le_card hBsub


/-! ## The statement for a flag pair -/

variable {N r : ℕ}

theorem sigmaWord_replicate_layerColor_succ (i m : ℕ) :
    sigmaWord i (List.replicate m (layerColor (i + 2))) = List.replicate m Letter.E := by
  unfold sigmaWord layerColor
  by_cases h : i % 2 = 1
  · have : (i + 2) % 2 = 1 := by omega
    simp [h, this, Letter.swap]
  · have : (i + 2) % 2 ≠ 1 := by omega
    simp [h]

theorem starts_shiftN_ideal_one (F : FlagPair N r) (i : ℕ) :
    starts (shiftN i F.ideal) 1 = F.layerStarts (i + 1) := by
  ext x
  rw [mem_starts, mem_shiftN, FlagPair.mem_ideal]
  simp only [FlagPair.layerStarts, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, -, h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem starts_shiftN_ideal_two (F : FlagPair N r) (i : ℕ) :
    starts (shiftN i F.ideal) 2 = F.layerStarts (i + 2) := by
  ext x
  rw [mem_starts, mem_shiftN, FlagPair.mem_ideal]
  simp only [FlagPair.layerStarts, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, -, h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The edges join consecutive starts of the layer `A_{i+1}`: `A_{i+2} ⊆ A_{i+1}` and
`x + 1 ∈ A_{i+1}` for `x ∈ A_{i+2}`. -/
theorem FlagPair.layerStarts_edges (F : FlagPair N r) (i x : ℕ) (hx : x ∈ F.layerStarts (i + 2)) :
    x ∈ F.layerStarts (i + 1) ∧ x + 1 ∈ F.layerStarts (i + 1) := by
  simp only [FlagPair.layerStarts, Finset.mem_filter, Finset.mem_range] at hx ⊢
  have := F.disp_le_succ (i := x)
  refine ⟨⟨hx.1, by omega⟩, ?_⟩
  by_cases hxN : x < N
  · have := F.disp_le_succ hxN
    exact ⟨by omega, by omega⟩
  · have := F.disp_last_le
    have hxeq : x = N := by omega
    subst hxeq
    omega

/-- `eq:runs`, the blocks: after the full layers `1, …, i`, the word `O^k E^m`-type prefix
(`k` letters of the color of layer `i + 1`, then `m` of the opposite color) begins the word of a
complete history exactly when some `k` vertices of `A_{i+1}` induce at least `m` edges of the
graph on `A_{i+1}` with an edge `x — (x + 1)` for each `x ∈ A_{i+2}`. -/
theorem FlagPair.blocks_iff (F : FlagPair N r) (i k m : ℕ) :
    (∃ w : List Letter, F.C (F.gamma i ++ List.replicate k (layerColor (i + 1)) ++
        List.replicate m (layerColor (i + 2)) ++ w) ≠ 0) ↔
      ∃ S ⊆ F.layerStarts (i + 1), S.card = k ∧
        m ≤ Paths.edgesIn (F.layerStarts (i + 2)) S := by
  classical
  have hK := F.ideal_isIvlIdeal.shiftN i
  have key : ∀ w : List Letter, F.C (F.gamma i ++ List.replicate k (layerColor (i + 1)) ++
        List.replicate m (layerColor (i + 2)) ++ w) =
      (∏ a ∈ Finset.range i, (layerOf F.ideal (a + 1)).card.factorial) *
        ((linExts (shiftN i F.ideal)).filter fun L ↦ parityWord L =
          List.replicate k Letter.O ++ (List.replicate m Letter.E ++ sigmaWord i w)).card := by
    intro w
    rw [F.C_eq_card_linExts, F.gamma_eq_layerWord, List.append_assoc, List.append_assoc,
      ← List.append_assoc (List.replicate k _)]
    rw [card_filter_linExts_layerWord F.ideal_isIvlIdeal i, sigmaWord_append, sigmaWord_append,
      sigmaWord_replicate_layerColor, sigmaWord_replicate_layerColor_succ]
    simp only [List.append_assoc]
  have hpos : 0 < ∏ a ∈ Finset.range i, (layerOf F.ideal (a + 1)).card.factorial :=
    Finset.prod_pos fun a _ ↦ Nat.factorial_pos _
  rw [← starts_shiftN_ideal_one F i, ← starts_shiftN_ideal_two F i]
  constructor
  · rintro ⟨w, hw⟩
    rw [key] at hw
    have hne : 0 < ((linExts (shiftN i F.ideal)).filter fun L ↦ parityWord L =
        List.replicate k Letter.O ++ (List.replicate m Letter.E ++ sigmaWord i w)).card := by
      rcases Nat.eq_zero_or_pos (((linExts (shiftN i F.ideal)).filter fun L ↦ parityWord L =
        List.replicate k Letter.O ++ (List.replicate m Letter.E ++ sigmaWord i w)).card) with h | h
      · rw [h, mul_zero] at hw
        exact absurd rfl hw
      · exact h
    obtain ⟨L, hL⟩ := Finset.card_pos.1 hne
    rw [Finset.mem_filter] at hL
    exact edges_of_linExt_blocks hK hL.1 hL.2
  · rintro ⟨S, hS, hSc, hm⟩
    obtain ⟨w, L, hL, hLw⟩ := exists_linExt_blocks_of_edges hK hS hSc hm
    refine ⟨sigmaWord i w, ?_⟩
    rw [key, sigmaWord_sigmaWord]
    refine Nat.pos_iff_ne_zero.1 (Nat.mul_pos hpos (Finset.card_pos.2 ⟨L, ?_⟩))
    exact Finset.mem_filter.2 ⟨hL, hLw⟩


/-- The sizes `l_1 ≥ ⋯ ≥ l_s` of the path components of the graph on `A_{i+1}` with an edge
`x — (x + 1)` for each `x ∈ A_{i+2}`, in decreasing order. -/
noncomputable def FlagPair.pathSizes (F : FlagPair N r) (i : ℕ) : List ℕ :=
  Paths.runSizes (F.layerStarts (i + 1)) (F.layerStarts (i + 2))

/-- The maximum next block: the largest `m` such that `k` letters of the color of layer `i + 1`
followed by `m` of the opposite color begin the word of a complete history, after the full layers
`1, …, i`. -/
noncomputable def FlagPair.maxBlock (F : FlagPair N r) (i k : ℕ) : ℕ :=
  sSup {m | ∃ w : List Letter, F.C (F.gamma i ++ List.replicate k (layerColor (i + 1)) ++
    List.replicate m (layerColor (i + 2)) ++ w) ≠ 0}

/-- `eq:runs`: for `k ≤ |A_{i+1}|`, the maximum next block is `k - min{t : l_1 + ⋯ + l_t ≥ k}`. -/
theorem FlagPair.isGreatest_maxBlock (F : FlagPair N r) (i k : ℕ)
    (hk : k ≤ (F.layerStarts (i + 1)).card) :
    IsGreatest {m | ∃ w : List Letter, F.C (F.gamma i ++ List.replicate k (layerColor (i + 1)) ++
        List.replicate m (layerColor (i + 2)) ++ w) ≠ 0}
      (k - Paths.tau (F.layerStarts (i + 1)) (F.layerStarts (i + 2)) k) := by
  classical
  have hW := F.layerStarts_edges i
  have hsup := Paths.sup_edgesIn_eq hW hk
  have hne : ((F.layerStarts (i + 1)).powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    exact hk
  refine ⟨?_, fun m hm ↦ ?_⟩
  · obtain ⟨S, hS, hSe⟩ := Finset.exists_mem_eq_sup _ hne
      (Paths.edgesIn (F.layerStarts (i + 2)))
    rw [Finset.mem_powersetCard] at hS
    refine (F.blocks_iff i k _).2 ⟨S, hS.1, hS.2, ?_⟩
    rw [hsup] at hSe
    exact hSe.le
  · obtain ⟨S, hS, hSc, hSm⟩ := (F.blocks_iff i k m).1 hm
    rw [← hsup]
    exact hSm.trans (Finset.le_sup (f := Paths.edgesIn (F.layerStarts (i + 2)))
      (Finset.mem_powersetCard.2 ⟨hS, hSc⟩))

theorem FlagPair.maxBlock_eq (F : FlagPair N r) (i k : ℕ)
    (hk : k ≤ (F.layerStarts (i + 1)).card) :
    F.maxBlock i k = k - Paths.tau (F.layerStarts (i + 1)) (F.layerStarts (i + 2)) k :=
  (F.isGreatest_maxBlock i k hk).csSup_eq

/-- Subtracting the maximum from `k` gives the step function `k ↦ min{t : l_1 + ⋯ + l_t ≥ k}`,
whose successive plateaus have widths `l_1, …, l_s`. -/
theorem FlagPair.plateau_widths (F : FlagPair N r) (i : ℕ) {t : ℕ} (ht1 : 1 ≤ t)
    (hts : t ≤ (F.pathSizes i).length) :
    (((Finset.Icc 1 (F.layerStarts (i + 1)).card).filter fun k ↦ k - F.maxBlock i k = t).card) =
      (F.pathSizes i).getD (t - 1) 0 := by
  have hts' : t ≤ (Paths.heads (F.layerStarts (i + 1)) (F.layerStarts (i + 2))).card := by
    have := Paths.length_runSizes (V := F.layerStarts (i + 1)) (W := F.layerStarts (i + 2))
    unfold FlagPair.pathSizes at hts
    omega
  unfold FlagPair.pathSizes
  rw [← Paths.card_plateau ht1 hts']
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  have hk' := (Finset.mem_Icc.1 hk).2
  rw [F.maxBlock_eq i k hk']
  have := Paths.tau_le_self (V := F.layerStarts (i + 1)) (W := F.layerStarts (i + 2)) hk'
  omega

/-- The step function `k ↦ k - maxBlock` determines the unordered path sizes: two flag pairs whose
layers `A_{i+1}` have the same size and the same maximum next blocks have the same path sizes. -/
theorem FlagPair.pathSizes_eq_of_maxBlock_eq {N' r' : ℕ} (F : FlagPair N r) (F' : FlagPair N' r')
    (i : ℕ) (hc : (F.layerStarts (i + 1)).card = (F'.layerStarts (i + 1)).card)
    (h : ∀ k ≤ (F.layerStarts (i + 1)).card, F.maxBlock i k = F'.maxBlock i k) :
    F.pathSizes i = F'.pathSizes i := by
  unfold FlagPair.pathSizes
  refine Paths.runSizes_eq_of_tau_eq hc fun k hk ↦ ?_
  have h1 := F.maxBlock_eq i k hk
  have h2 := F'.maxBlock_eq i k (hc ▸ hk)
  have h3 := Paths.tau_le_self (V := F.layerStarts (i + 1)) (W := F.layerStarts (i + 2)) hk
  have h4 := Paths.tau_le_self (V := F'.layerStarts (i + 1)) (W := F'.layerStarts (i + 2))
    (hc ▸ hk)
  have := h k hk
  omega

end SkewParityWord
