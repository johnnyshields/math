/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Induced edges in a disjoint union of paths

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the combinatorial content of `eq:runs`.  The graph is on a finite set `V` of
naturals, with an edge `i — (i + 1)` for each `i ∈ W`, where `W ⊆ V` and `i + 1 ∈ V` for
`i ∈ W`.  Its components are the maximal runs of consecutive vertices joined by edges, and
`k - min{t : l_1 + ⋯ + l_t ≥ k}` is the largest number of edges induced on `k` vertices, where
`l_1 ≥ ⋯ ≥ l_s` are the component sizes.

Sorry-free.
-/

namespace SkewParityWord

open Finset

namespace Paths

/-- The head of the run containing `x`: the first vertex of the maximal run of edges ending at
`x`. -/
def hd (W : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n ∈ W then hd W n else n + 1

theorem hd_succ_of_mem {W : Finset ℕ} {n : ℕ} (h : n ∈ W) : hd W (n + 1) = hd W n := by
  simp [hd, h]

theorem hd_eq_iff {W : Finset ℕ} {x h : ℕ} :
    hd W x = h ↔ h ≤ x ∧ (h = 0 ∨ h - 1 ∉ W) ∧ ∀ u, h ≤ u → u < x → u ∈ W := by
  induction x with
  | zero =>
    simp only [hd, Nat.le_zero, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    constructor
    · rintro rfl; exact ⟨rfl, Or.inl rfl⟩
    · rintro ⟨rfl, -⟩; rfl
  | succ n ih =>
    by_cases hn : n ∈ W
    · rw [hd_succ_of_mem hn, ih]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun u hu hu' ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hu' with h4 | h4
        · exact h3 u hu h4
        · exact h4 ▸ hn
      · rintro ⟨h1, h2, h3⟩
        have : h ≤ n := by
          by_contra hcon
          have : h = n + 1 := by omega
          subst this
          simp [hn] at h2
        exact ⟨this, h2, fun u hu hu' ↦ h3 u hu (by omega)⟩
    · have : hd W (n + 1) = n + 1 := by simp [hd, hn]
      rw [this]
      constructor
      · rintro rfl
        exact ⟨le_rfl, Or.inr (by simpa using hn), fun u hu hu' ↦ by omega⟩
      · rintro ⟨h1, h2, h3⟩
        by_contra hne
        have hle : h ≤ n := by omega
        exact hn (h3 n hle (by omega))

theorem hd_le (W : Finset ℕ) (x : ℕ) : hd W x ≤ x := (hd_eq_iff.1 rfl).1

theorem mem_of_hd_lt {W : Finset ℕ} {x u : ℕ} (hu1 : hd W x ≤ u) (hu2 : u < x) : u ∈ W :=
  (hd_eq_iff.1 rfl).2.2 u hu1 hu2

/-- `x` and `x - 1` lie in the same run when `x - 1` is an edge. -/
theorem hd_pred {W : Finset ℕ} {x : ℕ} (hx : 0 < x) (h : x - 1 ∈ W) : hd W (x - 1) = hd W x := by
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  exact (hd_succ_of_mem h).symm


variable (V W : Finset ℕ)

/-- The run with head `h`: the vertices whose run has first vertex `h`. -/
def cls (h : ℕ) : Finset ℕ := V.filter fun x ↦ hd W x = h

/-- The heads of the runs of vertices. -/
def heads : Finset ℕ := V.image (hd W)

/-- The size of the run with head `h`. -/
def csize (h : ℕ) : ℕ := (cls V W h).card

/-- The number of edges induced on `S`. -/
def edgesIn (S : Finset ℕ) : ℕ := (W.filter fun i ↦ i ∈ S ∧ i + 1 ∈ S).card

/-- The number of block starts of `S`: elements of `S` whose left neighbor is not joined to them
by an edge inside `S`. -/
def nStarts (S : Finset ℕ) : ℕ := (S.filter fun x ↦ ¬ (0 < x ∧ x - 1 ∈ W ∧ x - 1 ∈ S)).card

/-- The heads, listed by decreasing size of the run. -/
noncomputable def sortedHeads : List ℕ :=
  (heads V W).toList.mergeSort fun h h' ↦ decide (csize V W h' ≤ csize V W h)

/-- The sizes `l_1 ≥ ⋯ ≥ l_s` of the components, in decreasing order. -/
noncomputable def runSizes : List ℕ := (sortedHeads V W).map (csize V W)

/-- The partial sum `l_1 + ⋯ + l_t`. -/
noncomputable def prefSum (t : ℕ) : ℕ := ((runSizes V W).take t).sum

/-- `min {t : l_1 + ⋯ + l_t ≥ k}`. -/
noncomputable def tau (k : ℕ) : ℕ := sInf {t | k ≤ prefSum V W t}

variable {V W}

theorem edgesIn_add_nStarts (S : Finset ℕ) : edgesIn W S + nStarts W S = S.card := by
  classical
  unfold edgesIn nStarts
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ 0 < x ∧ x - 1 ∈ W ∧ x - 1 ∈ S)]
  congr 1
  symm
  apply Finset.card_nbij' (fun x ↦ x - 1) (fun i ↦ i + 1)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    refine ⟨hx.2.2.1, hx.2.2.2, ?_⟩
    have : x - 1 + 1 = x := by omega
    rw [this]
    exact hx.1
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter] at hi ⊢
    exact ⟨hi.2.2, by omega, by simpa using hi.1, by simpa using hi.2.1⟩
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx
    change x - 1 + 1 = x
    omega
  · intro i hi
    simp

theorem mem_cls {x h : ℕ} : x ∈ cls V W h ↔ x ∈ V ∧ hd W x = h := by
  simp [cls]

theorem mem_heads {h : ℕ} : h ∈ heads V W ↔ ∃ x ∈ V, hd W x = h := by
  simp [heads]

theorem card_eq_sum_csize : V.card = ∑ h ∈ heads V W, csize V W h := by
  have hf : ∀ x ∈ V, hd W x ∈ heads V W := fun x hx ↦ Finset.mem_image_of_mem _ hx
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rfl

theorem csize_pos {h : ℕ} (hh : h ∈ heads V W) : 0 < csize V W h := by
  obtain ⟨x, hx, rfl⟩ := mem_heads.1 hh
  exact Finset.card_pos.2 ⟨x, mem_cls.2 ⟨hx, rfl⟩⟩

theorem sortedHeads_perm : (sortedHeads V W).Perm (heads V W).toList :=
  List.mergeSort_perm _ _

theorem sortedHeads_nodup : (sortedHeads V W).Nodup :=
  sortedHeads_perm.nodup_iff.2 (Finset.nodup_toList _)

theorem toFinset_sortedHeads : (sortedHeads V W).toFinset = heads V W := by
  ext h
  simp [sortedHeads_perm.mem_iff]

theorem sortedHeads_pairwise :
    (sortedHeads V W).Pairwise fun h h' ↦ csize V W h' ≤ csize V W h := by
  have : (sortedHeads V W).Pairwise fun h h' ↦ decide (csize V W h' ≤ csize V W h) = true :=
    List.pairwise_mergeSort (fun a b c h1 h2 ↦ by simp at *; omega)
      (fun a b ↦ by simp; omega) _
  exact this.imp fun h ↦ by simpa using h

theorem sum_runSizes : (runSizes V W).sum = V.card := by
  unfold runSizes
  rw [card_eq_sum_csize, ← toFinset_sortedHeads, List.sum_toFinset _ sortedHeads_nodup]

theorem length_runSizes : (runSizes V W).length = (heads V W).card := by
  unfold runSizes
  rw [List.length_map, ← toFinset_sortedHeads, List.toFinset_card_of_nodup sortedHeads_nodup]


theorem card_image_hd_le_nStarts (S : Finset ℕ) : (S.image (hd W)).card ≤ nStarts W S := by
  classical
  have hsub : S.image (hd W) ⊆
      (S.filter fun x ↦ ¬ (0 < x ∧ x - 1 ∈ W ∧ x - 1 ∈ S)).image (hd W) := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hh
    have hne : (S.filter fun y ↦ hd W y = hd W x).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
    set s := (S.filter fun y ↦ hd W y = hd W x).min' hne with hs
    have hsmem := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at hsmem
    refine Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hsmem.1, fun hcon ↦ ?_⟩, hsmem.2⟩
    obtain ⟨h0, h1, h2⟩ := hcon
    have : s - 1 ∈ S.filter fun y ↦ hd W y = hd W x := by
      refine Finset.mem_filter.2 ⟨h2, ?_⟩
      rw [hd_pred h0 h1]
      exact hsmem.2
    have := Finset.min'_le _ _ this
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem card_le_sum_csize {S : Finset ℕ} (hS : S ⊆ V) :
    S.card ≤ ∑ h ∈ S.image (hd W), csize V W h := by
  classical
  have : S ⊆ (S.image (hd W)).biUnion (cls V W) := by
    intro x hx
    exact Finset.mem_biUnion.2 ⟨hd W x, Finset.mem_image_of_mem _ hx, mem_cls.2 ⟨hS hx, rfl⟩⟩
  exact (Finset.card_le_card this).trans Finset.card_biUnion_le

theorem sum_take_succ_le (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) (c : ℕ) :
    (l.take (c + 1)).sum ≤ M + (l.take c).sum := by
  by_cases h : c < l.length
  · rw [List.sum_take_succ _ _ h]
    have := hM l[c] (List.getElem_mem h)
    omega
  · have : l.take (c + 1) = l.take c := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [this]
    omega

/-- The sum of `key` over any subset `T` of a list sorted by decreasing `key` is at most the sum
of the first `|T|` entries. -/
theorem sum_le_prefix_aux (key : ℕ → ℕ) (l : List ℕ) (hnd : l.Nodup)
    (hpw : l.Pairwise (fun a b ↦ key b ≤ key a)) (T : Finset ℕ) (hT : T ⊆ l.toFinset) :
    ∑ h ∈ T, key h ≤ ((l.map key).take T.card).sum := by
  classical
  induction l generalizing T with
  | nil =>
    have : T = ∅ := Finset.subset_empty.1 (by simpa using hT)
    simp [this]
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    by_cases ha : a ∈ T
    · have hT' : T.erase a ⊆ l.toFinset := by
        intro x hx
        have hx1 := Finset.mem_erase.1 hx
        have := hT hx1.2
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h hx1.1
        · exact h
      have h1 := ih hnd.2 hpw.2 (T.erase a) hT'
      have hc : T.card = (T.erase a).card + 1 := by
        rw [Finset.card_erase_of_mem ha]
        have := Finset.card_pos.2 ⟨a, ha⟩
        omega
      rw [← Finset.add_sum_erase T key ha, hc]
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
      omega
    · have hT' : T ⊆ l.toFinset := by
        intro x hx
        have := hT hx
        simp only [List.toFinset_cons, Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd (h ▸ hx) ha
        · exact h
      have h1 := ih hnd.2 hpw.2 T hT'
      rcases Nat.eq_zero_or_pos T.card with h0 | hpos
      · rw [Finset.card_eq_zero.1 h0]
        simp
      · obtain ⟨c, hc⟩ : ∃ c, T.card = c + 1 := ⟨T.card - 1, by omega⟩
        rw [hc] at h1 ⊢
        have h2 := sum_take_succ_le (l.map key) (key a) (fun x hx ↦ by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact hpw.1 b hb) c
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
        omega

theorem sum_csize_le_prefSum {T : Finset ℕ} (hT : T ⊆ heads V W) :
    ∑ h ∈ T, csize V W h ≤ prefSum V W T.card := by
  unfold prefSum runSizes
  exact sum_le_prefix_aux (csize V W) _ sortedHeads_nodup sortedHeads_pairwise T
    (by rw [toFinset_sortedHeads]; exact hT)

theorem prefSum_length : prefSum V W (heads V W).card = V.card := by
  unfold prefSum
  rw [← length_runSizes, List.take_length, sum_runSizes]

theorem tau_le_of_le {k t : ℕ} (h : k ≤ prefSum V W t) : tau V W k ≤ t := Nat.sInf_le h

theorem le_prefSum_tau {k : ℕ} (hk : k ≤ V.card) : k ≤ prefSum V W (tau V W k) :=
  Nat.sInf_mem (s := {t | k ≤ prefSum V W t}) ⟨(heads V W).card, by simpa [prefSum_length] using hk⟩

theorem tau_le_card {k : ℕ} (hk : k ≤ V.card) : tau V W k ≤ (heads V W).card :=
  tau_le_of_le (by rw [prefSum_length]; exact hk)

theorem exists_downclosed (U : Finset ℕ) (k : ℕ) (hk : k ≤ U.card) :
    ∃ S ⊆ U, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ U, y < x → y ∈ S := by
  induction k with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨S, hSU, hSc, hSd⟩ := ih (by omega)
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSU]
      omega
    set y := (U \ S).min' hne with hy
    have hymem := Finset.min'_mem _ hne
    rw [Finset.mem_sdiff] at hymem
    refine ⟨insert y S, Finset.insert_subset hymem.1 hSU, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hymem.2, hSc]
    · intro x hx z hz hzx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · by_contra hcon
        have hzS : z ∉ S := fun h ↦ hcon (Finset.mem_insert_of_mem h)
        have := Finset.min'_le (U \ S) z (Finset.mem_sdiff.2 ⟨hz, hzS⟩)
        omega
      · exact Finset.mem_insert_of_mem (hSd x hx z hz hzx)


/-- Some `k`-set of vertices has at most `τ(k)` block starts. -/
theorem exists_set_nStarts_le (hW : ∀ i ∈ W, i ∈ V ∧ i + 1 ∈ V) {k : ℕ} (hk : k ≤ V.card) :
    ∃ S ⊆ V, S.card = k ∧ nStarts W S ≤ tau V W k := by
  classical
  set t := tau V W k with ht
  have hkt : k ≤ prefSum V W t := le_prefSum_tau hk
  have htle : t ≤ (heads V W).card := tau_le_card hk
  have hlen : t ≤ (sortedHeads V W).length := by
    have := length_runSizes (V := V) (W := W)
    unfold runSizes at this
    rw [List.length_map] at this
    omega
  set T := ((sortedHeads V W).take t).toFinset with hT
  have hTnd : ((sortedHeads V W).take t).Nodup := sortedHeads_nodup.sublist (List.take_sublist _ _)
  have hTsub : T ⊆ heads V W := by
    intro x hx
    rw [hT, List.mem_toFinset] at hx
    rw [← toFinset_sortedHeads, List.mem_toFinset]
    exact List.mem_of_mem_take hx
  have hTcard : T.card = t := by
    rw [hT, List.toFinset_card_of_nodup hTnd, List.length_take]
    omega
  have hTsum : ∑ h ∈ T, csize V W h = prefSum V W t := by
    rw [hT, List.sum_toFinset _ hTnd]
    unfold prefSum runSizes
    rw [List.map_take]
  set U := T.biUnion (cls V W) with hU
  have hUV : U ⊆ V := by
    intro x hx
    obtain ⟨h, -, hxh⟩ := Finset.mem_biUnion.1 hx
    exact (mem_cls.1 hxh).1
  have hUcard : U.card = ∑ h ∈ T, csize V W h := by
    rw [hU, Finset.card_biUnion]
    · rfl
    · intro h _ h' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hne ((mem_cls.1 hx).2.symm.trans (mem_cls.1 hx').2)
  obtain ⟨S, hSU, hSc, hSd⟩ := exists_downclosed U k (by omega)
  refine ⟨S, hSU.trans hUV, hSc, ?_⟩
  have : S.filter (fun x ↦ ¬ (0 < x ∧ x - 1 ∈ W ∧ x - 1 ∈ S)) ⊆ T := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxS, hxn⟩ := hx
    obtain ⟨h, hhT, hxh⟩ := Finset.mem_biUnion.1 (hSU hxS)
    have hdx : hd W x = h := (mem_cls.1 hxh).2
    have hxeq : hd W x = x := by
      by_contra hne
      have hlt : hd W x < x := lt_of_le_of_ne (hd_le W x) hne
      have hxW : x - 1 ∈ W := mem_of_hd_lt (W := W) (x := x) (u := x - 1) (by omega) (by omega)
      apply hxn
      refine ⟨by omega, hxW, hSd x hxS (x - 1) ?_ (by omega)⟩
      exact Finset.mem_biUnion.2
        ⟨h, hhT, mem_cls.2 ⟨(hW _ hxW).1, by rw [hd_pred (by omega) hxW, hdx]⟩⟩
    rw [← hxeq, hdx]
    exact hhT
  unfold nStarts
  calc _ ≤ T.card := Finset.card_le_card this
    _ = t := hTcard

/-- The largest number of edges induced on `k` vertices is `k - τ(k)`, where
`τ(k) = min{t : l_1 + ⋯ + l_t ≥ k}`.

**Differs from the paper's route.**  The paper counts the edges of the induced forest as `k` minus
the number of components; here the same count is the number of vertices minus the number of block
starts, the lower bound is the number of runs met, and the bound is attained by the `k` smallest
vertices of the union of the `τ(k)` largest runs. -/
theorem sup_edgesIn_eq (hW : ∀ i ∈ W, i ∈ V ∧ i + 1 ∈ V) {k : ℕ} (hk : k ≤ V.card) :
    (V.powersetCard k).sup (edgesIn W) = k - tau V W k := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hS1, hS2⟩ := hS
    subst hS2
    have h1 := edgesIn_add_nStarts (W := W) S
    have h2 := card_image_hd_le_nStarts (W := W) S
    have h3 : S.card ≤ prefSum V W (S.image (hd W)).card := by
      refine (card_le_sum_csize hS1).trans (sum_csize_le_prefSum ?_)
      intro h hh
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hh
      exact mem_heads.2 ⟨x, hS1 hx, rfl⟩
    have h4 := tau_le_of_le h3
    omega
  · obtain ⟨S, hSV, hSc, hSn⟩ := exists_set_nStarts_le hW hk
    have h1 := edgesIn_add_nStarts (W := W) S
    have := Finset.le_sup (f := edgesIn W) (Finset.mem_powersetCard.2 ⟨hSV, hSc⟩)
    omega

theorem prefSum_mono {t t' : ℕ} (h : t ≤ t') : prefSum V W t ≤ prefSum V W t' := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    refine ih.trans ?_
    unfold prefSum
    by_cases hn : n < (runSizes V W).length
    · rw [List.sum_take_succ _ _ hn]
      omega
    · rw [List.take_of_length_le (by omega : (runSizes V W).length ≤ n + 1),
        List.take_of_length_le (by omega : (runSizes V W).length ≤ n)]

theorem prefSum_le_card (t : ℕ) : prefSum V W t ≤ V.card := by
  by_cases h : t ≤ (heads V W).card
  · exact (prefSum_mono h).trans prefSum_length.le
  · unfold prefSum
    rw [List.take_of_length_le (by rw [length_runSizes]; omega), sum_runSizes]


theorem one_le_runSizes {x : ℕ} (hx : x ∈ runSizes V W) : 1 ≤ x := by
  unfold runSizes at hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
  have : h ∈ heads V W := by
    rw [← toFinset_sortedHeads]
    simpa using hh
  exact csize_pos this

theorem prefSum_succ {t : ℕ} (ht : t < (heads V W).card) :
    prefSum V W (t + 1) =
      prefSum V W t + (runSizes V W)[t]'(by rw [length_runSizes]; exact ht) := by
  unfold prefSum
  exact List.sum_take_succ _ _ _

theorem le_prefSum_self {t : ℕ} (ht : t ≤ (heads V W).card) : t ≤ prefSum V W t := by
  induction t with
  | zero => simp [prefSum]
  | succ t ih =>
    have hlt : t < (runSizes V W).length := by rw [length_runSizes]; omega
    rw [prefSum_succ (by omega)]
    have := one_le_runSizes (V := V) (W := W) (List.getElem_mem hlt)
    have := ih (by omega)
    omega

theorem tau_le_self {k : ℕ} (hk : k ≤ V.card) : tau V W k ≤ k := by
  by_cases h : k ≤ (heads V W).card
  · exact tau_le_of_le (le_prefSum_self h)
  · have := tau_le_card (W := W) hk
    omega

theorem tau_eq_iff {k t : ℕ} (hk : k ≤ V.card) (ht : 1 ≤ t) :
    tau V W k = t ↔ prefSum V W (t - 1) < k ∧ k ≤ prefSum V W t := by
  constructor
  · rintro rfl
    refine ⟨?_, le_prefSum_tau hk⟩
    by_contra hcon
    have := tau_le_of_le (not_lt.1 hcon)
    omega
  · rintro ⟨h1, h2⟩
    have hle := tau_le_of_le h2
    by_contra hne
    have hlt : tau V W k ≤ t - 1 := by omega
    have := (le_prefSum_tau hk).trans (prefSum_mono hlt)
    omega

/-- The successive plateaus of the step function `k ↦ τ(k)` have widths `l_1, …, l_s`. -/
theorem card_plateau {t : ℕ} (ht1 : 1 ≤ t) (hts : t ≤ (heads V W).card) :
    ((Finset.Icc 1 V.card).filter fun k ↦ tau V W k = t).card =
      (runSizes V W).getD (t - 1) 0 := by
  have hset : ((Finset.Icc 1 V.card).filter fun k ↦ tau V W k = t) =
      Finset.Ioc (prefSum V W (t - 1)) (prefSum V W t) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (tau_eq_iff h2 ht1).1 h3
    · rintro ⟨h1, h2⟩
      have hn := prefSum_le_card (V := V) (W := W) t
      exact ⟨⟨by omega, by omega⟩, (tau_eq_iff (by omega) ht1).2 ⟨h1, h2⟩⟩
  rw [hset, Nat.card_Ioc]
  have := prefSum_succ (V := V) (W := W) (t := t - 1) (by omega)
  rw [show t - 1 + 1 = t by omega] at this
  rw [List.getD_eq_getElem _ _ (by rw [length_runSizes]; omega)]
  omega

theorem tau_card_eq : tau V W V.card = (heads V W).card := by
  apply le_antisymm (tau_le_card le_rfl)
  by_contra hlt
  rw [not_le] at hlt
  have h1 := le_prefSum_tau (V := V) (W := W) (k := V.card) le_rfl
  have h2 := prefSum_succ (V := V) (W := W) (t := tau V W V.card) hlt
  have hlt' : tau V W V.card < (runSizes V W).length := by rw [length_runSizes]; exact hlt
  have h3 := one_le_runSizes (V := V) (W := W) (List.getElem_mem hlt')
  have h4 := prefSum_le_card (V := V) (W := W) (tau V W V.card + 1)
  omega

/-- The step function determines the component sizes: `l_t` is the width of the plateau at
height `t`, and the number of components is the height at `k = |V|`. -/
theorem runSizes_eq_of_tau_eq {V' W' : Finset ℕ} (hc : V.card = V'.card)
    (h : ∀ k ≤ V.card, tau V W k = tau V' W' k) : runSizes V W = runSizes V' W' := by
  have hs : (heads V W).card = (heads V' W').card := by
    rw [← tau_card_eq (V := V) (W := W), h _ le_rfl, hc, tau_card_eq]
  apply List.ext_getElem
  · rw [length_runSizes, length_runSizes, hs]
  · intro i h1 h2
    have hi : i < (heads V W).card := by rwa [length_runSizes] at h1
    have e1 := card_plateau (V := V) (W := W) (t := i + 1) (by omega) (by omega)
    have e2 := card_plateau (V := V') (W := W') (t := i + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at e1 e2
    rw [List.getD_eq_getElem _ _ h1] at e1
    rw [List.getD_eq_getElem _ _ h2] at e2
    rw [← e1, ← e2, hc]
    congr 1
    refine Finset.filter_congr fun k hk ↦ ?_
    rw [h k (by simp only [Finset.mem_Icc] at hk; omega)]

/-- If one component is strictly larger than all others, a `|C|`-set of vertices inducing
`|C| - 1` edges is that component. -/
theorem eq_of_edgesIn_largest {h₀ : ℕ} (hh₀ : h₀ ∈ heads V W)
    (hlarge : ∀ h ∈ heads V W, h ≠ h₀ → csize V W h < csize V W h₀) {S : Finset ℕ}
    (hSV : S ⊆ V) (hSc : S.card = csize V W h₀) (hSe : edgesIn W S = csize V W h₀ - 1) :
    S = cls V W h₀ := by
  classical
  have hpos := csize_pos hh₀
  have h1 := edgesIn_add_nStarts (W := W) S
  have h2 := card_image_hd_le_nStarts (W := W) S
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have himg : (S.image (hd W)).card = 1 := by
    have := Finset.card_pos.2 (hne.image (hd W))
    omega
  obtain ⟨h, hh⟩ := Finset.card_eq_one.1 himg
  have hSsub : S ⊆ cls V W h := by
    intro x hx
    have : hd W x ∈ S.image (hd W) := Finset.mem_image_of_mem _ hx
    rw [hh, Finset.mem_singleton] at this
    exact mem_cls.2 ⟨hSV hx, this⟩
  have hhh : h ∈ heads V W := by
    obtain ⟨x, hx⟩ := hne
    have : hd W x ∈ S.image (hd W) := Finset.mem_image_of_mem _ hx
    rw [hh, Finset.mem_singleton] at this
    exact mem_heads.2 ⟨x, hSV hx, this⟩
  have hle : csize V W h₀ ≤ csize V W h := by
    rw [← hSc]
    exact Finset.card_le_card hSsub
  have hhh₀ : h = h₀ := by
    by_contra hne'
    have := hlarge h hhh hne'
    omega
  subst hhh₀
  exact Finset.eq_of_subset_of_card_le hSsub (by rw [hSc]; rfl)


/-- The graph on `ℕ` with an edge `i — (i + 1)` for each `i ∈ W`. -/
def pathGraph (W : Finset ℕ) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun i j ↦ i ∈ W ∧ j = i + 1

theorem adj_pathGraph_hd {W : Finset ℕ} {a b : ℕ} (h : (pathGraph W).Adj a b) :
    hd W a = hd W b := by
  unfold pathGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact (hd_succ_of_mem ha).symm
  · exact hd_succ_of_mem hb

theorem reachable_hd (W : Finset ℕ) (x : ℕ) : (pathGraph W).Reachable x (hd W x) := by
  induction x with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    by_cases hn : n ∈ W
    · rw [hd_succ_of_mem hn]
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
      unfold pathGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨by omega, Or.inr ⟨hn, rfl⟩⟩
    · have : hd W (n + 1) = n + 1 := by simp [hd, hn]
      rw [this]

/-- Two vertices lie in the same component of the graph with an edge `i — (i + 1)` for each
`i ∈ W` exactly when their runs have the same head: the components are the runs.

**No consumer here:** states that the components of the path graph are the runs, the combinatorial
content of `eq:runs`; nothing builds on it. -/
theorem reachable_pathGraph_iff {W : Finset ℕ} {x y : ℕ} :
    (pathGraph W).Reachable x y ↔ hd W x = hd W y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (adj_pathGraph_hd hab)
  · intro h
    exact (reachable_hd W x).trans (h ▸ (reachable_hd W y).symm)

end Paths

end SkewParityWord
