/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Layers.LastBlock

/-!
# Maximizing deletions: the available intervals

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the paragraph leading to `eq:max-sum`: after removing `S ⊆ T_a`, a
`b`-interval is available precisely if every immediate upper cover was removed, and the number of
available intervals is `M(S) = t_b + ∑_{i ∈ S} w_i + e(S)`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

open Classical in
/-- The immediate upper covers of `x` in `J`: the elements of length one more containing `x`. -/
noncomputable def covers (J : Finset Ivl) (x : Ivl) : Finset Ivl :=
  J.filter fun y ↦ y.2 = x.2 + 1 ∧ Ivl.sub x y

theorem mem_covers {J : Finset Ivl} {x y : Ivl} :
    y ∈ covers J x ↔ y ∈ J ∧ y.2 = x.2 + 1 ∧ y.1 ≤ x.1 ∧ x.1 ≤ y.1 + 1 := by
  unfold covers Ivl.sub
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by omega⟩

theorem ssub_of_mem_covers {J : Finset Ivl} {x y : Ivl} (h : y ∈ covers J x) : Ivl.ssub x y := by
  rw [mem_covers] at h
  refine ⟨⟨h.2.2.1, by omega⟩, fun hxy ↦ ?_⟩
  have : x.2 = y.2 := congrArg Prod.snd hxy
  omega

/-- Every strict superset of `x` in an ideal lies above an immediate cover of `x`. -/
theorem exists_cover_of_ssub {J : Finset Ivl} (hJ : IsIvlIdeal J) {x y : Ivl} (hy : y ∈ J)
    (hxy : Ivl.ssub x y) : ∃ c ∈ covers J x, Ivl.sub c y := by
  rcases exists_cover_between hxy with h | ⟨z, hz1, hz2, hz3, hz4⟩
  · refine ⟨y, ?_, ⟨le_rfl, le_rfl⟩⟩
    rw [mem_covers]
    exact ⟨hy, h, hxy.1.1, by have := hxy.1.2; omega⟩
  · have hzJ : z ∈ J := hJ.1 y hy z (by omega) hz3
    refine ⟨z, ?_, hz3⟩
    rw [mem_covers]
    exact ⟨hzJ, hz1, hz2.1, by have := hz2.2; omega⟩

theorem card_covers_le_two (J : Finset Ivl) (x : Ivl) : (covers J x).card ≤ 2 := by
  have : covers J x ⊆ {(x.1 - 1, x.2 + 1), (x.1, x.2 + 1)} := by
    intro y hy
    rw [mem_covers] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : y.1 = x.1
    · right
      exact Prod.ext h hy.2.1
    · left
      exact Prod.ext (by dsimp only; omega) hy.2.1
  exact (Finset.card_le_card this).trans (Finset.card_le_two)


theorem Letter.swap_ne (a : Letter) : a.swap ≠ a := by cases a <;> simp [Letter.swap]

open Classical in
/-- The `b`-colored intervals available after removing `S`: all immediate upper covers were
removed. -/
noncomputable def avail (J : Finset Ivl) (b : Letter) (S : Finset Ivl) : Finset Ivl :=
  J.filter fun x ↦ x.color = b ∧ covers J x ⊆ S

theorem mem_avail {J : Finset Ivl} {b : Letter} {S : Finset Ivl} {x : Ivl} :
    x ∈ avail J b S ↔ x ∈ J ∧ x.color = b ∧ covers J x ⊆ S := by
  simp [avail]

/-- The residual ideal after deleting `S` and all the available `b`-intervals. -/
noncomputable def resid (J : Finset Ivl) (a : Letter) (S : Finset Ivl) : Finset Ivl :=
  J \ (S ∪ avail J a.swap S)

/-- After removing a set `S` of maximal `a`-intervals, the maximal `b`-intervals of the rest are the
available ones. -/
theorem maxOf_sdiff {J : Finset Ivl} (hJ : IsIvlIdeal J) {a : Letter} {S : Finset Ivl}
    (hS : S ⊆ maxOf J a) : maxOf (J \ S) a.swap = avail J a.swap S := by
  ext x
  rw [mem_maxOf, mem_avail, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hxJ, hxS⟩, hxc, hmax⟩
    refine ⟨hxJ, hxc, fun c hc ↦ ?_⟩
    by_contra hcS
    exact hmax c (Finset.mem_sdiff.2 ⟨(mem_covers.1 hc).1, hcS⟩) (ssub_of_mem_covers hc)
  · rintro ⟨hxJ, hxc, hcov⟩
    refine ⟨⟨hxJ, fun hxS ↦ ?_⟩, hxc, fun y hy hxy ↦ ?_⟩
    · exact Letter.swap_ne a (hxc.symm.trans (mem_maxOf.1 (hS hxS)).2.1)
    · obtain ⟨c, hc, hcy⟩ := exists_cover_of_ssub hJ (Finset.mem_sdiff.1 hy).1 hxy
      have hcS := hcov hc
      by_cases hcy' : c = y
      · exact (Finset.mem_sdiff.1 hy).2 (hcy' ▸ hcS)
      · exact (mem_maxOf.1 (hS hcS)).2.2 y (Finset.mem_sdiff.1 hy).1 ⟨hcy, hcy'⟩

theorem isIvlIdeal_resid {J : Finset Ivl} (hJ : IsIvlIdeal J) {a : Letter} {S : Finset Ivl}
    (hS : S ⊆ maxOf J a) : IsIvlIdeal (resid J a S) := by
  refine ⟨fun x hx y hy hyx ↦ ?_, fun x hx ↦ hJ.2 x (Finset.mem_sdiff.1 hx).1⟩
  unfold resid at hx ⊢
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hx
  obtain ⟨hxJ, hxS, hxA⟩ := hx
  have hyJ : y ∈ J := hJ.1 x hxJ y hy hyx
  rw [Finset.mem_sdiff, Finset.mem_union, not_or]
  refine ⟨hyJ, fun hyS ↦ ?_, fun hyA ↦ ?_⟩
  · by_cases hyx' : y = x
    · exact hxS (hyx' ▸ hyS)
    · exact (mem_maxOf.1 (hS hyS)).2.2 x hxJ ⟨hyx, hyx'⟩
  · by_cases hyx' : y = x
    · exact hxA (hyx' ▸ hyA)
    · obtain ⟨c, hc, hcx⟩ := exists_cover_of_ssub hJ hxJ (x := y) ⟨hyx, hyx'⟩
      have hcS := (mem_avail.1 hyA).2.2 hc
      by_cases hcx' : c = x
      · exact hxS (hcx' ▸ hcS)
      · exact (mem_maxOf.1 (hS hcS)).2.2 x hxJ ⟨hcx, hcx'⟩


open Classical in
/-- `w_c`: the number of `b`-intervals whose entire cover set is `{c}`. -/
noncomputable def wCount (J : Finset Ivl) (b : Letter) (c : Ivl) : ℕ :=
  (J.filter fun x ↦ x.color = b ∧ covers J x = {c}).card

open Classical in
/-- The edges of the graph on the maximal `a`-intervals: two members are joined when they form the
entire cover set of a `b`-interval.  An edge is recorded as the pair it joins. -/
noncomputable def edgeSet (J : Finset Ivl) (a : Letter) : Finset (Finset Ivl) :=
  (J.filter fun x ↦ x.color = a.swap ∧ (covers J x).card = 2 ∧ covers J x ⊆ maxOf J a).image
    (covers J)

open Classical in
/-- `e(S)`: the number of edges with both ends in `S`. -/
noncomputable def edgeCount (J : Finset Ivl) (a : Letter) (S : Finset Ivl) : ℕ :=
  ((edgeSet J a).filter fun e ↦ e ⊆ S).card

/-- `M(S) = t_b + ∑_{i ∈ S} w_i + e(S)`. -/
noncomputable def mVal (J : Finset Ivl) (a : Letter) (S : Finset Ivl) : ℕ :=
  (maxOf J a.swap).card + ∑ c ∈ S, wCount J a.swap c + edgeCount J a S

theorem card_avail_zero {J : Finset Ivl} (hJ : IsIvlIdeal J) (b : Letter) (S : Finset Ivl) :
    ((avail J b S).filter fun x ↦ (covers J x).card = 0) = maxOf J b := by
  classical
  ext x
  rw [Finset.mem_filter, mem_avail, mem_maxOf]
  constructor
  · rintro ⟨⟨hxJ, hxc, -⟩, h0⟩
    refine ⟨hxJ, hxc, fun y hy hxy ↦ ?_⟩
    obtain ⟨c, hc, -⟩ := exists_cover_of_ssub hJ hy hxy
    rw [Finset.card_eq_zero] at h0
    simp [h0] at hc
  · rintro ⟨hxJ, hxc, hmax⟩
    have : covers J x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      exact hmax c (mem_covers.1 hc).1 (ssub_of_mem_covers hc)
    refine ⟨⟨hxJ, hxc, by simp [this]⟩, by simp [this]⟩

theorem card_avail_one {J : Finset Ivl} (b : Letter) (S : Finset Ivl) :
    ((avail J b S).filter fun x ↦ (covers J x).card = 1).card = ∑ c ∈ S, wCount J b c := by
  classical
  have : ((avail J b S).filter fun x ↦ (covers J x).card = 1) =
      S.biUnion fun c ↦ J.filter fun x ↦ x.color = b ∧ covers J x = {c} := by
    ext x
    simp only [Finset.mem_filter, mem_avail, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hxJ, hxc, hS⟩, h1⟩
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
      exact ⟨c, hS (by rw [hc]; exact Finset.mem_singleton_self c), hxJ, hxc, hc⟩
    · rintro ⟨c, hcS, hxJ, hxc, hc⟩
      exact ⟨⟨hxJ, hxc, by rw [hc]; exact Finset.singleton_subset_iff.2 hcS⟩, by rw [hc]; simp⟩
  rw [this, Finset.card_biUnion]
  · rfl
  · intro c _ c' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    exact hne (Finset.singleton_injective (hx.2.2.symm.trans hx'.2.2))

theorem card_avail_two {J : Finset Ivl} (b : Letter) (a : Letter) (hb : b = a.swap)
    {S : Finset Ivl} (hS : S ⊆ maxOf J a) :
    ((avail J b S).filter fun x ↦ (covers J x).card = 2).card = edgeCount J a S := by
  classical
  subst hb
  have hinj : Set.InjOn (covers J) ↑((avail J a.swap S).filter fun x ↦ (covers J x).card = 2) := by
    intro x hx x' hx' hcov
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hx'
    obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.1 hx.2
    have hp : p ∈ covers J x := by rw [hpq']; simp
    have hq : q ∈ covers J x := by rw [hpq']; simp
    have hp' : p ∈ covers J x' := by rw [← hcov]; exact hp
    have hq' : q ∈ covers J x' := by rw [← hcov]; exact hq
    rw [mem_covers] at hp hq hp' hq'
    have hne : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (by omega))
    ext
    · omega
    · omega
  have himg : (edgeSet J a).filter (fun e ↦ e ⊆ S) =
      ((avail J a.swap S).filter fun x ↦ (covers J x).card = 2).image (covers J) := by
    ext e
    simp only [edgeSet, Finset.mem_filter, Finset.mem_image, mem_avail]
    constructor
    · rintro ⟨⟨x, ⟨hxJ, hxc, h2, -⟩, rfl⟩, hes⟩
      exact ⟨x, ⟨⟨hxJ, hxc, hes⟩, h2⟩, rfl⟩
    · rintro ⟨x, ⟨⟨hxJ, hxc, hcS⟩, h2⟩, rfl⟩
      exact ⟨⟨x, ⟨hxJ, hxc, h2, hcS.trans hS⟩, rfl⟩, hcS⟩
  unfold edgeCount
  rw [himg, Finset.card_image_of_injOn hinj]

/-- The number of available intervals is `M(S)`. -/
theorem card_avail_eq_mVal {J : Finset Ivl} (hJ : IsIvlIdeal J) {a : Letter} {S : Finset Ivl}
    (hS : S ⊆ maxOf J a) : (avail J a.swap S).card = mVal J a S := by
  classical
  have hf : ∀ x ∈ avail J a.swap S, (covers J x).card ∈ range 3 := fun x _ ↦ by
    have := card_covers_le_two J x
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hf]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [card_avail_zero hJ, card_avail_one, card_avail_two _ a rfl hS]
  unfold mVal
  ring


/-- `m(k) = max_{|S| = k} M(S)`, the maximum over `k`-subsets of the maximal `a`-intervals. -/
noncomputable def mMax (J : Finset Ivl) (a : Letter) (k : ℕ) : ℕ :=
  ((maxOf J a).powersetCard k).sup (mVal J a)

/-- The `k`-subsets `S` of the maximal `a`-intervals with `M(S) = m(k)`: the maximizing sets of
`eq:max-sum`. -/
noncomputable def maximizers (J : Finset Ivl) (a : Letter) (k : ℕ) : Finset (Finset Ivl) :=
  ((maxOf J a).powersetCard k).filter (fun S ↦ mVal J a S = mMax J a k)

theorem mVal_le_mMax {J : Finset Ivl} {a : Letter} {k : ℕ} {S : Finset Ivl}
    (hS : S ∈ (maxOf J a).powersetCard k) : mVal J a S ≤ mMax J a k :=
  Finset.le_sup (f := mVal J a) hS

/-- The removals of a block `b^m` after `S` are the `m`-subsets of the available intervals. -/
theorem card_filter_linExts_sdiff {J : Finset Ivl} (hJ : IsIvlIdeal J) {a : Letter}
    {S : Finset Ivl} (hS : S ⊆ maxOf J a) (m : ℕ) (v : List Letter) :
    ((linExts (J \ S)).filter fun L ↦ parityWord L = v ++ List.replicate m a.swap).card =
      m.factorial * ∑ B ∈ (avail J a.swap S).powersetCard m,
        ((linExts ((J \ S) \ B)).filter fun L ↦ parityWord L = v).card := by
  rw [card_filter_linExts_lastBlock (convex_sdiff hJ.convex hS) a.swap m v, maxOf_sdiff hJ hS]

/-- `eq:max-sum`, for the ideal of a source: for `k ≤ |T_a|` and `m = m(k)`, the linear extensions
with a word ending in `b^m a^k` are counted by `k! m!` times the linear extensions of the residual
ideals of the maximizing sets. -/
theorem card_filter_linExts_maxSum {J : Finset Ivl} (hJ : IsIvlIdeal J) (a : Letter)
    (k : ℕ) (v : List Letter) :
    ((linExts J).filter fun L ↦ parityWord L =
        v ++ List.replicate (mMax J a k) a.swap ++ List.replicate k a).card =
      k.factorial * (mMax J a k).factorial *
        ∑ S ∈ maximizers J a k,
          ((linExts (resid J a S)).filter fun L ↦ parityWord L = v).card := by
  classical
  unfold maximizers
  set m := mMax J a k with hm
  rw [card_filter_linExts_lastBlock hJ.convex a k (v ++ List.replicate m a.swap), mul_assoc]
  congr 1
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSsub : S ⊆ maxOf J a := (Finset.mem_powersetCard.1 hS).1
  rw [card_filter_linExts_sdiff hJ hSsub m v]
  have hcard : (avail J a.swap S).card = mVal J a S := card_avail_eq_mVal hJ hSsub
  have hle : mVal J a S ≤ m := mVal_le_mMax hS
  by_cases heq : mVal J a S = m
  · simp only [heq, ↓reduceIte]
    have : (avail J a.swap S).powersetCard m = {avail J a.swap S} := by
      have := Finset.powersetCard_self (avail J a.swap S)
      rwa [hcard, heq] at this
    rw [this, Finset.sum_singleton]
    have e : (J \ S) \ avail J a.swap S = resid J a S := by
      ext x
      simp only [resid, Finset.mem_sdiff, Finset.mem_union]
      tauto
    rw [e]
  · simp only [heq, ↓reduceIte]
    have : (avail J a.swap S).powersetCard m = ∅ := by
      rw [Finset.powersetCard_eq_empty]
      omega
    rw [this]
    simp


/-- `m(k)` is the largest `m` with some complete word ending in `b^m a^k`. -/
theorem exists_suffix_iff_le_mMax {J : Finset Ivl} (hJ : IsIvlIdeal J) (a : Letter) {k : ℕ}
    (hk : k ≤ (maxOf J a).card) (m : ℕ) :
    (∃ (u : List Letter) (L : List Ivl), L ∈ linExts J ∧
        parityWord L = u ++ List.replicate m a.swap ++ List.replicate k a) ↔ m ≤ mMax J a k := by
  classical
  constructor
  · rintro ⟨u, L, hL, hw⟩
    have hpos : 0 < ((linExts J).filter fun L ↦ parityWord L =
        (u ++ List.replicate m a.swap) ++ List.replicate k a).card :=
      Finset.card_pos.2 ⟨L, Finset.mem_filter.2 ⟨hL, hw⟩⟩
    rw [card_filter_linExts_lastBlock hJ.convex a k] at hpos
    have h1 := Nat.pos_of_mul_pos_left hpos
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 h1)
    have hSsub : S ⊆ maxOf J a := (Finset.mem_powersetCard.1 hS).1
    rw [card_filter_linExts_sdiff hJ hSsub m u] at hne
    have h2 := Nat.pos_of_ne_zero hne
    have h3 := Nat.pos_of_mul_pos_left h2
    obtain ⟨B, hB, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.1 h3)
    have := (Finset.mem_powersetCard.1 hB).2
    have h4 := Finset.card_le_card (Finset.mem_powersetCard.1 hB).1
    rw [card_avail_eq_mVal hJ hSsub] at h4
    exact this ▸ h4.trans (mVal_le_mMax hS)
  · intro hm
    have hne : ((maxOf J a).powersetCard k).Nonempty := by
      rw [Finset.powersetCard_nonempty]
      exact hk
    obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup _ hne (mVal J a)
    have hSsub : S ⊆ maxOf J a := (Finset.mem_powersetCard.1 hS).1
    have hmle : m ≤ (avail J a.swap S).card := by
      rw [card_avail_eq_mVal hJ hSsub]
      unfold mMax at hm
      rw [hSeq] at hm
      exact hm
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hmle
    obtain ⟨L'', hL''⟩ := exists_mem_linExts ((J \ S) \ B)
    refine ⟨parityWord L'', ?_⟩
    have hpos : 0 < ((linExts J).filter fun L ↦ parityWord L =
        (parityWord L'' ++ List.replicate m a.swap) ++ List.replicate k a).card := by
      rw [card_filter_linExts_lastBlock hJ.convex a k]
      refine Nat.mul_pos (Nat.factorial_pos _) ?_
      refine Nat.lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun S ↦ ((linExts (J \ S)).filter
        fun L ↦ parityWord L = parityWord L'' ++ List.replicate m a.swap).card)
        (fun _ _ ↦ Nat.zero_le _) hS)
      rw [card_filter_linExts_sdiff hJ hSsub m]
      refine Nat.mul_pos (Nat.factorial_pos _) ?_
      refine Nat.lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun B ↦ ((linExts ((J \ S) \ B)).filter fun L ↦ parityWord L = parityWord L'').card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_powersetCard.2 ⟨hBsub, hBcard⟩))
      exact Finset.card_pos.2 ⟨L'', Finset.mem_filter.2 ⟨hL'', rfl⟩⟩
    obtain ⟨L, hL⟩ := Finset.card_pos.1 hpos
    exact ⟨L, (Finset.mem_filter.1 hL).1, (Finset.mem_filter.1 hL).2⟩

end SkewParityWord
