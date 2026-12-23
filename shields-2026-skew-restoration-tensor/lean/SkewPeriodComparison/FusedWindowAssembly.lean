-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/FusedWindowAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/FusedWindowAssembly.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/FusedWindowAssembly.lean (dependency closure of the cell admission)
import SkewPeriodComparison.FusedWindowTransfer

/-!
# Selected inventories in the equal-fusion comparison

The comparison in `lem:equal-fusions` uses the selected multiplicity at the tail length
and, for one fusion, at the sampled lengths containing that fusion.
-/

namespace SkewPeriodComparison.FusedWindowAssembly

open Finset FusionWindows FusedAtomBridge FusedWindowTransfer

private abbrev entry (w : List ℕ) (z : ℕ) : ℕ := w.getD (z % w.length) 0

private noncomputable def oneSpan (s : ℕ) : ℕ+ →₀ ℕ := Finsupp.single s.toPNat' 1

noncomputable def indexCut (A c : ℕ) (F : Finset ℕ) (i : ℕ) : ℕ :=
  (virtualCuts A c F).getD i 0

theorem indexCut_lt {A c : ℕ} {F : Finset ℕ} {i j : ℕ}
    (h : i < j) (hj : j < (virtualCuts A c F).length) : indexCut A c F i < indexCut A c F j := by
  have hs : (virtualCuts A c F).SortedLT := Finset.sortedLT_sort _
  unfold indexCut
  rw [List.getD_eq_getElem _ _ (h.trans hj), List.getD_eq_getElem _ _ hj]
  exact (List.pairwise_iff_getElem.mp hs.pairwise) _ _ (h.trans hj) hj h

private theorem mem_virtual {A c : ℕ} {F : Finset ℕ} {z : ℕ} :
    z ∈ virtualCuts A c F ↔ IsCut A c F z := by
  rw [virtualCuts, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le h.1, h⟩⟩

theorem indexCut_isCut {A c : ℕ} {F : Finset ℕ} {i : ℕ}
    (hi : i < (virtualCuts A c F).length) : IsCut A c F (indexCut A c F i) := by
  apply mem_virtual.mp
  unfold indexCut
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem cut_has_index {A c : ℕ} {F : Finset ℕ} {z : ℕ} (hz : IsCut A c F z) :
    ∃ i < (virtualCuts A c F).length, indexCut A c F i = z := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_virtual.mpr hz)
  exact ⟨i, hi, (List.getD_eq_getElem _ _ hi).trans he⟩

theorem rank_indexCut {A c : ℕ} {F : Finset ℕ} {i : ℕ}
    (hi : i < (virtualCuts A c F).length) : atomsIn A c F 0 (indexCut A c F i) = i := by
  unfold atomsIn
  suffices (range i).card = ((Ico 0 (indexCut A c F i)).filter (IsCut A c F)).card by
    simpa only [card_range] using this.symm
  apply card_nbij (indexCut A c F)
  · intro k hk
    have hki := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _, indexCut_lt hki hi⟩,
      indexCut_isCut (hki.trans hi)⟩
  · intro k hk l hl he
    have hkl := (mem_range.mp hk).trans hi
    have hll := (mem_range.mp hl).trans hi
    rcases lt_trichotomy k l with h | h | h
    · exact ((indexCut_lt h hll).ne he).elim
    · exact h
    · exact ((indexCut_lt h hkl).ne he.symm).elim
  · intro z hz
    obtain ⟨hzi, hzC⟩ := mem_filter.mp hz
    obtain ⟨k, hk, rfl⟩ := cut_has_index hzC
    have hlt := (mem_Ico.mp hzi).2
    have hki : k < i := by
      by_contra hn
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hn) with h | h
      · subst k
        exact (lt_irrefl _ hlt)
      · exact (indexCut_lt h hk).not_ge hlt.le
    exact ⟨k, mem_range.mpr hki, rfl⟩

theorem indexCut_rank {A c : ℕ} {F : Finset ℕ} {z : ℕ} (hz : IsCut A c F z) :
    atomsIn A c F 0 z < (virtualCuts A c F).length ∧ indexCut A c F (atomsIn A c F 0 z) = z := by
  obtain ⟨i, hi, rfl⟩ := cut_has_index hz
  rw [rank_indexCut hi]
  exact ⟨hi, rfl⟩

private noncomputable def nextCut (A c : ℕ) (F : Finset ℕ) (z : ℕ) : ℕ :=
  indexCut A c F (atomsIn A c F 0 z + 1)

private theorem nextCut_eq {A c : ℕ} {F : Finset ℕ} {z y : ℕ} (hzy : z < y)
    (hz : IsCut A c F z) (hy : IsCut A c F y)
    (h : ∀ u, z < u → u < y → ¬ IsCut A c F u) : nextCut A c F z = y := by
  unfold nextCut
  rw [← atomsIn_eq_one hzy hz h, ← atomsIn_add (Nat.zero_le _) hzy.le]
  exact (indexCut_rank hy).2

private theorem fused_getD_index {w : List ℕ} {c : ℕ} {F : Finset ℕ} {i : ℕ}
    (hi : i + 1 < (virtualCuts w.length c F).length) :
    (fusedSpanWord w c F).getD i 0 = span (fun z => w.getD z 0) w.length
      (indexCut w.length c F i) (indexCut w.length c F (i + 1)) := by
  have hi' : i < (virtualCuts w.length c F).length := by omega
  have hf : i < (fusedSpanWord w c F).length := by
    simp only [fusedSpanWord, List.length_zipWith, List.length_tail]
    omega
  unfold indexCut
  rw [List.getD_eq_getElem _ _ hf, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp only [fusedSpanWord, List.getElem_zipWith, List.getElem_tail]

private noncomputable def atomLetter (w : List ℕ) (c : ℕ) (F : Finset ℕ) (z : ℕ) : ℕ+ →₀ ℕ :=
  oneSpan (span (fun i => w.getD i 0) w.length z (nextCut w.length c F z))

noncomputable def cutInventory (w : List ℕ) (c : ℕ) (F : Finset ℕ) (x y : ℕ) : ℕ+ →₀ ℕ :=
  ∑ z ∈ (Ico x y).filter (IsCut w.length c F), atomLetter w c F z

theorem virtualSpanCount_eq_cutInventory {w : List ℕ} {c j x y : ℕ} {F : Finset ℕ}
    (hw : IsWindow w.length c F j x y) :
    virtualSpanCount w c F j x = cutInventory w c F x y := by
  obtain ⟨hx, hy, hxy, hj⟩ := hw
  let A := w.length
  let a := atomsIn A c F 0 x
  let b := atomsIn A c F 0 y
  have hab : a + j = b := by
    change atomsIn A c F 0 x + j = atomsIn A c F 0 y
    rw [atomsIn_add (Nat.zero_le x) hxy, hj]
  have ha := indexCut_rank hx
  have hb := indexCut_rank hy
  change (∑ i ∈ Ico a (a + j), oneSpan ((fusedSpanWord w c F).getD i 0)) = _
  rw [hab]
  unfold cutInventory
  refine sum_nbij (indexCut A c F) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hai, hib⟩ := mem_Ico.mp hi
    have hiC : i < (virtualCuts A c F).length := hib.trans hb.1
    have hlo : x ≤ indexCut A c F i := by
      rcases lt_or_eq_of_le hai with h | h
      · rw [← ha.2]
        exact (indexCut_lt h hiC).le
      · rw [← h]
        exact ha.2.ge
    have hhi : indexCut A c F i < y := by
      rw [← hb.2]
      exact indexCut_lt hib hb.1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, indexCut_isCut hiC⟩
  · intro i hi k hk he
    have hiC := (mem_Ico.mp hi).2.trans hb.1
    have hkC := (mem_Ico.mp hk).2.trans hb.1
    have e := congrArg (atomsIn A c F 0) he
    rw [rank_indexCut hiC, rank_indexCut hkC] at e
    exact e
  · intro z hz
    obtain ⟨hzI, hzC⟩ := mem_filter.mp hz
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hzI
    obtain ⟨i, hi, rfl⟩ := cut_has_index hzC
    have hai : a ≤ i := by
      by_contra hn
      have he := indexCut_lt (Nat.lt_of_not_ge hn) ha.1
      rw [ha.2] at he
      exact he.not_ge hlo
    have hib : i < b := by
      by_contra hn
      rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with h | h
      · have he := indexCut_lt h hi
        rw [hb.2] at he
        exact he.not_ge hhi.le
      · rw [← h, hb.2] at hhi
        exact (lt_irrefl _ hhi)
    exact ⟨i, mem_Ico.mpr ⟨hai, hib⟩, rfl⟩
  · intro i hi
    have hib := (mem_Ico.mp hi).2
    have hi₁ : i + 1 < (virtualCuts A c F).length := (Nat.succ_le_of_lt hib).trans_lt hb.1
    rw [fused_getD_index hi₁]
    unfold atomLetter nextCut
    rw [rank_indexCut (hib.trans hb.1)]

theorem cutInventory_add (w : List ℕ) (c : ℕ) (F : Finset ℕ) {x y z : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) :
    cutInventory w c F x z = cutInventory w c F x y + cutInventory w c F y z := by
  unfold cutInventory
  rw [← Ico_union_Ico_eq_Ico hxy hyz, filter_union, sum_union]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive x y z)

private theorem cutInventory_one {w : List ℕ} {c x : ℕ} {F : Finset ℕ}
    (hx : IsCut w.length c F x) (hy : IsCut w.length c F (x + 1)) :
    cutInventory w c F x (x + 1) = oneSpan (entry w x) := by
  unfold cutInventory
  rw [Nat.Ico_succ_singleton, filter_singleton, ite_eq_left hx, sum_singleton]
  unfold atomLetter
  rw [nextCut_eq (Nat.lt_succ_self _) hx hy (by intro z h₁ h₂; omega), span_one]

private theorem maximizingCount_le {w : List ℕ} {c j : ℕ} {F : Finset ℕ} (v : ℕ+ →₀ ℕ) :
    selectedWindowCount w c F j v ≤ maxCount (fun i => w.getD i 0) w.length c F j := by
  classical
  change ((maximizingWindows w c F j).filter _).card ≤ (maximizingWindows w c F j).card
  exact card_le_card (filter_subset _ _)

private theorem tail_inventory_const (w : List ℕ) {c t : ℕ} {F : Finset ℕ}
    (hF : F ⊆ Ioo 0 c) (ht : t < w.length) (hc : 1 ≤ c)
    (hper : ∀ z, entry w (z + t) = entry w z) (i : ℕ) (hi : i ≤ t) :
    cutInventory w c F i (c * w.length - t + i) =
      cutInventory w c F 0 (c * w.length - t) := by
  let A := w.length
  let N := c * A
  have hAN : A ≤ N := Nat.le_mul_of_pos_left _ hc
  induction i with
  | zero => rw [Nat.add_zero]
  | succ i ih =>
    let y := N - t + i
    have hlo : IsCut A c F i := isCut_low hF (by omega) (by omega)
    have hlo' : IsCut A c F (i + 1) := isCut_low hF (by omega) (by omega)
    have hhi : IsCut A c F y := isCut_high hF (by dsimp [y]; omega) (by dsimp [y]; omega)
    have hhi' : IsCut A c F (y + 1) :=
      isCut_high hF (by dsimp [y]; omega) (by dsimp [y]; omega)
    have h1 := cutInventory_add w c F (x := i) (y := i + 1) (z := y + 1)
      (Nat.le_succ _) (by dsimp [y]; omega)
    have h2 := cutInventory_add w c F (x := i) (y := y) (z := y + 1)
      (by dsimp [y]; omega) (Nat.le_succ _)
    have he : entry w y = entry w i := by
      rw [← hper y]
      have hy : y + t = i + c * A := by dsimp [y, N]; omega
      change w.getD ((y + t) % A) 0 = _
      rw [hy, Nat.add_mul_mod_self_right]
    rw [cutInventory_one hlo hlo'] at h1
    rw [cutInventory_one hhi hhi', he] at h2
    have hswap : cutInventory w c F (i + 1) (y + 1) = cutInventory w c F i y := by
      apply add_left_cancel (a := oneSpan (entry w i))
      rw [← h1, h2, add_comm]
    rw [show c * w.length - t + (i + 1) = y + 1 by dsimp [y, N, A]; omega]
    exact hswap.trans (ih (by omega))

/-- At the tail length of a periodic virtual word, every maximizing window has the selected
vector. Its selected multiplicity is the full tail count. -/
theorem selected_tail_count {w : List ℕ} {c t μ : ℕ} {F : Finset ℕ} {v : ℕ+ →₀ ℕ}
    (hF : F ⊆ Ioo 0 c) (ht : t < w.length) (hc : 1 ≤ c)
    (hper : ∀ z, entry w (z + t) = entry w z)
    (hs : IsSelectedWindow w c F (c * w.length - F.card - t) v μ) : μ = t + 1 := by
  have hA : 0 < w.length := by omega
  have heq : ∀ p ∈ maximizingWindows w c F (c * w.length - F.card - t),
      virtualSpanCount w c F (c * w.length - F.card - t) p.1 =
        cutInventory w c F 0 (c * w.length - t) := by
    intro p hp
    have hw := (mem_maximizingWindows.mp hp).1
    obtain ⟨hi, hy⟩ := (window_tail_iff hA hF ht hc).mp hw
    rw [virtualSpanCount_eq_cutInventory hw, hy]
    exact tail_inventory_const w hF ht hc hper p.1 hi
  obtain ⟨p, hp, hpv⟩ := hs.1
  have hcanon := (heq p hp).symm.trans hpv
  rw [hs.2.2, selectedWindowCount_eq_maxCount (fun p hp => (heq p hp).trans hcanon)]
  exact maxCount_tail_of_period hA hF _ ht hc hper

noncomputable def entryInventory (w : List ℕ) (x y : ℕ) : ℕ+ →₀ ℕ :=
  ∑ z ∈ Ico x y, oneSpan (entry w z)

theorem entryInventory_add (w : List ℕ) {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    entryInventory w x z = entryInventory w x y + entryInventory w y z :=
  (sum_Ico_consecutive _ hxy hyz).symm

private theorem entryInventory_one (w : List ℕ) (x : ℕ) :
    entryInventory w x (x + 1) = oneSpan (entry w x) := by
  simp [entryInventory, Nat.Ico_succ_singleton]

private theorem entryInventory_period (w : List ℕ) (t : ℕ)
    (hp : ∀ z, entry w (z + t) = entry w z) (q x : ℕ) :
    entryInventory w x (x + q * t) = entryInventory w 0 (q * t) := by
  have he : ∀ z, entry w (z + q * t) = entry w z := by
    induction q with
    | zero => simp
    | succ q ih =>
      intro z
      rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  by_cases hqt : q * t = 0
  · simp [hqt, entryInventory]
  induction x with
  | zero => rw [Nat.zero_add]
  | succ x ih =>
    have h1 := entryInventory_add w (x := x) (y := x + 1) (z := x + q * t + 1)
      (Nat.le_succ _) (by omega)
    have h2 := entryInventory_add w (x := x) (y := x + q * t) (z := x + q * t + 1)
      (by omega) (Nat.le_succ _)
    rw [entryInventory_one] at h1
    rw [entryInventory_one, he] at h2
    have hswap : entryInventory w (x + 1) (x + q * t + 1) =
        entryInventory w x (x + q * t) := by
      apply add_left_cancel (a := oneSpan (entry w x))
      rw [← h1, h2, add_comm]
    rw [show (x + 1) + q * t = x + q * t + 1 by omega]
    exact hswap.trans ih

theorem cutInventory_no_fusion (w : List ℕ) (c : ℕ) (F : Finset ℕ) {x y : ℕ}
    (hc : ∀ z, x ≤ z → z ≤ y → IsCut w.length c F z) :
    cutInventory w c F x y = entryInventory w x y := by
  unfold cutInventory entryInventory
  rw [filter_true_of_mem (fun z hz => hc z (mem_Ico.mp hz).1 (mem_Ico.mp hz).2.le)]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hz
  unfold atomLetter
  rw [nextCut_eq (Nat.lt_succ_self z) (hc z hlo hhi.le) (hc (z + 1) (by omega) hhi)
    (by intro u h₁ h₂; omega), span_one]

private theorem single_inventory_balance {w : List ℕ} {c k x y : ℕ}
    (hx : x < k * w.length) (hy : k * w.length < y) (hyN : y ≤ c * w.length) :
    cutInventory w c {k} x y +
        (oneSpan (entry w (k * w.length - 1)) + oneSpan (entry w (k * w.length))) =
      entryInventory w x y +
        oneSpan (entry w (k * w.length - 1) + entry w (k * w.length)) := by
  let K := k * w.length
  have hk : 0 < K := by unfold K; omega
  have hxl : x ≤ K - 1 := by omega
  have hyr : K + 1 ≤ y := by omega
  have hmid : K - 1 ≤ K + 1 := by omega
  have hl := cutInventory_no_fusion w c {k} (x := x) (y := K - 1)
    (fun z _ hz => isCut_single (by omega) (by omega))
  have hr := cutInventory_no_fusion w c {k} (x := K + 1) (y := y)
    (fun z hz hz' => isCut_single (by omega) (by omega))
  have hset : (Ico (K - 1) (K + 1)).filter (IsCut w.length c {k}) = {K - 1} := by
    ext z
    rw [mem_filter, mem_Ico, mem_singleton]
    constructor
    · rintro ⟨⟨hz₁, hz₂⟩, hzC⟩
      have hn := hzC.2 k (mem_singleton_self k)
      change K ≠ z at hn
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, by omega⟩, isCut_single (by omega) (by omega)⟩
  have hmiddle : cutInventory w c {k} (K - 1) (K + 1) =
      oneSpan (entry w (K - 1) + entry w K) := by
    unfold cutInventory
    rw [hset, sum_singleton]
    unfold atomLetter
    have hnext : nextCut w.length c {k} (K - 1) = K + 1 := by
      refine nextCut_eq (by omega) (isCut_single (by omega) (by omega))
        (isCut_single (by omega) (by omega)) ?_
      intro z h₁ h₂ hz
      have h := hz.2 k (mem_singleton_self k)
      change K ≠ z at h
      omega
    have hleft : span (fun z => w.getD z 0) w.length (K - 1) K = entry w (K - 1) := by
      calc
        _ = span (fun z => w.getD z 0) w.length (K - 1) (K - 1 + 1) := by
          rw [show K - 1 + 1 = K by omega]
        _ = _ := span_one _ _
    rw [hnext, span_add (A := w.length) _ (y := K) (Nat.sub_le K 1) (Nat.le_succ K),
      hleft, span_one]
  have hen : entryInventory w (K - 1) (K + 1) =
      oneSpan (entry w (K - 1)) + oneSpan (entry w K) := by
    have h0 := entryInventory_one w (K - 1)
    rw [show K - 1 + 1 = K by omega] at h0
    rw [entryInventory_add w (y := K) (by omega) (Nat.le_succ _), h0, entryInventory_one]
  rw [cutInventory_add w c {k} hxl (hmid.trans hyr), cutInventory_add w c {k} hmid hyr,
    entryInventory_add w hxl (hmid.trans hyr), entryInventory_add w hmid hyr,
    hl, hr, hmiddle, hen]
  abel

/-- At a sampled length admitting a single-fusion window, all maximizers have one vector.
Their multiplicity is the count of sampled intervals crossing the junction. -/
theorem selected_single_count {w : List ℕ} {c k t q g μ : ℕ} {v : ℕ+ →₀ ℕ}
    (hA : 0 < w.length) (hk : k ∈ Ioo 0 c)
    (hper : ∀ z, entry w (z + t) = entry w z)
    (hblock : ∀ x, span (fun i => w.getD i 0) w.length x (x + t) = g)
    (hpos : ∀ z, 0 < entry w z) (hq : 2 ≤ q * t)
    (hex : k * w.length + 1 - q * t < min (k * w.length) (c * w.length + 1 - q * t))
    (hs : IsSelectedWindow w c {k} (q * t - 1) v μ) :
    μ = min (k * w.length) (c * w.length + 1 - q * t) - (k * w.length + 1 - q * t) := by
  let A := w.length
  let L := q * t
  let K := k * A
  let N := c * A
  let e := fun i => w.getD i 0
  change 2 ≤ L at hq
  change K + 1 - L < min K (N + 1 - L) at hex
  have hex₁ : K + 1 - L < K := hex.trans_le (min_le_left _ _)
  have hex₂ : K + 1 - L < N + 1 - L := hex.trans_le (min_le_right _ _)
  have hperiodSpan (x : ℕ) : span e A x (x + L) = q * g :=
    span_mul_of_block e hblock x q
  let x₀ := K + 1 - L
  have hw₀ : IsWindow A c {k} (L - 1) x₀ (x₀ + L) := by
    have hx₀ : IsCut A c {k} x₀ := isCut_single (by dsimp [x₀]; omega) (by dsimp [x₀]; omega)
    have hy₀ : IsCut A c {k} (x₀ + L) :=
      isCut_single (by dsimp [x₀]; omega) (by dsimp [x₀]; omega)
    exact (window_single_iff hx₀ hy₀ (by omega)).mpr
      (Or.inl ⟨by dsimp [x₀]; omega, by dsimp [x₀]; omega, by omega⟩)
  have hmax : q * g ≤ windowMax e A c {k} (L - 1) := by
    rw [← hperiodSpan x₀]
    exact le_windowMax e hw₀
  have hbal (p : ℕ × ℕ) (hp : p ∈ maximizingWindows w c {k} (L - 1)) :
      virtualSpanCount w c {k} (L - 1) p.1 + (oneSpan (entry w (K - 1)) + oneSpan (entry w K)) =
        entryInventory w 0 L + oneSpan (entry w (K - 1) + entry w K) := by
    obtain ⟨hw, hsum⟩ := mem_maximizingWindows.mp hp
    have hyN : p.2 ≤ N := hw.2.1.1
    rcases (window_single_iff hw.1 hw.2.1 hw.2.2.1).mp hw with h | h
    · have hy : p.2 = p.1 + L := by omega
      rw [virtualSpanCount_eq_cutInventory hw, hy]
      have hbal := single_inventory_balance (w := w) (c := c) (k := k) h.1 h.2.1 hyN
      rw [hy, entryInventory_period w t hper q p.1] at hbal
      exact hbal
    · exfalso
      have hsp := span_add (A := A) e hw.2.2.1 (Nat.le_succ p.2)
      have hy : p.2.succ = p.1 + L := by omega
      rw [span_one, hy, hperiodSpan] at hsp
      have hS : q * g ≤ span e A p.1 p.2 := by
        change span e A p.1 p.2 = windowMax e A c {k} (L - 1) at hsum
        rwa [hsum]
      have hE : 0 < e (p.2 % A) := hpos p.2
      omega
  obtain ⟨p₀, hp₀, hv⟩ := hs.1
  have huni (p : ℕ × ℕ) (hp : p ∈ maximizingWindows w c {k} (L - 1)) :
      virtualSpanCount w c {k} (L - 1) p.1 = v := by
    have he := add_right_cancel ((hbal p hp).trans (hbal p₀ hp₀).symm)
    exact he.trans hv
  rw [hs.2.2, selectedWindowCount_eq_maxCount huni]
  exact maxCount_single hA hk e hblock hpos hq hex

private theorem single_selected_counts_contradiction {w u : List ℕ} {c d k l t g : ℕ}
    (hA : 0 < w.length) (hB : 0 < u.length) (ht : 0 < t)
    (hk : k ∈ Ioo 0 c) (hl : l ∈ Ioo 0 d) (hN : c * w.length = d * u.length)
    (hpw : ∀ z, entry w (z + t) = entry w z) (hpu : ∀ z, entry u (z + t) = entry u z)
    (hbw : ∀ x, span (fun i => w.getD i 0) w.length x (x + t) = g)
    (hbu : ∀ x, span (fun i => u.getD i 0) u.length x (x + t) = g)
    (hwp : ∀ z, 0 < entry w z) (hup : ∀ z, 0 < entry u z)
    {s r : ℕ} (hs : min (k * w.length) (c * w.length - k * w.length) = s * t)
    (hr : min (l * u.length) (d * u.length - l * u.length) = r * t) (hsr : s < r)
    (hSel : ∀ j, 0 < j → j ≤ c * w.length - 1 →
      ∃ v μ, IsSelectedWindow w c {k} j v μ ∧ IsSelectedWindow u d {l} j v μ) : False := by
  let K := k * w.length
  let J := l * u.length
  let N := c * w.length
  have hk₁ := mem_Ioo.mp hk
  have hl₁ := mem_Ioo.mp hl
  have hK₀ : w.length ≤ K := Nat.le_mul_of_pos_left _ hk₁.1
  have hJ₀ : u.length ≤ J := Nat.le_mul_of_pos_left _ hl₁.1
  have hK₁ : K + w.length ≤ N := by
    dsimp [K, N]
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hk₁.2
  have hJ₁ : J + u.length ≤ N := by
    dsimp [J, N]
    rw [hN, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hl₁.2
  change min K (N - K) = s * t at hs
  rw [← hN] at hr
  change min J (N - J) = r * t at hr
  have hrs : s * t + t ≤ r * t := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hsr
  have hs₁ : 1 ≤ s * t := by rw [← hs]; exact le_min (by omega) (by omega)
  have contradiction_at (q : ℕ) (hq : 2 ≤ q * t)
      (hexK : K + 1 - q * t < min K (N + 1 - q * t))
      (hexJ : J + 1 - q * t < min J (N + 1 - q * t))
      (hne : min K (N + 1 - q * t) - (K + 1 - q * t) ≠
        min J (N + 1 - q * t) - (J + 1 - q * t)) : False := by
    have hjN : q * t - 1 ≤ N - 1 := by
      have := hexK.trans_le (min_le_right _ _)
      omega
    obtain ⟨v, μ, hsw, hsu⟩ := hSel (q * t - 1) (by omega) hjN
    have hex' : l * u.length + 1 - q * t <
        min (l * u.length) (d * u.length + 1 - q * t) := by rwa [← hN]
    have hcw := selected_single_count hA hk hpw hbw hwp hq hexK hsw
    have hcu := selected_single_count hB hl hpu hbu hup hq hex' hsu
    rw [← hN] at hcu
    exact hne (hcw.symm.trans hcu)
  rcases Nat.lt_or_ge 1 t with ht₁ | ht₁
  · have he : (s + 1) * t = s * t + t := Nat.succ_mul s t
    exact contradiction_at (s + 1) (by rw [he]; omega) (by rw [he]; omega)
      (by rw [he]; omega) (by rw [he]; omega)
  · have ht' : t = 1 := by omega
    subst t
    simp only [mul_one] at hs hr hrs hs₁
    exact contradiction_at (s + 2) (by simp only [mul_one]; omega)
      (by simp only [mul_one]; omega) (by simp only [mul_one]; omega)
      (by simp only [mul_one]; omega)

private theorem parent_count_ge_inner {A c : ℕ} {F : Finset ℕ}
    (hA : 0 < A) (hc : 1 ≤ c) (hF : F ⊆ Ioo 0 c) : A ≤ c * A - F.card := by
  have hcard : F.card ≤ c - 1 := by simpa using card_le_card hF
  have hpart : (c - 1) * A + A = c * A := by
    have he : (c - 1).succ = c := by omega
    rw [← Nat.succ_mul, he]
  have hle : c - 1 ≤ (c - 1) * A := Nat.le_mul_of_pos_right _ hA
  omega

/-- The equal-fusion contradiction uses equality of maxima and of selected data only.
At the tail length the candidate's count saturates the source bound. In the singleton case
the selected counts themselves differ at the nearer-end sample. -/
theorem equal_fusions_selected {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hA : 0 < w.length)
    (hB : 0 < u.length) (hg : 0 < g) (hF : F ⊆ Ioo 0 b) (hH : H ⊆ Ioo 0 a)
    (he : ∑ i ∈ range w.length, w.getD i 0 = a * g)
    (hu : ∑ i ∈ range u.length, u.getD i 0 = b * g)
    (hew : ∀ z, 0 < entry w z) (heu : ∀ z, 0 < entry u z)
    (hn : b * w.length - F.card = a * u.length - H.card) (hh : 1 ≤ H.card)
    (hfh : F.card = H.card)
    (hM : ∀ j, windowMax (fun i => w.getD i 0) w.length b F j =
      windowMax (fun i => u.getD i 0) u.length a H j)
    (hSel : ∀ j, 0 < j → j ≤ b * w.length - F.card →
      ∃ v μ, IsSelectedWindow w b F j v μ ∧ IsSelectedWindow u a H j v μ) : False := by
  let e := fun i => w.getD i 0
  let v := fun i => u.getD i 0
  obtain ⟨t, hAt, hBt, hperU, -, -, hchain⟩ :=
    equal_fusions_blocks hab hb hcop hA hB hg hF hH he hu hn hh hfh
      (hM _).ge (fun j => (hM _).le)
  have ha : 2 ≤ a := by omega
  have ht : 0 < t := by
    rw [hAt] at hA
    exact Nat.pos_of_mul_pos_left hA
  have htA : t < w.length := by
    have := Nat.mul_le_mul_right t ha
    omega
  have htB : t < u.length := by
    have := Nat.mul_le_mul_right t hb
    omega
  let n := b * w.length - F.card
  have hnA : w.length ≤ n := parent_count_ge_inner hA (by omega) hF
  obtain ⟨ν, μ, hsw, hsu⟩ := hSel (n - t) (by omega) (Nat.sub_le _ _)
  have hsu' : IsSelectedWindow u a H (a * u.length - H.card - t) ν μ := by
    rwa [← hn]
  have hμ := selected_tail_count hH htB (by omega) hperU hsu'
  have hcount : t + 1 ≤ maxCount e w.length b F (n - t) := by
    rw [← hμ, hsw.2.2]
    exact maximizingCount_le ν
  have hlinear : ∀ i, i + t < w.length → e (i + t) = e i := by
    rw [hAt]
    refine equal_fusions_period ha hb ht hF hchain fun x y hw => ?_
    have hw' : IsWindow w.length b F (n - t) x y := by
      simpa only [n, hAt] using hw
    have hp := all_tail_maximize hA hF e htA (by omega) hcount hw'
    simpa only [n, hAt] using hp
  have hdiv : t ∣ w.length := by rw [hAt]; exact dvd_mul_left t a
  have hperW : ∀ z, entry w (z + t) = entry w z := virtual_period hA hdiv htA hlinear
  have hbw : ∀ x, span e w.length x (x + t) = g := by
    rw [hAt]
    exact block_span (a := a) (by omega) ht (by simpa only [hAt] using he)
      (by simpa only [entry, hAt] using hperW)
  have hbu : ∀ x, span v u.length x (x + t) = g := by
    rw [hBt]
    exact block_span (a := b) (by omega) ht (by simpa only [hBt] using hu)
      (by simpa only [entry, hBt] using hperU)
  by_cases h2 : 2 ≤ F.card
  · exact equal_fusions_two hab hb hcop ht hF hH h2 hfh
      (by simpa only [hAt] using hbw) (by simpa only [hBt] using hbu)
      (by simpa only [entry, hAt] using hew) (by simpa only [entry, hBt] using heu)
      (by simpa only [hAt, hBt] using (fun j => (hM j).symm))
  · obtain ⟨k, hkF⟩ := card_eq_one.mp (show F.card = 1 by omega)
    obtain ⟨l, hlH⟩ := card_eq_one.mp (show H.card = 1 by omega)
    subst F H
    have hk : k ∈ Ioo 0 b := hF (mem_singleton_self k)
    have hl : l ∈ Ioo 0 a := hH (mem_singleton_self l)
    have hN : b * w.length = a * u.length := by rw [hAt, hBt]; ring
    obtain ⟨s, hs₁, hsb, hs⟩ := exists_end_distance (M := w.length) hk
    obtain ⟨r, hr₁, -, hr⟩ := exists_end_distance (M := u.length) hl
    rw [show s * w.length = (s * a) * t by rw [hAt]; ring] at hs
    rw [show r * u.length = (r * b) * t by rw [hBt]; ring] at hr
    have hne : s * a ≠ r * b := by
      intro heq
      have hd : b ∣ a * s := ⟨r, by rw [mul_comm a s, heq, mul_comm]⟩
      have := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_left hd)
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · refine single_selected_counts_contradiction hA hB ht hk hl hN
        hperW hperU hbw hbu hew heu hs hr h ?_
      simpa only [card_singleton] using hSel
    · refine single_selected_counts_contradiction hB hA ht hl hk hN.symm
        hperU hperW hbu hbw heu hew hr hs h ?_
      intro j hj hjN
      rw [← hN] at hjN
      obtain ⟨ν', μ', hw', hu'⟩ := hSel j hj (by simpa only [card_singleton] using hjN)
      exact ⟨ν', μ', hu', hw'⟩

private theorem sum_getD (w : List ℕ) : ∑ i ∈ range w.length, w.getD i 0 = w.sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    exact add_comm _ _

private theorem spanWord_entry_pos (X : SkewClassInflation.ConnectedProfile)
    (L : List SkewClassInflation.ConnectedProfile) (z : ℕ) : 0 < entry (spanWord X L) z := by
  have hi := Nat.mod_lt z (show 0 < (spanWord X L).length by simp [spanWord])
  have hm : entry (spanWord X L) z ∈ spanWord X L := by
    rw [entry, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [spanWord, List.mem_reverse, List.mem_map] at hm
  obtain ⟨Y, -, hY⟩ := hm
  exact (atomSpan_pos Y).trans_eq hY

/-- The actual ribbon compositions in `lem:equal-fusions` cannot have equal cell Schur
functions if their horizontal fusion counts agree and are positive. -/
theorem equal_fusions_cellSchur_ne {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram}
    {a b g : ℕ} (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.GaugeExample.IsRibbon D) (hC : SkewGluing.GaugeExample.IsRibbon C)
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hDb : D.card = b) (hCa : C.card = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (hh : 1 ≤ (horizontalEdges C).card)
    (hfh : (horizontalEdges D).card = (horizontalEdges C).card) :
    SkewGluing.cellSchur (ω.compose D) ≠ SkewGluing.cellSchur (η.compose C) := by
  intro hSchur
  obtain ⟨X, L, hX, hin⟩ := AtomInventory.exists_atom_word (diagramProfile ω.E)
  obtain ⟨U, N, hU', hin'⟩ := AtomInventory.exists_atom_word (diagramProfile η.E)
  obtain ⟨hn, hM, hSel⟩ := window_data_of_cellSchur_eq hω hη hD hC hSchur
    X U L N hX hU' hin hin'
  have hDspan : SkewGluing.span D = b := (SkewRibbonPeriod.IsRibbon.card_eq_span hD).symm.trans hDb
  have hCspan : SkewGluing.span C = a := (SkewRibbonPeriod.IsRibbon.card_eq_span hC).symm.trans hCa
  rw [hDspan, hCspan] at hn hM hSel
  have he : ∑ i ∈ range (spanWord X L).length, (spanWord X L).getD i 0 = a * g :=
    (sum_getD _).trans ((spanWord_profile hω.1.1.1 X L hX hin).1.trans hE)
  have hu : ∑ i ∈ range (spanWord U N).length, (spanWord U N).getD i 0 = b * g :=
    (sum_getD _).trans ((spanWord_profile hη.1.1.1 U N hU' hin').1.trans hU)
  have hA : 0 < (spanWord X L).length := by simp [spanWord]
  have hB : 0 < (spanWord U N).length := by simp [spanWord]
  have hg : 0 < g := by
    have he' : 0 < ∑ i ∈ range (spanWord X L).length, (spanWord X L).getD i 0 := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hA, ?_⟩
      simpa only [entry, Nat.zero_mod] using spanWord_entry_pos X L 0
    rw [he] at he'
    exact Nat.pos_of_mul_pos_left he'
  have hF : horizontalEdges D ⊆ Ioo 0 b := hDspan ▸ horizontalEdges_subset D
  have hH : horizontalEdges C ⊆ Ioo 0 a := hCspan ▸ horizontalEdges_subset C
  exact equal_fusions_selected hab hb hcop hA hB hg hF hH he hu (spanWord_entry_pos X L)
    (spanWord_entry_pos U N) hn hh hfh hM hSel

end SkewPeriodComparison.FusedWindowAssembly
