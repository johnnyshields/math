/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals/Ideal.lean (hop-history model for the chronological departure colors)
import SkewParityWord.Intervals.Hops

/-!
# Interval ideals and the histories between them

Formalizes the correspondence of `prop:extensions` in «Finite histories and interval ideals»
(`sec:intervals`) for an arbitrary lower ideal `U` of intervals of the frame: the histories from
the state of a subideal `J` to the state of `U` are in bijection, by departure slot, with the
linear extensions of `U \ J`, an interval contributing the parity of its length.

An interval `[i, i + j - 1]` is recorded as the pair `(i, j)` of its start and its length.  The
`j`-th hop of the particle starting at `2 i` departs the slot `2 i + j - 1`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-! ## Intervals, ideals and linear extensions -/

/-- An interval `[i, i + j - 1]`, recorded as `(i, j)`. -/
abbrev Ivl : Type := ℕ × ℕ

/-- Containment `a ⊆ b` of intervals. -/
def Ivl.sub (a b : Ivl) : Prop := b.1 ≤ a.1 ∧ a.1 + a.2 ≤ b.1 + b.2

/-- Strict containment. -/
def Ivl.ssub (a b : Ivl) : Prop := Ivl.sub a b ∧ a ≠ b

/-- A lower ideal of the nonempty intervals under inclusion. -/
def IsLowerIdeal (J : Finset Ivl) : Prop := ∀ a ∈ J, ∀ b : Ivl, 0 < b.2 → Ivl.sub b a → b ∈ J

/-- A linear extension of a finite set of intervals: a listing without repetition in which no
element is followed by a strictly smaller one. -/
def IsLinExt (J : Finset Ivl) (L : List Ivl) : Prop :=
  L.Nodup ∧ L.toFinset = J ∧ L.Pairwise fun a b ↦ ¬ Ivl.ssub b a

open Classical in
/-- The finite set of linear extensions. -/
noncomputable def linExts (J : Finset Ivl) : Finset (List Ivl) :=
  J.toList.permutations.toFinset.filter (IsLinExt J)

/-- An interval contributes the parity of its length: odd length `O`, even length `E`. -/
def parityWord (L : List Ivl) : List Letter :=
  L.map fun a ↦ if a.2 % 2 = 1 then Letter.O else Letter.E

/-- The state occupied after the intervals of `J` have been taken: the particle starting at `2 i`
sits at `2 i` plus the number of intervals of `J` starting at `i`. -/
def stateOfIdeal (N : ℕ) (J : Finset Ivl) : Finset ℕ :=
  (range (N + 1)).image fun i ↦ 2 * i + (J.filter fun a ↦ a.1 = i).card

/-- The number of intervals of `J` starting at `i`. -/
def mJ (J : Finset Ivl) (i : ℕ) : ℕ := (J.filter fun a ↦ a.1 = i).card

/-- The position `2 i + m_i` of the `i`-th particle after the intervals of `J`. -/
def cJ (J : Finset Ivl) (i : ℕ) : ℕ := 2 * i + mJ J i

theorem stateOfIdeal_eq (N : ℕ) (J : Finset Ivl) : stateOfIdeal N J = st N (cJ J) := rfl

/-- The departure slot of the hop that the interval `(i, j)` stands for. -/
def hOf (a : Ivl) : ℕ := 2 * a.1 + a.2 - 1

/-- A lower ideal of nonempty intervals contained in the frame `[0, N]`. -/
def FrameIdeal (N : ℕ) (J : Finset Ivl) : Prop :=
  IsLowerIdeal J ∧ ∀ a ∈ J, 1 ≤ a.2 ∧ a.1 + a.2 ≤ N + 1

variable {N : ℕ} {J U : Finset Ivl}

theorem Ivl.ssub_length_lt {a b : Ivl} (h : Ivl.ssub b a) : b.2 < a.2 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hlt
  apply h3
  ext <;> omega

theorem mem_linExts {V : Finset Ivl} {L : List Ivl} : L ∈ linExts V ↔ IsLinExt V L := by
  classical
  unfold linExts
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    rw [List.perm_ext_iff_of_nodup h.1 (Finset.nodup_toList V)]
    intro x
    rw [Finset.mem_toList, ← h.2.1, List.mem_toFinset]

/-! ## Linear extensions by their first element -/

theorem isLinExt_nil {V : Finset Ivl} : IsLinExt V [] ↔ V = ∅ := by
  unfold IsLinExt
  simp [eq_comm]

theorem isLinExt_cons {V : Finset Ivl} {a : Ivl} {L : List Ivl} :
    IsLinExt V (a :: L) ↔
      a ∈ V ∧ (∀ b ∈ V, b ≠ a → ¬ Ivl.ssub b a) ∧ IsLinExt (V.erase a) L := by
  unfold IsLinExt
  simp only [List.nodup_cons, List.toFinset_cons, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hnot, hnd⟩, hV, hpw, hpw'⟩
    have hmem : a ∈ V := hV ▸ mem_insert_self _ _
    refine ⟨hmem, ?_, hnd, ?_, hpw'⟩
    · intro b hb hne
      have : b ∈ insert a L.toFinset := hV ▸ hb
      rw [mem_insert, List.mem_toFinset] at this
      rcases this with rfl | h
      · exact absurd rfl hne
      · exact hpw b h
    · rw [← hV, erase_insert (by simpa using hnot)]
  · rintro ⟨hmem, hmin, hnd, hV, hpw⟩
    have hnot : a ∉ L := by
      intro h
      have : a ∈ V.erase a := hV ▸ List.mem_toFinset.2 h
      simp at this
    refine ⟨⟨hnot, hnd⟩, ?_, ?_, hpw⟩
    · rw [hV, insert_erase hmem]
    · intro b hb
      have : b ∈ V.erase a := hV ▸ List.mem_toFinset.2 hb
      rw [mem_erase] at this
      exact hmin b this.2 this.1

/-! ## The structure of a lower ideal of the frame -/

theorem FrameIdeal.filter_start (hJ : FrameIdeal N J) (i : ℕ) :
    J.filter (fun a ↦ a.1 = i) = (Icc 1 (mJ J i)).image fun j ↦ (i, j) := by
  have hsub : J.filter (fun a ↦ a.1 = i) ⊆ (Icc 1 (mJ J i)).image fun j ↦ (i, j) := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨haJ, rfl⟩ := ha
    have hpos := (hJ.2 a haJ).1
    have hle : a.2 ≤ mJ J a.1 := by
      have : (Icc 1 a.2).image (fun j ↦ (a.1, j)) ⊆ J.filter (fun b ↦ b.1 = a.1) := by
        intro b hb
        rw [mem_image] at hb
        obtain ⟨j, hj, rfl⟩ := hb
        rw [mem_Icc] at hj
        rw [mem_filter]
        exact ⟨hJ.1 a haJ (a.1, j) (by simp; omega) ⟨le_rfl, by simp; omega⟩, rfl⟩
      have := card_le_card this
      rw [card_image_of_injective _ (fun x y h ↦ by simpa using h)] at this
      simpa [mJ] using this
    rw [mem_image]
    exact ⟨a.2, mem_Icc.2 ⟨hpos, hle⟩, rfl⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_image_of_injective _ (fun x y h ↦ by simpa using h)]
  simp [mJ]

theorem FrameIdeal.mem_iff (hJ : FrameIdeal N J) {a : Ivl} :
    a ∈ J ↔ 1 ≤ a.2 ∧ a.2 ≤ mJ J a.1 := by
  constructor
  · intro ha
    have : a ∈ J.filter (fun b ↦ b.1 = a.1) := mem_filter.2 ⟨ha, rfl⟩
    rw [hJ.filter_start, mem_image] at this
    obtain ⟨j, hj, hja⟩ := this
    have hj2 : a.2 = j := (congrArg Prod.snd hja).symm
    rw [hj2]
    simpa [mem_Icc] using hj
  · rintro ⟨h1, h2⟩
    have : a ∈ (Icc 1 (mJ J a.1)).image fun j ↦ (a.1, j) :=
      mem_image.2 ⟨a.2, mem_Icc.2 ⟨h1, h2⟩, rfl⟩
    rw [← hJ.filter_start] at this
    exact (mem_filter.1 this).1

theorem FrameIdeal.start_le (hJ : FrameIdeal N J) {a : Ivl} (ha : a ∈ J) : a.1 ≤ N := by
  have := hJ.2 a ha
  omega

theorem FrameIdeal.mem_iff_le (hJ : FrameIdeal N J) {a : Ivl} :
    a ∈ J ↔ a.1 ≤ N ∧ 1 ≤ a.2 ∧ a.2 ≤ mJ J a.1 := by
  constructor
  · intro ha
    exact ⟨hJ.start_le ha, hJ.mem_iff.1 ha⟩
  · rintro ⟨h0, h1, h2⟩
    exact hJ.mem_iff.2 ⟨h1, h2⟩

theorem FrameIdeal.cfg (hJ : FrameIdeal N J) : Cfg N (cJ J) := by
  intro i hi
  unfold cJ
  by_cases h2 : 2 ≤ mJ J i
  · have hmem : (i, mJ J i) ∈ J := hJ.mem_iff.2 ⟨by simp; omega, by simp⟩
    have := hJ.1 _ hmem (i + 1, mJ J i - 1) (by simp; omega) ⟨by simp, by simp; omega⟩
    have := (hJ.mem_iff.1 this).2
    simp only at this
    omega
  · omega

theorem FrameIdeal.mJ_le (hJ : FrameIdeal N J) {i : ℕ} (hi : i ≤ N) : mJ J i + i ≤ N + 1 := by
  by_cases h : mJ J i = 0
  · omega
  · have : (i, mJ J i) ∈ J := hJ.mem_iff.2 ⟨by simp; omega, by simp⟩
    have := (hJ.2 _ this).2
    simp only at this
    omega

theorem FrameIdeal.subset_iff (hJ : FrameIdeal N J) (hU : FrameIdeal N U) :
    J ⊆ U ↔ ∀ i, i ≤ N → mJ J i ≤ mJ U i := by
  constructor
  · intro h i _
    rw [mJ, mJ]
    exact card_le_card (filter_subset_filter _ h)
  · intro h a ha
    rw [hU.mem_iff]
    have := hJ.mem_iff.1 ha
    exact ⟨this.1, this.2.trans (h _ (hJ.start_le ha))⟩

theorem FrameIdeal.eq_of_mJ_eq (hJ : FrameIdeal N J) (hU : FrameIdeal N U)
    (h : ∀ i, i ≤ N → mJ J i = mJ U i) : J = U :=
  Finset.Subset.antisymm ((hJ.subset_iff hU).2 fun i hi ↦ (h i hi).le)
    ((hU.subset_iff hJ).2 fun i hi ↦ (h i hi).ge)

/-! ## Adjoining a minimal interval -/

/-- The interval `a` can be adjoined to `J`: it is new, inside the frame, and both of its
immediate subintervals are present. -/
structure AddOk (N : ℕ) (J : Finset Ivl) (a : Ivl) : Prop where
  notMem : a ∉ J
  pos : 1 ≤ a.2
  frame : a.1 + a.2 ≤ N + 1
  left : 1 < a.2 → (a.1, a.2 - 1) ∈ J
  right : 1 < a.2 → (a.1 + 1, a.2 - 1) ∈ J

theorem AddOk.snd_eq (hJ : FrameIdeal N J) {a : Ivl} (h : AddOk N J a) : a.2 = mJ J a.1 + 1 := by
  have h1 := h.notMem
  rw [hJ.mem_iff] at h1
  by_cases h2 : 1 < a.2
  · have := (hJ.mem_iff.1 (h.left h2)).2
    simp only at this
    have := h.pos
    omega
  · have := h.pos
    omega

theorem AddOk.start_le {a : Ivl} (h : AddOk N J a) : a.1 ≤ N := by
  have := h.pos; have := h.frame; omega

theorem AddOk.frameIdeal (hJ : FrameIdeal N J) {a : Ivl} (h : AddOk N J a) :
    FrameIdeal N (insert a J) := by
  have hsnd := h.snd_eq hJ
  refine ⟨?_, ?_⟩
  · intro x hx b hb hbx
    rw [mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · by_cases hba : b = x
      · exact Or.inl hba
      · right
        obtain ⟨h1, h2⟩ := hbx
        by_cases hi : b.1 = x.1
        · rw [hJ.mem_iff]
          refine ⟨hb, ?_⟩
          have : b.2 ≠ x.2 := fun h ↦ hba (Prod.ext hi h)
          rw [hi]
          omega
        · have hlt : x.1 < b.1 := by omega
          have hx1 : 1 < x.2 := by omega
          have := hJ.1 _ (h.right hx1) b hb ⟨by simp; omega, by simp; omega⟩
          exact this
    · exact Or.inr (hJ.1 x hx b hb hbx)
  · intro x hx
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨h.pos, h.frame⟩
    · exact hJ.2 x hx

theorem mJ_insert {a : Ivl} (h : AddOk N J a) (i : ℕ) :
    mJ (insert a J) i = if i = a.1 then mJ J i + 1 else mJ J i := by
  unfold mJ
  rw [filter_insert]
  by_cases hi : i = a.1
  · subst hi
    simp only [ite_true]
    rw [card_insert_of_notMem]
    simp [h.notMem]
  · have : ¬ a.1 = i := fun h ↦ hi h.symm
    simp [this, hi]

theorem cJ_insert {a : Ivl} (h : AddOk N J a) :
    cJ (insert a J) = bump (cJ J) a.1 := by
  funext i
  unfold cJ SkewParityWord.bump
  rw [mJ_insert h]
  by_cases hi : i = a.1
  · subst hi; simp; omega
  · simp [hi]

theorem AddOk.hOf_eq (hJ : FrameIdeal N J) {a : Ivl} (h : AddOk N J a) :
    hOf a = cJ J a.1 := by
  unfold hOf cJ
  have := h.snd_eq hJ
  omega

theorem AddOk.canHop (hJ : FrameIdeal N J) {a : Ivl} (h : AddOk N J a) :
    a.1 = N ∨ cJ J a.1 + 1 < cJ J (a.1 + 1) := by
  by_cases hN : a.1 = N
  · exact Or.inl hN
  · right
    have hsnd := h.snd_eq hJ
    unfold cJ
    by_cases hm : mJ J a.1 = 0
    · omega
    · have := (hJ.mem_iff.1 (h.right (by omega))).2
      simp only at this
      omega

theorem addOk_of_canHop (hJ : FrameIdeal N J) {i : ℕ}
    (hcan : i = N ∨ cJ J i + 1 < cJ J (i + 1)) (hfr : i + mJ J i + 1 ≤ N + 1) :
    AddOk N J (i, mJ J i + 1) := by
  refine ⟨?_, by simp, by simp; omega, ?_, ?_⟩
  · rw [hJ.mem_iff]; simp
  · intro h
    exact hJ.mem_iff.2 ⟨by simp; omega, by simp⟩
  · intro h
    simp only [Nat.add_sub_cancel]
    rw [hJ.mem_iff]
    refine ⟨by simp; omega, ?_⟩
    simp only
    rcases hcan with rfl | hlt
    · omega
    · unfold cJ at hlt; omega

theorem addOk_of_minimal (hU : FrameIdeal N U) {a : Ivl}
    (ha : a ∈ U \ J) (hmin : ∀ b ∈ U \ J, b ≠ a → ¬ Ivl.ssub b a) : AddOk N J a := by
  rw [mem_sdiff] at ha
  obtain ⟨haU, haJ⟩ := ha
  have hfr := hU.2 a haU
  refine ⟨haJ, hfr.1, hfr.2, ?_, ?_⟩
  · intro h1
    by_contra hnot
    have hb : (a.1, a.2 - 1) ∈ U :=
      hU.1 a haU _ (by simp; omega) ⟨le_rfl, by simp⟩
    refine hmin _ (mem_sdiff.2 ⟨hb, hnot⟩) ?_ ⟨⟨le_rfl, by simp⟩, ?_⟩
    · intro h; have := congrArg Prod.snd h; simp at this; omega
    · intro h; have := congrArg Prod.snd h; simp at this; omega
  · intro h1
    by_contra hnot
    have hb : (a.1 + 1, a.2 - 1) ∈ U :=
      hU.1 a haU _ (by simp; omega) ⟨by simp, by simp; omega⟩
    refine hmin _ (mem_sdiff.2 ⟨hb, hnot⟩) ?_ ⟨⟨by simp, by simp; omega⟩, ?_⟩
    · intro h; have := congrArg Prod.snd h; simp at this; omega
    · intro h; have := congrArg Prod.snd h; simp at this; omega

theorem minimal_of_addOk (hU : FrameIdeal N U) (hJ : FrameIdeal N J) {a : Ivl}
    (h : AddOk N J a) (b : Ivl) (hb : b ∈ U \ J) (hne : b ≠ a) : ¬ Ivl.ssub b a := by
  intro hs
  rw [mem_sdiff] at hb
  have hins := h.frameIdeal hJ
  have hbpos := (hU.2 b hb.1).1
  have := hins.1 a (mem_insert_self _ _) b (by omega) hs.1
  rw [mem_insert] at this
  rcases this with h' | h'
  · exact hne h'
  · exact hb.2 h'

/-! ## Histories and linear extensions -/

theorem IsLinExt.mem {V : Finset Ivl} {L : List Ivl} (h : IsLinExt V L) {a : Ivl} (ha : a ∈ L) :
    a ∈ V := h.2.1 ▸ List.mem_toFinset.2 ha

theorem hOf_letter {a : Ivl} (h : 1 ≤ a.2) :
    letterOf (hOf a) = if a.2 % 2 = 1 then Letter.O else Letter.E := by
  unfold letterOf hOf
  by_cases h1 : a.2 % 2 = 1
  · have : (2 * a.1 + a.2 - 1) % 2 = 0 := by omega
    simp [this, h1]
  · have : (2 * a.1 + a.2 - 1) % 2 = 1 := by omega
    simp [this, h1]

theorem map_letterOf_hOf {L : List Ivl} (hL : ∀ a ∈ L, 1 ≤ a.2) :
    (L.map hOf).map letterOf = parityWord L := by
  unfold parityWord
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  exact hOf_letter (hL a ha)

theorem hist_of_linExt (hU : FrameIdeal N U) (L : List Ivl) (J : Finset Ivl)
    (hJ : FrameIdeal N J) (hJU : J ⊆ U) (hL : IsLinExt (U \ J) L) :
    IsHist (stateOfIdeal N J) (L.map hOf) (stateOfIdeal N U) := by
  induction L generalizing J with
  | nil =>
    rw [isLinExt_nil] at hL
    have : J = U := Finset.Subset.antisymm hJU (sdiff_eq_empty_iff_subset.1 hL)
    subst this
    exact rfl
  | cons a L ih =>
    rw [isLinExt_cons] at hL
    obtain ⟨haUJ, hmin, hL'⟩ := hL
    have hadd := addOk_of_minimal hU haUJ hmin
    have haU : a ∈ U := (mem_sdiff.1 haUJ).1
    have hJ' := hadd.frameIdeal hJ
    have hsub : insert a J ⊆ U := insert_subset haU hJU
    rw [← sdiff_insert] at hL'
    have hih := ih (insert a J) hJ' hsub hL'
    have hmov : hOf a ∈ movable (st N (cJ J)) := by
      rw [hadd.hOf_eq hJ]
      exact (mem_movable_st hJ.cfg hadd.start_le).2 (hadd.canHop hJ)
    refine ⟨hmov, ?_⟩
    rw [stateOfIdeal_eq, hadd.hOf_eq hJ, hop_st hJ.cfg hadd.start_le
      (by rw [← hadd.hOf_eq hJ]; exact (mem_filter.1 hmov).2)]
    rw [stateOfIdeal_eq, cJ_insert hadd] at hih
    exact hih

theorem linExt_of_hist (hU : FrameIdeal N U) (hs : List ℕ) (J : Finset Ivl)
    (hJ : FrameIdeal N J) (hJU : J ⊆ U) (h : IsHist (stateOfIdeal N J) hs (stateOfIdeal N U)) :
    ∃! L : List Ivl, IsLinExt (U \ J) L ∧ L.map hOf = hs := by
  induction hs generalizing J with
  | nil =>
    have h' : st N (cJ J) = st N (cJ U) := h
    have hJU' : J = U := by
      apply hJ.eq_of_mJ_eq hU
      intro i hi
      have := (st_eq_iff hJ.cfg hU.cfg).1 h' i hi
      unfold cJ at this
      omega
    refine ⟨[], ⟨isLinExt_nil.2 (by simp [hJU']), rfl⟩, ?_⟩
    rintro L ⟨_, hL⟩
    exact List.map_eq_nil_iff.1 hL
  | cons s hs ih =>
    obtain ⟨hmov, hrest⟩ := h
    rw [stateOfIdeal_eq] at hmov hrest
    obtain ⟨i, hi, rfl⟩ := exists_of_mem_movable_st hmov
    have hcan := (mem_movable_st hJ.cfg hi).1 hmov
    have hfree : cJ J i + 1 ∉ st N (cJ J) := (mem_filter.1 hmov).2
    rw [hop_st hJ.cfg hi hfree, stateOfIdeal_eq] at hrest
    have hdom := IsHist.le_of_st (hJ.cfg.bump hi hcan) hU.cfg hrest i hi
    have hdom' : mJ J i + 1 ≤ mJ U i := by
      unfold SkewParityWord.bump at hdom
      simp only [Function.update_self] at hdom
      unfold cJ at hdom
      omega
    have hfr : i + mJ J i + 1 ≤ N + 1 := by
      have := hU.mJ_le hi
      omega
    have hadd := addOk_of_canHop hJ hcan hfr
    have haU : (i, mJ J i + 1) ∈ U := hU.mem_iff.2 ⟨by simp, by simpa using hdom'⟩
    have hJ' := hadd.frameIdeal hJ
    have hsub : insert (i, mJ J i + 1) J ⊆ U := insert_subset haU hJU
    have haUJ : (i, mJ J i + 1) ∈ U \ J := mem_sdiff.2 ⟨haU, hadd.notMem⟩
    have hrest' : IsHist (stateOfIdeal N (insert (i, mJ J i + 1) J)) hs (stateOfIdeal N U) := by
      rw [stateOfIdeal_eq, cJ_insert hadd]
      exact hrest
    obtain ⟨L', ⟨hL', hmap⟩, huniq⟩ := ih _ hJ' hsub hrest'
    refine ⟨(i, mJ J i + 1) :: L', ⟨?_, ?_⟩, ?_⟩
    · rw [isLinExt_cons]
      refine ⟨haUJ, minimal_of_addOk hU hJ hadd, ?_⟩
      rw [← sdiff_insert]
      exact hL'
    · simp only [List.map_cons, hmap, hadd.hOf_eq hJ]
    · rintro L'' ⟨hL'', hmap''⟩
      cases L'' with
      | nil => simp at hmap''
      | cons a'' L3 =>
        rw [isLinExt_cons] at hL''
        obtain ⟨ha''UJ, hmin'', hL3⟩ := hL''
        have hadd'' := addOk_of_minimal hU ha''UJ hmin''
        simp only [List.map_cons, List.cons.injEq] at hmap''
        have hcj : cJ J a''.1 = cJ J i := by rw [← hadd''.hOf_eq hJ]; exact hmap''.1
        have h1 : a''.1 = i := hJ.cfg.inj hadd''.start_le hi hcj
        have h2 : a''.2 = mJ J i + 1 := by rw [hadd''.snd_eq hJ, h1]
        have ha'' : a'' = (i, mJ J i + 1) := Prod.ext h1 h2
        subst ha''
        rw [← sdiff_insert] at hL3
        have := huniq L3 ⟨hL3, hmap''.2⟩
        rw [this]

theorem stateOfIdeal_empty (N : ℕ) : stateOfIdeal N ∅ = ground N := by
  unfold stateOfIdeal ground
  simp

theorem histCount_stateOfIdeal (hU : FrameIdeal N U) {J : Finset Ivl} (hJ : FrameIdeal N J)
    (hJU : J ⊆ U) (w : List Letter) :
    histCount w (stateOfIdeal N J) (stateOfIdeal N U) =
      ((linExts (U \ J)).filter fun L ↦ parityWord L = w).card := by
  rw [← card_histSet]
  symm
  apply Finset.card_bij (fun L _ ↦ L.map hOf)
  · intro L hL
    rw [mem_filter, mem_linExts] at hL
    rw [mem_histSet]
    refine ⟨hist_of_linExt hU L J hJ hJU hL.1, ?_⟩
    rw [map_letterOf_hOf, hL.2]
    intro a ha
    exact (hU.2 a (mem_sdiff.1 (hL.1.mem ha)).1).1
  · intro L1 h1 L2 h2 heq
    rw [mem_filter, mem_linExts] at h1 h2
    obtain ⟨L, _, huniq⟩ :=
      linExt_of_hist hU (L1.map hOf) J hJ hJU (hist_of_linExt hU L1 J hJ hJU h1.1)
    rw [huniq L1 ⟨h1.1, rfl⟩, huniq L2 ⟨h2.1, heq.symm⟩]
  · intro hs hhs
    rw [mem_histSet] at hhs
    obtain ⟨L, ⟨hL, hm⟩, _⟩ := linExt_of_hist hU hs J hJ hJU hhs.1
    refine ⟨L, ?_, hm⟩
    rw [mem_filter, mem_linExts]
    refine ⟨hL, ?_⟩
    rw [← map_letterOf_hOf, hm, hhs.2]
    intro a ha
    exact (hU.2 a (mem_sdiff.1 (hL.mem ha)).1).1

/-- The character of a subideal `D` of the ideal of a frame, as a count of linear extensions. -/
theorem histCount_stateOfIdeal_ground {N : ℕ} {D : Finset Ivl} (hD : FrameIdeal N D)
    (w : List Letter) :
    histCount w (ground N) (stateOfIdeal N D) =
      ((linExts D).filter fun L ↦ parityWord L = w).card := by
  have hJ : FrameIdeal N (∅ : Finset Ivl) :=
    ⟨fun a ha ↦ by simp at ha, fun a ha ↦ by simp at ha⟩
  have := histCount_stateOfIdeal hD hJ (Finset.empty_subset _) w
  rwa [Finset.sdiff_empty, stateOfIdeal_empty] at this


/-- `prop:extensions`, first sentence, for a pair of ideals: the linear extensions of `U \ J` are
in bijection with the histories from the state of `J` to the state of `U`, matching the parity
word. -/
theorem extensionsEquiv (hU : FrameIdeal N U) {J : Finset Ivl} (hJ : FrameIdeal N J)
    (hJU : J ⊆ U) :
    ∃ e : {L : List Ivl // L ∈ linExts (U \ J)} ≃
        {hs : List ℕ // IsHist (stateOfIdeal N J) hs (stateOfIdeal N U)},
      ∀ L, (e L).1.map letterOf = parityWord L.1 := by
  have hmem : ∀ L : {L : List Ivl // L ∈ linExts (U \ J)},
      IsHist (stateOfIdeal N J) (L.1.map hOf) (stateOfIdeal N U) := fun L ↦
    hist_of_linExt hU L.1 J hJ hJU (mem_linExts.1 L.2)
  have hbij : Function.Bijective (fun L : {L : List Ivl // L ∈ linExts (U \ J)} ↦
      (⟨L.1.map hOf, hmem L⟩ :
        {hs : List ℕ // IsHist (stateOfIdeal N J) hs (stateOfIdeal N U)})) := by
    constructor
    · intro L1 L2 h
      have h' : L1.1.map hOf = L2.1.map hOf := congrArg Subtype.val h
      obtain ⟨L, _, huniq⟩ := linExt_of_hist hU (L1.1.map hOf) J hJ hJU (hmem L1)
      exact Subtype.ext ((huniq L1.1 ⟨mem_linExts.1 L1.2, rfl⟩).trans
        (huniq L2.1 ⟨mem_linExts.1 L2.2, h'.symm⟩).symm)
    · rintro ⟨hs, hhs⟩
      obtain ⟨L, ⟨hL, hm⟩, _⟩ := linExt_of_hist hU hs J hJ hJU hhs
      exact ⟨⟨L, mem_linExts.2 hL⟩, Subtype.ext hm⟩
  refine ⟨Equiv.ofBijective _ hbij, ?_⟩
  intro L
  change (L.1.map hOf).map letterOf = parityWord L.1
  rw [map_letterOf_hOf]
  intro a ha
  exact (hU.2 a (mem_sdiff.1 ((mem_linExts.1 L.2).mem ha)).1).1

end SkewParityWord
