/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals.lean (hop-history model for the chronological departure colors)
import SkewParityWord.Basic
import SkewParityWord.Intervals.Sorted
import SkewParityWord.Intervals.Target
import SkewParityWord.Intervals.Hops
import SkewParityWord.Intervals.Ideal
import SkewParityWord.Intervals.Reflection

/-!
# Finite histories and interval ideals

Formalizes `shields-2026-skew-parity-word.tex`, «Finite histories and interval ideals»
(`sec:intervals`): the displacements `d_i = b_i - 2 i` of the sorted target, the lower ideal of
intervals they define, `prop:extensions`, the bidegree `eq:bidegree`, and the half-turn.

An interval `[i, i + j - 1]` is recorded as the pair `(i, j)` of its start and its length.  The
sorted target and its displacements are in `SkewParityWord.Intervals.Target`, the particle
configurations in `SkewParityWord.Intervals.Hops`, and the correspondence of histories with
linear extensions of an arbitrary ideal in `SkewParityWord.Intervals.Ideal`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-! ## The interval ideal -/

/-- The ideal `𝓘_B = {[i, i + j - 1] : i ∈ I, 1 ≤ j ≤ d_i}`. -/
noncomputable def FlagPair.ideal (F : FlagPair N r) : Finset Ivl :=
  (range (N + 1)).biUnion fun i ↦ (Icc 1 (F.disp i)).image fun j ↦ (i, j)

theorem FlagPair.mem_ideal {F : FlagPair N r} {a : Ivl} :
    a ∈ F.ideal ↔ a.1 ≤ N ∧ 1 ≤ a.2 ∧ a.2 ≤ F.disp a.1 := by
  unfold FlagPair.ideal
  simp only [mem_biUnion, mem_range, mem_image, mem_Icc]
  constructor
  · rintro ⟨i, hi, j, ⟨h1, h2⟩, rfl⟩
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a.1, by omega, a.2, ⟨h2, h3⟩, rfl⟩

theorem FlagPair.ideal_isLowerIdeal (F : FlagPair N r) : IsLowerIdeal F.ideal := by
  intro a ha b hb hba
  rw [FlagPair.mem_ideal] at ha ⊢
  obtain ⟨h1, h2, h3⟩ := ha
  obtain ⟨hb1, hb2⟩ := hba
  have hle := F.disp_le (i := a.1) h1
  have hi' : b.1 ≤ N := by omega
  have := F.disp_le_add (i := a.1) (i' := b.1) hb1 hi'
  exact ⟨hi', hb, by omega⟩

theorem FlagPair.frameIdeal (F : FlagPair N r) : FrameIdeal N F.ideal := by
  refine ⟨F.ideal_isLowerIdeal, ?_⟩
  intro a ha
  have := F.mem_ideal.1 ha
  have := F.disp_le (i := a.1) this.1
  have := F.mem_ideal.1 ha
  omega

theorem FlagPair.mJ_ideal (F : FlagPair N r) {i : ℕ} (hi : i ≤ N) : mJ F.ideal i = F.disp i := by
  unfold mJ
  have : F.ideal.filter (fun a ↦ a.1 = i) = (Icc 1 (F.disp i)).image fun j ↦ (i, j) := by
    ext a
    simp only [mem_filter, FlagPair.mem_ideal, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨_, h2, h3⟩, rfl⟩
      exact ⟨a.2, ⟨h2, h3⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨hi, h1, h2⟩, rfl⟩
  rw [this, card_image_of_injective _ (fun x y h ↦ by simpa using h)]
  simp

theorem FlagPair.cfg_disp (F : FlagPair N r) : Cfg N (fun i ↦ 2 * i + F.disp i) := by
  intro i hi
  have h1 := F.two_mul_add_disp (i := i) (by omega)
  have h2 := F.two_mul_add_disp (i := i + 1) (by omega)
  have h3 := F.b_lt_b (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.lt_def])
  change 2 * i + F.disp i < 2 * (i + 1) + F.disp (i + 1)
  omega

theorem FlagPair.stateOfIdeal_ideal (F : FlagPair N r) : stateOfIdeal N F.ideal = F.target := by
  rw [F.target_eq_image_disp, stateOfIdeal_eq]
  unfold st
  apply Finset.image_congr
  intro i hi
  simp only [coe_range, Set.mem_Iio] at hi
  unfold cJ
  rw [F.mJ_ideal (by omega)]

/-! ## Linear extensions and histories -/

/-- `prop:extensions`, first sentence: linear extensions of `𝓘_B` are in bijection with the
histories from `G` to `B`, matching the parity word. -/
theorem extensions_equiv (F : FlagPair N r) :
    ∃ e : {L : List Ivl // L ∈ linExts F.ideal} ≃
        {hs : List ℕ // IsHist (ground N) hs F.target},
      ∀ L, (e L).1.map letterOf = parityWord L.1 := by
  have hJ : FrameIdeal N (∅ : Finset Ivl) := ⟨fun a ha ↦ by simp at ha, fun a ha ↦ by simp at ha⟩
  have := extensionsEquiv F.frameIdeal hJ (empty_subset _)
  rwa [sdiff_empty, stateOfIdeal_empty, F.stateOfIdeal_ideal] at this

/-- The character as a count of linear extensions with a given parity word. -/
theorem FlagPair.C_eq_card_linExts (F : FlagPair N r) (w : List Letter) :
    F.C w = ((linExts F.ideal).filter fun L ↦ parityWord L = w).card := by
  have := histCount_stateOfIdeal_ground F.frameIdeal w
  rwa [F.stateOfIdeal_ideal] at this

/-! ## Subideals give weak flag pairs -/

/-- Every lower ideal of the frame is the interval ideal of a weak flag pair in that frame, whose
target is the state of the ideal. -/
theorem exists_flagPair_of_frameIdeal {J : Finset Ivl} (hJ : FrameIdeal N J) :
    ∃ (r' : ℕ) (F' : FlagPair N r'), F'.target = stateOfIdeal N J ∧ F'.ideal = J := by
  have hcfg := hJ.cfg
  set S := stateOfIdeal N J with hSdef
  have hS : S = st N (cJ J) := rfl
  have hSsub : ∀ s ∈ S, s < 2 * N + 2 := by
    intro s hs
    rw [hS, mem_st] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    have := hJ.mJ_le hi
    unfold cJ
    omega
  set X' : Finset ℕ := (range (N + 1)).filter (fun x ↦ 2 * x ∈ S) with hX'
  set Y' : Finset ℕ := (range (N + 1)).filter (fun t ↦ 2 * t + 1 ∉ S) with hY'
  have hXI : X' ⊆ range (N + 1) := filter_subset _ _
  have hYI : Y' ⊆ range (N + 1) := filter_subset _ _
  have htgt : tgt N X' Y' = S := by
    ext s
    rw [mem_tgt]
    constructor
    · rintro (⟨h0, hx⟩ | ⟨h1, hle, hy⟩)
      · rw [hX', mem_filter] at hx
        have : s = 2 * (s / 2) := by omega
        rw [this]; exact hx.2
      · have : ¬ (s / 2 ∈ Y') := hy
        rw [hY', mem_filter] at this
        have h2 : 2 * (s / 2) + 1 ∈ S := by
          by_contra hh
          exact this ⟨by rw [mem_range]; omega, hh⟩
        have : s = 2 * (s / 2) + 1 := by omega
        rw [this]; exact h2
    · intro hs
      have hlt := hSsub s hs
      by_cases h0 : s % 2 = 0
      · left
        refine ⟨h0, ?_⟩
        rw [hX', mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        have : 2 * (s / 2) = s := by omega
        rw [this]; exact hs
      · right
        refine ⟨by omega, by omega, ?_⟩
        rw [hY', mem_filter, mem_range]
        rintro ⟨_, hh⟩
        apply hh
        have : 2 * (s / 2) + 1 = s := by omega
        rw [this]; exact hs
  have hcardS : S.card = N + 1 := card_st hcfg
  have hcard : Y'.card = X'.card := by
    have := card_tgt (N := N) (X := X') hYI
    rw [htgt, hcardS] at this
    have := card_le_card hYI
    rw [card_range] at this
    omega
  have hH : ∀ j, 0 ≤ hgt X' Y' j := by
    intro j
    by_cases hj : j ≤ N
    · have h1 := card_tgt_lt_even (X := X') (Y := Y') hj
      rw [htgt] at h1
      have h2 : (S.filter (· < 2 * (j + 1))).card ≤ j + 1 := by
        have : S.filter (· < 2 * (j + 1)) ⊆ (range (j + 1)).image (cJ J) := by
          intro s hs
          rw [mem_filter] at hs
          have hs1 := hs.1
          rw [hS, mem_st] at hs1
          obtain ⟨i, hi, rfl⟩ := hs1
          rw [mem_image]
          refine ⟨i, ?_, rfl⟩
          have := hs.2
          unfold cJ at this
          rw [mem_range]; omega
        have := card_le_card this
        have h3 := card_image_le (s := range (j + 1)) (f := cJ J)
        rw [card_range] at h3
        omega
      omega
    · have hX : X'.filter (· ≤ j) = X' := filter_true_of_mem (fun x hx ↦ by
        have := mem_range.1 (hXI hx); omega)
      have hY : Y'.filter (· ≤ j) = Y' := filter_true_of_mem (fun x hx ↦ by
        have := mem_range.1 (hYI hx); omega)
      unfold hgt
      rw [hX, hY, hcard]
      simp
  refine ⟨X'.card, FlagPair.ofHeights X' Y' hXI hYI rfl hcard hH, htgt, ?_⟩
  set F' := FlagPair.ofHeights X' Y' hXI hYI rfl hcard hH with hF'
  have hst : st N (fun i ↦ 2 * i + F'.disp i) = st N (cJ J) := by
    have h1 : F'.target = st N (fun i ↦ 2 * i + F'.disp i) := F'.target_eq_image_disp
    rw [← h1, ← hS]
    exact htgt
  have hd : ∀ i, i ≤ N → F'.disp i = mJ J i := by
    intro i hi
    have := F'.cfg_disp.eq_of_st_eq hcfg hst hi
    unfold cJ at this
    omega
  ext a
  rw [FlagPair.mem_ideal, hJ.mem_iff_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [← hd _ h1]; exact h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [hd _ h1]; exact h3⟩

/-- `prop:extensions`, second sentence: every subideal gives a weak flag pair in the same
frame. -/
theorem subideal_flagPair (F : FlagPair N r) {J : Finset Ivl} (hJ : IsLowerIdeal J)
    (hsub : J ⊆ F.ideal) :
    ∃ (r' : ℕ) (F' : FlagPair N r'), F'.target = stateOfIdeal N J := by
  have hfr : FrameIdeal N J := ⟨hJ, fun a ha ↦ F.frameIdeal.2 a (hsub ha)⟩
  obtain ⟨r', F', h1, _⟩ := exists_flagPair_of_frameIdeal hfr
  exact ⟨r', F', h1⟩

/-! ## Bidegree -/

/-- The number of intervals of even length. -/
def eCount (J : Finset Ivl) : ℕ := (J.filter fun a ↦ a.2 % 2 = 0).card

/-- The number of intervals of odd length. -/
def oCount (J : Finset Ivl) : ℕ := (J.filter fun a ↦ a.2 % 2 = 1).card

theorem card_Icc_even (d : ℕ) : ((Icc 1 d).filter fun j ↦ j % 2 = 0).card = d / 2 := by
  have : (Icc 1 d).filter (fun j ↦ j % 2 = 0) = (Ioc 0 d).filter (fun j ↦ 2 ∣ j) := by
    ext j
    simp only [mem_filter, mem_Icc, mem_Ioc, Nat.dvd_iff_mod_eq_zero]
    omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

theorem card_Icc_odd (d : ℕ) : ((Icc 1 d).filter fun j ↦ j % 2 = 1).card = d - d / 2 := by
  have h := card_filter_add_card_filter_not (s := Icc 1 d) (fun j ↦ j % 2 = 0)
  have h2 : (Icc 1 d).filter (fun j ↦ ¬ j % 2 = 0) = (Icc 1 d).filter (fun j ↦ j % 2 = 1) := by
    apply filter_congr; intro j _; omega
  rw [h2, card_Icc_even] at h
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  omega

theorem FlagPair.card_ideal_filter (F : FlagPair N r) (P : ℕ → Prop) [DecidablePred P] :
    (F.ideal.filter fun a ↦ P a.2).card =
      ∑ i ∈ range (N + 1), ((Icc 1 (F.disp i)).filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := range (N + 1))]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have : (F.ideal.filter fun a ↦ P a.2).filter (fun a ↦ a.1 = i) =
        ((Icc 1 (F.disp i)).filter P).image fun j ↦ (i, j) := by
      ext a
      simp only [mem_filter, FlagPair.mem_ideal, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, h2, h3⟩, hP⟩, rfl⟩
        exact ⟨a.2, ⟨⟨h2, h3⟩, hP⟩, rfl⟩
      · rintro ⟨j, ⟨⟨h1, h2⟩, hP⟩, rfl⟩
        exact ⟨⟨⟨by omega, h1, h2⟩, hP⟩, rfl⟩
    rw [this, card_image_of_injective _ (fun x y h ↦ by simpa using h)]
  · intro a ha
    simp only [Finset.mem_coe, mem_filter, FlagPair.mem_ideal, mem_range] at ha ⊢
    omega

theorem FlagPair.sum_disp_mod_two (F : FlagPair N r) :
    ∑ i ∈ range (N + 1), F.disp i % 2 = N + 1 - r := by
  have h1 : ∑ i ∈ range (N + 1), F.disp i % 2 = ∑ x ∈ F.target, x % 2 := by
    rw [← sum_orderEmbOfFin F.card_target (fun x ↦ x % 2), Finset.sum_range]
    apply sum_congr rfl
    intro i _
    have := F.two_mul_add_disp i.2
    change F.disp i % 2 = F.b i % 2
    rw [← this]; omega
  rw [h1, F.target_eq_tgt]
  unfold tgt
  rw [sum_union (tgt_disjoint F.X F.Y), sum_image (fun a _ b _ h ↦ by omega),
    sum_image (fun a _ b _ h ↦ by omega)]
  have h2 : ∑ x ∈ F.X, (2 * x) % 2 = 0 := sum_eq_zero (fun x _ ↦ by omega)
  have h3 : ∑ x ∈ range (N + 1) \ F.Y, (2 * x + 1) % 2 = (range (N + 1) \ F.Y).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl (fun x _ ↦ by omega)
  rw [h2, h3, card_sdiff_of_subset F.hYI, F.hY, card_range]
  omega

theorem FlagPair.sum_disp_div_two (F : FlagPair N r) :
    ∑ i ∈ range (N + 1), F.disp i / 2 + ∑ y ∈ F.Y, y = ∑ x ∈ F.X, x := by
  have h1 : ∑ i ∈ range (N + 1), (i + F.disp i / 2) = ∑ x ∈ F.target, x / 2 := by
    rw [← sum_orderEmbOfFin F.card_target (fun x ↦ x / 2), Finset.sum_range]
    apply sum_congr rfl
    intro i _
    have := F.two_mul_add_disp i.2
    change (i : ℕ) + F.disp i / 2 = F.b i / 2
    rw [← this]; omega
  have h2 : ∑ x ∈ F.target, x / 2 = ∑ x ∈ F.X, x + ∑ t ∈ range (N + 1) \ F.Y, t := by
    rw [F.target_eq_tgt]
    unfold tgt
    rw [sum_union (tgt_disjoint F.X F.Y), sum_image (fun a _ b _ h ↦ by omega),
      sum_image (fun a _ b _ h ↦ by omega)]
    congr 1
    · exact sum_congr rfl (fun x _ ↦ by omega)
    · exact sum_congr rfl (fun x _ ↦ by omega)
  have h3 := Finset.sum_sdiff F.hYI (f := fun t ↦ t)
  rw [sum_add_distrib] at h1
  omega

theorem FlagPair.area_add (F : FlagPair N r) :
    F.area + ∑ y ∈ F.Y, y = ∑ x ∈ F.X, x := by
  have h1 : ∑ i : Fin r, F.y i = ∑ y ∈ F.Y, y := sum_orderEmbOfFin F.hY (fun x ↦ x)
  have h2 : ∑ i : Fin r, F.x i = ∑ x ∈ F.X, x := sum_orderEmbOfFin F.hX (fun x ↦ x)
  rw [← h1, ← h2, FlagPair.area, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := F.weak i
  have : F.y i ≤ F.x i := this
  omega

theorem FlagPair.eCount_ideal (F : FlagPair N r) : eCount F.ideal = F.area := by
  unfold eCount
  rw [F.card_ideal_filter (fun j ↦ j % 2 = 0)]
  simp only [card_Icc_even]
  have := F.sum_disp_div_two
  have := F.area_add
  omega

theorem FlagPair.oCount_ideal (F : FlagPair N r) : oCount F.ideal = F.area + (N + 1 - r) := by
  unfold oCount
  rw [F.card_ideal_filter (fun j ↦ j % 2 = 1)]
  simp only [card_Icc_odd]
  have h1 := F.sum_disp_div_two
  have h2 := F.area_add
  have h3 := F.sum_disp_mod_two
  have : ∑ i ∈ range (N + 1), (F.disp i - F.disp i / 2) =
      ∑ i ∈ range (N + 1), (F.disp i / 2 + F.disp i % 2) :=
    sum_congr rfl (fun i _ ↦ by omega)
  rw [this, sum_add_distrib]
  omega

theorem count_E_parityWord (L : List Ivl) :
    (parityWord L).count Letter.E = (L.filter fun a ↦ a.2 % 2 = 0).length := by
  induction L with
  | nil => simp [parityWord]
  | cons a L ih =>
    unfold parityWord at ih ⊢
    by_cases h : a.2 % 2 = 1
    · simp [h, ih]
    · have : a.2 % 2 = 0 := by omega
      simp [this, ih]

theorem count_O_parityWord (L : List Ivl) :
    (parityWord L).count Letter.O = (L.filter fun a ↦ a.2 % 2 = 1).length := by
  induction L with
  | nil => simp [parityWord]
  | cons a L ih =>
    unfold parityWord at ih ⊢
    by_cases h : a.2 % 2 = 1
    · simp [h, ih]
    · simp [h, ih]

theorem IsLinExt.count_E {V : Finset Ivl} {L : List Ivl} (h : IsLinExt V L) :
    (parityWord L).count Letter.E = eCount V := by
  rw [count_E_parityWord, eCount, ← h.2.1, ← List.toFinset_card_of_nodup (h.1.filter _),
    List.toFinset_filter]
  simp

theorem IsLinExt.count_O {V : Finset Ivl} {L : List Ivl} (h : IsLinExt V L) :
    (parityWord L).count Letter.O = oCount V := by
  rw [count_O_parityWord, oCount, ← h.2.1, ← List.toFinset_card_of_nodup (h.1.filter _),
    List.toFinset_filter]
  simp

theorem exists_isLinExt (J : Finset Ivl) : ∃ L, IsLinExt J L := by
  have hperm := List.mergeSort_perm (le := fun a b : Ivl ↦ decide (a.2 ≤ b.2)) J.toList
  refine ⟨J.toList.mergeSort (fun a b : Ivl ↦ decide (a.2 ≤ b.2)), ?_, ?_, ?_⟩
  · exact hperm.nodup_iff.2 (Finset.nodup_toList J)
  · ext a
    rw [List.mem_toFinset, hperm.mem_iff, Finset.mem_toList]
  · have := List.pairwise_mergeSort (le := fun a b : Ivl ↦ decide (a.2 ≤ b.2))
      (fun a b c hab hbc ↦ by simp at hab hbc ⊢; omega)
      (fun a b ↦ by simp; omega) J.toList
    refine this.imp ?_
    intro a b hab hs
    have := Ivl.ssub_length_lt hs
    simp at hab
    omega

theorem FlagPair.exists_hist (F : FlagPair N r) : ∃ w, 0 < F.C w := by
  obtain ⟨L, hL⟩ := exists_isLinExt F.ideal
  refine ⟨parityWord L, ?_⟩
  rw [F.C_eq_card_linExts]
  exact card_pos.2 ⟨L, mem_filter.2 ⟨mem_linExts.2 hL, rfl⟩⟩

/-- `eq:bidegree`: every complete history has `|w|_E = n` and `|w|_O - |w|_E = N + 1 - r`.

**Differs from the paper's route.**  The paper tracks `∑ ⌊c_i / 2⌋` along a history; here the
letter counts are read off the interval ideal, whose linear extensions carry the parity of each
interval length (`C_eq_card_linExts`), and summed over the sorted target. -/
theorem FlagPair.bidegree (F : FlagPair N r) (w : List Letter) (h : F.C w ≠ 0) :
    w.count Letter.E = F.area ∧ (w.count Letter.O : ℤ) - w.count Letter.E = N + 1 - r := by
  rw [F.C_eq_card_linExts] at h
  obtain ⟨L, hL⟩ := card_pos.1 (Nat.pos_of_ne_zero h)
  rw [mem_filter, mem_linExts] at hL
  obtain ⟨hL, rfl⟩ := hL
  rw [hL.count_E, hL.count_O, F.eCount_ideal, F.oCount_ideal]
  have : r ≤ N + 1 := by
    have := card_le_card F.hYI
    rw [F.hY, card_range] at this
    exact this
  refine ⟨rfl, ?_⟩
  push_cast [Nat.cast_sub this]
  ring

/-! ## Initial runs of `O` -/

theorem FlagPair.card_X_le_card_Y_lt (F : FlagPair N r) (hF : ∀ i : Fin r, F.y i < F.x i)
    (j : ℕ) : (F.X.filter (· ≤ j)).card ≤ (F.Y.filter (· < j)).card := by
  rw [card_filter_eq_card_orderEmbOfFin F.hX, card_filter_eq_card_orderEmbOfFin F.hY]
  apply card_le_card
  intro i
  simp only [mem_filter, mem_univ, true_and]
  intro h
  have := hF i
  unfold FlagPair.x FlagPair.y at this
  omega

/-- When every row is nonempty, every particle makes a first hop. -/
theorem FlagPair.one_le_disp (F : FlagPair N r) (hF : ∀ i : Fin r, F.y i < F.x i) {i : ℕ}
    (hi : i ≤ N) : 1 ≤ F.disp i := by
  by_contra h0
  have hd : F.disp i = 0 := by omega
  have hb := F.two_mul_add_disp (i := i) (by omega)
  rw [hd] at hb
  have hmem : 2 * i ∈ F.target := by
    have h1 : F.b ⟨i, by omega⟩ ∈ F.target := Finset.orderEmbOfFin_mem _ _ _
    have h2 : F.b ⟨i, by omega⟩ = 2 * i := by omega
    rwa [h2] at h1
  rw [FlagPair.mem_target] at hmem
  have hiX : i ∈ F.X := by
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩
    · have : 2 * i / 2 = i := by omega
      rwa [this] at h
    · omega
  have hcount : (F.target.filter (· < 2 * i)).card = i := by
    have := card_filter_lt_orderEmbOfFin F.card_target ⟨i, by omega⟩
    have h2 : F.b ⟨i, by omega⟩ = 2 * i := by rw [← hb]; simp
    unfold FlagPair.b at h2
    rw [h2] at this
    exact this
  have hX := F.card_X_le_card_Y_lt hF i
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have : 1 ≤ (F.X.filter (· ≤ 0)).card := card_pos.2 ⟨0, by simp [hiX]⟩
    have h0' : (F.Y.filter (· < 0)).card = 0 := by simp
    omega
  · have h1 := F.card_target_lt_even (j := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, hcount] at h1
    have hH := F.height_nonneg (i - 1)
    unfold FlagPair.height at h1
    have hY : F.Y.filter (· < i) = F.Y.filter (· ≤ i - 1) := by
      apply filter_congr; intro x _; omega
    have hX2 : (F.X.filter (· ≤ i - 1)).card + 1 ≤ (F.X.filter (· ≤ i)).card := by
      have : F.X.filter (· ≤ i) = insert i (F.X.filter (· ≤ i - 1)) := by
        ext x; simp only [mem_filter, mem_insert]; constructor
        · rintro ⟨h1, h2⟩
          by_cases hx : x = i
          · exact Or.inl hx
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hiX, le_rfl⟩
          · exact ⟨h1, by omega⟩
      rw [this, card_insert_of_notMem (by intro h; rw [mem_filter] at h; omega)]
    rw [hY] at hX
    omega

/-- A linear extension of the ideal that takes the `N + 1` singleton intervals first. -/
theorem FlagPair.exists_linExt_singles_first (F : FlagPair N r)
    (hd : ∀ i, i ≤ N → 1 ≤ F.disp i) :
    ∃ L' : List Ivl,
      IsLinExt F.ideal (((List.range (N + 1)).map fun i ↦ ((i, 1) : Ivl)) ++ L') := by
  obtain ⟨L', hL'⟩ := exists_isLinExt (F.ideal.filter fun a ↦ 1 < a.2)
  have hmemL' : ∀ a ∈ L', a ∈ F.ideal ∧ 1 < a.2 := fun a ha ↦ by
    have := hL'.mem ha
    rw [mem_filter] at this
    exact this
  refine ⟨L', ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨(List.nodup_range).map (fun x y h ↦ by simpa using h), hL'.1, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    have := (hmemL' b hb).2
    rw [← hab] at this
    simp at this
  · ext a
    simp only [List.toFinset_append, mem_union, List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ha)
      · rw [FlagPair.mem_ideal]
        exact ⟨by simp; omega, by simp, by simpa using hd i (by omega)⟩
      · exact (hmemL' a ha).1
    · intro ha
      by_cases h1 : a.2 = 1
      · left
        have := (FlagPair.mem_ideal.1 ha).1
        exact ⟨a.1, by omega, Prod.ext rfl h1.symm⟩
      · right
        have := (FlagPair.mem_ideal.1 ha).2.1
        have : a ∈ L'.toFinset := by
          rw [hL'.2.1, mem_filter]; exact ⟨ha, by omega⟩
        exact List.mem_toFinset.1 this
  · rw [List.pairwise_append]
    refine ⟨?_, hL'.2.2, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_range (n := N + 1)).imp ?_
      intro a b _ hs
      have := Ivl.ssub_length_lt hs
      simp at this
    · intro a ha b hb hs
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨i, _, rfl⟩ := ha
      have := Ivl.ssub_length_lt hs
      have := (FlagPair.mem_ideal.1 (hL'.mem hb |> fun h ↦ (mem_filter.1 h).1)).2.1
      simp at *
      omega

/-- No supported word begins with more than `N + 1` letters `O`: the initial run of `O` consists of
intervals of length one, one for each start. -/
theorem FlagPair.initial_O_le (F : FlagPair N r) (w : List Letter) (hw : F.C w ≠ 0) (a : ℕ)
    (hwa : w.take a = List.replicate a Letter.O) : a ≤ N + 1 := by
  rw [F.C_eq_card_linExts] at hw
  obtain ⟨L, hL⟩ := card_pos.1 (Nat.pos_of_ne_zero hw)
  rw [mem_filter, mem_linExts] at hL
  obtain ⟨hL, rfl⟩ := hL
  have htake : parityWord (L.take a) = List.replicate a Letter.O := by
    unfold parityWord at hwa ⊢
    rw [List.map_take]; exact hwa
  have hlen : (L.take a).length = a := by
    have := congrArg List.length htake
    simpa [parityWord] using this
  have hodd : ∀ x ∈ L.take a, x.2 % 2 = 1 := by
    intro x hx
    have : (if x.2 % 2 = 1 then Letter.O else Letter.E) ∈ parityWord (L.take a) :=
      List.mem_map.2 ⟨x, hx, rfl⟩
    rw [htake, List.mem_replicate] at this
    by_contra hne
    simp [hne] at this
  have hsingle : ∀ x ∈ L.take a, x.2 = 1 := by
    intro x hx
    by_contra hne
    have hxI := hL.mem (List.mem_of_mem_take hx)
    have hxi := FlagPair.mem_ideal.1 hxI
    have hxodd := hodd x hx
    have hge : 3 ≤ x.2 := by omega
    have hy : (x.1, x.2 - 1) ∈ F.ideal :=
      F.ideal_isLowerIdeal x hxI _ (by simp; omega) ⟨le_rfl, by simp⟩
    have hyL : (x.1, x.2 - 1) ∈ L := by
      have : (x.1, x.2 - 1) ∈ L.toFinset := hL.2.1 ▸ hy
      exact List.mem_toFinset.1 this
    have hpw := hL.2.2
    rw [← List.take_append_drop a L, List.pairwise_append] at hpw
    have hytake : (x.1, x.2 - 1) ∈ L.take a := by
      by_contra hnot
      have hydrop : (x.1, x.2 - 1) ∈ L.drop a := by
        rw [← List.take_append_drop a L, List.mem_append] at hyL
        exact hyL.resolve_left hnot
      exact hpw.2.2 x hx _ hydrop ⟨⟨le_rfl, by simp⟩, by
        intro h; have := congrArg Prod.snd h; simp at this; omega⟩
    have := hodd _ hytake
    simp at this
    omega
  have hsub : (L.take a).toFinset ⊆ (range (N + 1)).image (fun i ↦ ((i, 1) : Ivl)) := by
    intro x hx
    rw [List.mem_toFinset] at hx
    have hxi := FlagPair.mem_ideal.1 (hL.mem (List.mem_of_mem_take hx))
    rw [mem_image]
    exact ⟨x.1, by rw [mem_range]; omega, Prod.ext rfl (hsingle x hx).symm⟩
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup (hL.1.sublist (List.take_sublist a L))] at this
  have h2 := card_image_le (s := range (N + 1)) (f := fun i ↦ ((i, 1) : Ivl))
  rw [card_range] at h2
  omega

/-- In an unpadded connected frame the largest initial run of `O` in a supported word is
`N + 1`. -/
theorem FlagPair.initial_O_max (F : FlagPair N r) (hF : F.UnpaddedConnected) :
    (∃ w, F.C (List.replicate (N + 1) Letter.O ++ w) ≠ 0) ∧
      ∀ w, F.C w ≠ 0 → ∀ a, w.take a = List.replicate a Letter.O → a ≤ N + 1 := by
  refine ⟨?_, F.initial_O_le⟩
  obtain ⟨L', hL'⟩ := F.exists_linExt_singles_first
    (fun i hi ↦ F.one_le_disp hF.2.2.2.1 hi)
  refine ⟨parityWord L', ?_⟩
  have : List.replicate (N + 1) Letter.O ++ parityWord L' =
      parityWord (((List.range (N + 1)).map fun i ↦ ((i, 1) : Ivl)) ++ L') := by
    unfold parityWord
    rw [List.map_append]
    congr 1
    rw [List.map_map]
    symm
    apply List.eq_replicate_iff.2
    refine ⟨by simp, ?_⟩
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp
  rw [this, F.C_eq_card_linExts]
  exact Nat.pos_iff_ne_zero.1 (card_pos.2
    ⟨((List.range (N + 1)).map fun i ↦ ((i, 1) : Ivl)) ++ L',
      mem_filter.2 ⟨mem_linExts.2 hL', rfl⟩⟩)

/-! ## The half-turn -/

theorem image_sub_subset (Y : Finset ℕ) : Y.image (N - ·) ⊆ range (N + 1) := by
  intro u hu
  rw [mem_image] at hu
  obtain ⟨y, _, rfl⟩ := hu
  rw [mem_range]; omega

theorem image_sub_injOn {Y : Finset ℕ} (hY : Y ⊆ range (N + 1)) :
    Set.InjOn (N - ·) (Y : Set ℕ) := by
  intro a ha b hb h
  have h1 := mem_range.1 (hY ha)
  have h2 := mem_range.1 (hY hb)
  have h' : N - a = N - b := h
  omega

theorem card_image_sub {Y : Finset ℕ} (hY : Y ⊆ range (N + 1)) :
    (Y.image (N - ·)).card = Y.card :=
  card_image_of_injOn (image_sub_injOn hY)

theorem mem_image_sub {Y : Finset ℕ} (hY : Y ⊆ range (N + 1)) {u : ℕ} :
    u ∈ Y.image (N - ·) ↔ u ≤ N ∧ N - u ∈ Y := by
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := mem_range.1 (hY hy)
    refine ⟨by omega, ?_⟩
    have : N - (N - y) = y := by omega
    rw [this]; exact hy
  · rintro ⟨h1, h2⟩
    exact ⟨N - u, h2, by omega⟩

theorem FlagPair.halfTurn_aux (F : FlagPair N r) (j : ℕ) :
    ((F.Y.image (N - ·)).filter (· ≤ j)).card ≤ ((F.X.image (N - ·)).filter (· ≤ j)).card := by
  have key : ∀ Z : Finset ℕ, Z ⊆ range (N + 1) →
      ((Z.image (N - ·)).filter (· ≤ j)).card = (Z.filter (fun x ↦ N - j ≤ x)).card := by
    intro Z hZ
    rw [filter_image, card_image_of_injOn (fun a ha b hb h ↦ image_sub_injOn hZ
      (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)]
    congr 1
    apply filter_congr
    intro x hx
    have := mem_range.1 (hZ hx)
    change N - x ≤ j ↔ N - j ≤ x
    omega
  rw [key _ F.hYI, key _ F.hXI]
  have h1 := card_filter_add_card_filter_not (s := F.X) (fun x ↦ N - j ≤ x)
  have h2 := card_filter_add_card_filter_not (s := F.Y) (fun x ↦ N - j ≤ x)
  have h3 : (F.X.filter (fun x ↦ ¬ N - j ≤ x)).card ≤
      (F.Y.filter (fun x ↦ ¬ N - j ≤ x)).card := by
    rcases Nat.eq_zero_or_pos (N - j) with h0 | hpos
    · have : ∀ Z : Finset ℕ, Z.filter (fun x ↦ ¬ N - j ≤ x) = ∅ := fun Z ↦ by
        apply filter_false_of_mem; intro x _; omega
      rw [this, this]
    · have hH := F.height_nonneg (N - j - 1)
      unfold FlagPair.height at hH
      have e : ∀ Z : Finset ℕ, Z.filter (fun x ↦ ¬ N - j ≤ x) = Z.filter (· ≤ N - j - 1) :=
        fun Z ↦ filter_congr (fun x _ ↦ by omega)
      rw [e, e]
      omega
  rw [F.hX] at h1
  rw [F.hY] at h2
  omega

/-- The half-turn `(X, Y) ↦ (N - Y, N - X)`. -/
noncomputable def FlagPair.halfTurn (F : FlagPair N r) : FlagPair N r :=
  FlagPair.ofHeights (F.Y.image (N - ·)) (F.X.image (N - ·)) (image_sub_subset F.Y)
    (image_sub_subset F.X) (by rw [card_image_sub F.hYI, F.hY])
    (by rw [card_image_sub F.hXI, F.hX])
    (fun j ↦ by have := F.halfTurn_aux j; unfold hgt; omega)

/-- **No consumer here:** states the flags of the half-turn of `sec:intervals`; it is used only as a
rewrite rule by `simp`, which leaves no trace in the proof term. -/
theorem FlagPair.halfTurn_X (F : FlagPair N r) : F.halfTurn.X = F.Y.image (N - ·) := rfl

/-- **No consumer here:** a companion form of `halfTurn_X`. -/
theorem FlagPair.halfTurn_Y (F : FlagPair N r) : F.halfTurn.Y = F.X.image (N - ·) := rfl

theorem FlagPair.halfTurn_target (F : FlagPair N r) :
    F.halfTurn.target = halfTurnState N F.target := by
  ext t
  rw [mem_halfTurnState, FlagPair.mem_target, FlagPair.mem_target]
  simp only [FlagPair.halfTurn_X, FlagPair.halfTurn_Y, mem_image_sub F.hYI, mem_image_sub F.hXI]
  by_cases hlt : t < 2 * N + 2
  · by_cases h0 : t % 2 = 0
    · have e1 : (2 * N + 1 - t) % 2 = 1 := by omega
      have e2 : (2 * N + 1 - t) / 2 = N - t / 2 := by omega
      have e3 : t / 2 ≤ N := by omega
      have e4 : N - t / 2 ≤ N := by omega
      have e5 : ¬ t % 2 = 1 := by omega
      have e6 : ¬ (2 * N + 1 - t) % 2 = 0 := by omega
      simp [e1, e2, e3, e4, h0, hlt]
    · have e1 : (2 * N + 1 - t) % 2 = 0 := by omega
      have e2 : (2 * N + 1 - t) / 2 = N - t / 2 := by omega
      have e3 : t / 2 ≤ N := by omega
      have e5 : t % 2 = 1 := by omega
      have e6 : ¬ (2 * N + 1 - t) % 2 = 1 := by omega
      simp [e1, e2, e3, e5, hlt]
  · have e3 : ¬ t / 2 ≤ N := by omega
    simp [e3, hlt]

theorem ground_subset (N : ℕ) : ground N ⊆ range (2 * N + 2) := by
  intro x hx
  unfold ground at hx
  simp only [mem_image, mem_range] at hx ⊢
  omega

/-- A half-turn preserves the chronological word.

**Differs from the paper's route.**  The paper sends the interval `[i, j]` to `[N - j, N - i]`;
here the half-turn is reflection of the slots `0, …, 2 N + 1` followed by complement
(`halfTurnState`), which fixes the initial slot set, sends the target of `F` to the target of
`F.halfTurn`, and conjugates every hop to a hop of the same letter. -/
theorem FlagPair.halfTurn_C (F : FlagPair N r) (w : List Letter) : F.halfTurn.C w = F.C w := by
  unfold FlagPair.C
  rw [F.halfTurn_target, histCount_halfTurnState w (ground_subset N) F.target_subset,
    halfTurnState_ground]

/-! ## Equal determinants with different bidegrees -/

/-- The flag pair `X = {1}`, `Y = {0}` in the frame `N = 2`, native row count `1`. -/
def exPairA : FlagPair 2 1 :=
  FlagPair.ofHeights {1} {0} (by decide) (by decide) rfl rfl (by
    intro j
    unfold hgt
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · decide
    · have h1 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      have h2 : ({1} : Finset ℕ).filter (· ≤ j) = {1} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

/-- The flag pair `X = {1, 2}`, `Y = {0, 2}` in the frame `N = 2`, native row count `2`. -/
def exPairB : FlagPair 2 2 :=
  FlagPair.ofHeights {1, 2} {0, 2} (by decide) (by decide) (by decide) (by decide) (by
    intro j
    unfold hgt
    rcases Nat.lt_or_ge j 3 with hj | hj
    · interval_cases j <;> decide
    · have h1 : ({0, 2} : Finset ℕ).filter (· ≤ j) = {0, 2} := by
        ext x; simp; omega
      have h2 : ({1, 2} : Finset ℕ).filter (· ≤ j) = {1, 2} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

theorem exPairA_x : exPairA.x 0 = 1 := by
  unfold FlagPair.x exPairA FlagPair.ofHeights
  simp [Finset.orderEmbOfFin_singleton]

theorem exPairA_y : exPairA.y 0 = 0 := by
  unfold FlagPair.y exPairA FlagPair.ofHeights
  simp [Finset.orderEmbOfFin_singleton]

theorem exPairA_s : exPairA.s = hh 1 := by
  unfold FlagPair.s
  rw [Matrix.det_fin_one]
  simp [exPairA_x, exPairA_y]

theorem exPairB_xy : (exPairB.x 0 = 1 ∧ exPairB.x 1 = 2) ∧ (exPairB.y 0 = 0 ∧ exPairB.y 1 = 2) := by
  have hX := Finset.orderEmbOfFin_unique (s := ({1, 2} : Finset ℕ)) (k := 2) (by decide)
    (f := ![1, 2]) (fun i ↦ by fin_cases i <;> simp)
    (by unfold StrictMono; decide)
  have hY := Finset.orderEmbOfFin_unique (s := ({0, 2} : Finset ℕ)) (k := 2) (by decide)
    (f := ![0, 2]) (fun i ↦ by fin_cases i <;> simp)
    (by unfold StrictMono; decide)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := congrFun hX 0; unfold FlagPair.x exPairB FlagPair.ofHeights; simpa using this.symm
  · have := congrFun hX 1; unfold FlagPair.x exPairB FlagPair.ofHeights; simpa using this.symm
  · have := congrFun hY 0; unfold FlagPair.y exPairB FlagPair.ofHeights; simpa using this.symm
  · have := congrFun hY 1; unfold FlagPair.y exPairB FlagPair.ofHeights; simpa using this.symm

theorem exPairB_s : exPairB.s = hh 1 := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := exPairB_xy
  unfold FlagPair.s
  rw [Matrix.det_fin_two]
  simp [hx0, hx1, hy0, hy1, hh]

/-- At `N = 2` the pairs `({1},{0})` and `({1,2},{0,2})` have the same determinant `h_1` and the
same area, and their supported words have different bidegrees: `|w|_O - |w|_E` is `2` on the first
and `1` on the second.  So no word is counted by both. -/
theorem equal_s_different_bidegree :
    exPairA.s = exPairB.s ∧ exPairA.area = exPairB.area ∧
      (∃ w, 0 < exPairA.C w) ∧ (∃ w, 0 < exPairB.C w) ∧
      (∀ w, exPairA.C w ≠ 0 → (w.count Letter.O : ℤ) - w.count Letter.E = 2) ∧
      (∀ w, exPairB.C w ≠ 0 → (w.count Letter.O : ℤ) - w.count Letter.E = 1) ∧
      ∀ w, exPairA.C w ≠ 0 → exPairB.C w = 0 := by
  have harea : exPairA.area = exPairB.area := by
    obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := exPairB_xy
    unfold FlagPair.area
    simp [Fin.sum_univ_two, exPairA_x, exPairA_y, hx0, hx1, hy0, hy1]
  refine ⟨exPairA_s.trans exPairB_s.symm, harea, exPairA.exists_hist, exPairB.exists_hist,
    ?_, ?_, ?_⟩
  · intro w hw
    have := (exPairA.bidegree w hw).2
    rw [this]; norm_num
  · intro w hw
    have := (exPairB.bidegree w hw).2
    rw [this]; norm_num
  · intro w hw
    by_contra hB
    have h1 := (exPairA.bidegree w hw).2
    have h2 := (exPairB.bidegree w hB).2
    norm_num at h1 h2
    omega

/-! ## Non-vacuity witnesses -/

/-- A smallest unpadded connected flag pair: `N = 1`, `X = {1}`, `Y = {0}`.

**No consumer here:** a non-vacuity witness for `eq:bidegree` and `FlagPair.initial_O_max`, used by
the `example`s below. -/
def exPair1 : FlagPair 1 1 :=
  FlagPair.ofHeights {1} {0} (by decide) (by decide) rfl rfl (by
    intro j
    unfold hgt
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · decide
    · have h1 : ({0} : Finset ℕ).filter (· ≤ j) = {0} := by
        ext x; simp; omega
      have h2 : ({1} : Finset ℕ).filter (· ≤ j) = {1} := by
        ext x; simp; omega
      rw [h1, h2]; simp)

example : exPair1.target = {2, 3} := by decide
example : exPair1.C [Letter.O, Letter.O, Letter.E] = 2 := by
  unfold FlagPair.C
  rw [show exPair1.target = {2, 3} by decide]
  decide +kernel
example : exPair1.C [Letter.O, Letter.E, Letter.O] = 0 := by
  unfold FlagPair.C
  rw [show exPair1.target = {2, 3} by decide]
  decide +kernel
example : exPair1.area = 1 := by
  unfold FlagPair.area FlagPair.x FlagPair.y exPair1 FlagPair.ofHeights
  simp [Finset.orderEmbOfFin_singleton]
example : exPair1.UnpaddedConnected := by
  have hx : exPair1.x 0 = 1 := by
    unfold FlagPair.x exPair1 FlagPair.ofHeights; simp [Finset.orderEmbOfFin_singleton]
  have hy : exPair1.y 0 = 0 := by
    unfold FlagPair.y exPair1 FlagPair.ofHeights; simp [Finset.orderEmbOfFin_singleton]
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro i _; have : i = 0 := Subsingleton.elim _ _
    subst this; exact hy
  · intro i _; have : i = 0 := Subsingleton.elim _ _
    subst this; exact hx
  · intro i; have : i = 0 := Subsingleton.elim _ _
    subst this; rw [hx, hy]; decide
  · intro i j hij
    have := j.2; omega

/-- Non-vacuity: `C(OOE) = 2`, `C(OEO) = 0` for `exPair1`, and its bidegree and initial run of
`O` agree with `eq:bidegree` and the unpadded connected case. -/
example : exPair1.C [Letter.O, Letter.O, Letter.E] ≠ 0 := by
  unfold FlagPair.C
  rw [show exPair1.target = {2, 3} by decide]
  decide +kernel

example : ∃ w, exPair1.C (List.replicate 2 Letter.O ++ w) ≠ 0 := by
  have hconn : exPair1.UnpaddedConnected := by
    have hx : exPair1.x 0 = 1 := by
      unfold FlagPair.x exPair1 FlagPair.ofHeights; simp [Finset.orderEmbOfFin_singleton]
    have hy : exPair1.y 0 = 0 := by
      unfold FlagPair.y exPair1 FlagPair.ofHeights; simp [Finset.orderEmbOfFin_singleton]
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro i _; have : i = 0 := Subsingleton.elim _ _
      subst this; exact hy
    · intro i _; have : i = 0 := Subsingleton.elim _ _
      subst this; exact hx
    · intro i; have : i = 0 := Subsingleton.elim _ _
      subst this; rw [hx, hy]; decide
    · intro i j hij
      have := j.2; omega
  exact (exPair1.initial_O_max hconn).1

end SkewParityWord
