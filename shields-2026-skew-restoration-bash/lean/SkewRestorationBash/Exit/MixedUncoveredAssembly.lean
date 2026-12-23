/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedLiveNativeT
import SkewRestorationBash.Exit.MixedAllLiveTwo
import SkewRestorationBash.Exit.MixedSpanningPinData
import SkewRestorationBash.Exit.MixedT0aShape
import SkewRestorationBash.Exit.MixedT0eShape
import SkewRestorationBash.Exit.MixedPrivateBridge
import SkewRestorationBash.Exit.MixedCapReaderStart
import SkewRestorationBash.Exit.MixedMarkContacts

/-!
# The mixed exit outside the covered shape, assembled from its classes

`RibbonMixedUncoveredExit` is the one premise of `ribbonMixedChartExit_of_uncovered`.  The charts
it quantifies over are the case-(c) charts of the mixed exit that are not of the covered shape,
and the case-(d) charts whose half-turn is such a chart.  A case-(c) chart with a ribbon outer of
\(M\ge2\) grids, phases \((t,s)\) and zero board \((R\setminus\{s\})\cup\{t\},C\) falls in exactly
one of the classes below (`mixed_uncovered_classification`), and each class has a chart exit with
the named status.

* live site, \(M\ge3\): `MixedLiveShape`, exit `mixedLiveSiteChartExit_of_native_decomposition_T`,
  conditional on `MixedLiveNativeT`, `MixedLiveDecomposition`, `MixedLiveUnitExcluded`;
* live step, \(M=2\): `MixedAllLiveShapeTwo`, exit `mixedAllLiveExit_of_decomposition_two`,
  conditional on `MixedAllLiveDecompositionTwo`, `MixedAllLiveUnitExcludedTwo`;
* spanning zero board: `MixedSpanningShape`, exit `mixedSpanningExit_of_data`, conditional on
  `MixedSpanningDecomposition`, `MixedSpanningUnitExcluded`;
* \(t=0<s<w\): `MixedT0aC`, exit `ribbon_mixed_exit_t0a`, unconditional;
* \((t,s)=(0,w)\), \(M\ge3\): `MixedT0eShape`, exit `ribbon_mixed_exit_t0e`, conditional on
  `MixedT0eUpper`, `MixedT0eMarked`, `MixedT0ePrivate`;
* \((t,s)=(0,w)\), \(M=2\): `MixedT0eTwoShape`, no exit (residual);
* \(t>0\), \(s=w\), a cut of the zero board: `MixedTopContactShape`, no exit (residual);
* \(t>0\), \(s<w\), a cut, equal reader starts: `MixedTieShape`, no exit (residual).

The decision runs through the live interior bits of the outer, then the phases, then the zero
board of the mark, then the reader starts of the two first caps:

* a live interior bit gives `MixedLiveShape` (\(M\ge3\)) or `MixedAllLiveShapeTwo` (\(M=2\), whose
  single interior bit is live), whatever the phases and the zero board;
* all-east with \(t=0\): \(s<w\) is `MixedT0aC`; \(s=w\) is `MixedT0eShape` for \(M\ge3\) and
  `MixedT0eTwoShape` for \(M=2\);
* all-east with \(t>0\): a connected spanning zero board is `MixedSpanningShape`; otherwise the
  zero board has a cut (`mixed_split_of_not_spanning`); \(s=w\) is `MixedTopContactShape`; for
  \(s<w\) both first caps have reader starts (`mixed_c_forward_readerStart`,
  `mixed_c_turned_readerStart`) beyond the contacts (`mixed_starts_of_cut`), and distinct starts
  are the covered shape while equal starts are `MixedTieShape`.

`MixedUncoveredResidual` is the chart exit on the three residual classes, and
`mixed_uncovered_exit_of_classes` gives `RibbonMixedUncoveredExit` from the exits of the five
classes with an exit theorem and that one statement.  `ribbonMixedChartExit_of_premises` is the full
mixed chart exit from the ten named premises of the classes and the residual exit.  The literal
counts of the classes are in `scripts/check_mixed_uncovered_classes.py`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- The prefix count of a row set after replacing the row `s` by `t`. -/
theorem card_prefix_replace {S : Finset ℤ} {s t : ℤ} (hs : s ∈ S) (ht : t ∉ S) (k : ℤ) :
    (((insert t (S.erase s)).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card - (if s ≤ k then 1 else 0) + (if t ≤ k then 1 else 0) := by
  have hts : t ≠ s := fun h => ht (h ▸ hs)
  have htn : t ∉ S.erase s := fun h => ht (Finset.mem_of_mem_erase h)
  rw [Finset.filter_insert]
  by_cases htk : t ≤ k
  · rw [ite_eq_left htk,
      Finset.card_insert_of_notMem (fun h => htn (Finset.mem_filter.mp h).1), ite_eq_left htk,
      Finset.filter_erase]
    by_cases hsk : s ≤ k
    · have hm : s ∈ S.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hs, hsk⟩
      rw [Finset.card_erase_of_mem hm, ite_eq_left hsk, Nat.cast_add, Nat.cast_sub
        (Finset.card_pos.mpr ⟨s, hm⟩)]
      push_cast; ring
    · have hm : s ∉ S.filter (· ≤ k) := fun h => hsk (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem hm, ite_eq_right hsk]
      push_cast; ring
  · rw [ite_eq_right htk, ite_eq_right htk, Finset.filter_erase]
    by_cases hsk : s ≤ k
    · have hm : s ∈ S.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hs, hsk⟩
      rw [Finset.card_erase_of_mem hm, ite_eq_left hsk, Nat.cast_sub (Finset.card_pos.mpr ⟨s, hm⟩)]
      push_cast; ring
    · have hm : s ∉ S.filter (· ≤ k) := fun h => hsk (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem hm, ite_eq_right hsk]
      ring

/-- **The row and column counts of the interior window at an all-east pin.**  Before \(L\) the
window has the columns of the mark, and the rows of the mark with \(s\) replaced by \(t\). -/
theorem mixed_pin_prefix_counts {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (L : ℕ) :
    ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card : ℤ) =
      ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
          x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1).card : ℤ)
        - (if s < (L : ℤ) then 1 else 0) + (if t < (L : ℤ) then 1 else 0) ∧
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hs1, ht0⟩ := mixed_c_mark_contacts hω hc hph
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  have hs0 := hph.1
  have hsw := hph.2.1
  have hty0 := hph.2.2.1
  have htw := hph.2.2.2.1
  have hst : t < s := hω.phases_lt (Or.inl hc) hph
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  have hpf := fun (x : Fin (χ.ω.width + 1)) =>
    mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) (k := x.val) (Nat.lt_succ_iff.mp x.isLt)
  have hcol : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1) := by
    apply Finset.filter_congr
    intro x _
    rw [(hpf x).2]
  refine ⟨?_, hcol⟩
  have hind : ∀ x : Fin (χ.ω.width + 1),
      (if x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1
        then (1 : ℤ) else 0) =
      (if x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1 then 1 else 0) -
        (if (x.val : ℤ) = s ∧ x.val < L then 1 else 0) +
        (if (x.val : ℤ) = t ∧ x.val < L then 1 else 0) := by
    intro x
    have hxw := hpf x
    have hi1 := hxw.1
    have hXs : (x.val : ℤ) = s → Xw χ.ω.W (x.val : ℤ) = 1 := fun h => by rw [h]; exact hs1
    have hXt : (x.val : ℤ) = t → ¬ Xw χ.ω.W (x.val : ℤ) = 1 := fun h => by rw [h, ht0]; simp
    have hno : ¬ ((x.val : ℤ) = s ∧ (x.val : ℤ) = t) := fun h => by omega
    split_ifs <;> first | (norm_num; done) | (exfalso; simp_all)
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_congr rfl fun x _ => hind x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_single_below (by omega) (by omega), sum_single_below (by omega) (by omega)]

/-- **A zero board that is not spanning has a square cut.**  If the prefix height of the zero board
\((R\setminus\{s\})\cup\{t\},C\) of the mark vanishes at some \(0\le k<w\), the interior window
of the all-east source at the pin \(1\) has equally many rows and columns before \(L=k+1\). -/
theorem mixed_split_of_not_spanning {χ : Chart}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hk : ∃ k : ℤ, 0 ≤ k ∧ k < (χ.ω.width : ℤ) ∧
      SkewRibbonPeriod.height (insert t ((SkewRibbonPeriod.betaX χ.ω.W).erase s))
        (SkewRibbonPeriod.betaY χ.ω.W) k ≤ 0) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ χ.ω.width ∧
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  obtain ⟨k, hk0, hkw, hkh⟩ := hk
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨hs1, ht0⟩ := mixed_c_mark_contacts hω hc hph
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hsp : span χ.ω.W = χ.ω.width := rfl
  have hs0 := hph.1
  have hsw := hph.2.1
  have hty0 := hph.2.2.1
  have htw := hph.2.2.2.1
  have hst : t < s := hω.phases_lt (Or.inl hc) hph
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = k.toNat + 1 := ⟨_, rfl⟩
  refine ⟨L, by omega, by omega, ?_⟩
  have hLk : (L : ℤ) - 1 = k := by omega
  have hpos := ordinary_flag_height_pos hWc (k := k) hk0 (by rw [hsp]; exact_mod_cast hkw)
  have hcnt : ((Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw χ.ω.W (x.val : ℤ) = 1).card : ℤ) -
      (Finset.univ.filter fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1).card =
      -(SkewRibbonPeriod.height (ordinaryFullRows χ.ω.W) (ordinaryFullCols χ.ω.W) ((L : ℤ) - 1)) :=
    word_prefix_card_eq hWc (L := L) (by rw [hsp]; omega)
  obtain ⟨hrowsum, hcol⟩ := mixed_pin_prefix_counts hχ hW hc hI hph hAE L
  have hbx : SkewRibbonPeriod.betaX χ.ω.W = ordinaryFullRows χ.ω.W := asym_betaX_eq_fullRows hWc
  have hby : SkewRibbonPeriod.betaY χ.ω.W = ordinaryFullCols χ.ω.W := asym_betaY_eq_fullCols hWc
  have hsp' : (span χ.ω.W : ℤ) = χ.ω.widthZ := rfl
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  have hsX : s ∈ SkewRibbonPeriod.betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨by omega, by omega, hs1⟩
  have htX : t ∉ SkewRibbonPeriod.betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    intro h
    have := h.2.2
    omega
  have hz : SkewRibbonPeriod.height (insert t ((SkewRibbonPeriod.betaX χ.ω.W).erase s))
      (SkewRibbonPeriod.betaY χ.ω.W) k =
      SkewRibbonPeriod.height (ordinaryFullRows χ.ω.W) (ordinaryFullCols χ.ω.W) k +
        (if s ≤ k then 1 else 0) - (if t ≤ k then 1 else 0) := by
    unfold SkewRibbonPeriod.height
    rw [card_prefix_replace hsX htX k, hbx, hby]
    ring
  rw [hz] at hkh
  rw [hLk] at hcnt
  have hrs : (if s < (L : ℤ) then (1 : ℤ) else 0) = if s ≤ k then 1 else 0 := by
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  have hrt : (if t < (L : ℤ) then (1 : ℤ) else 0) = if t ≤ k then 1 else 0 := by
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [hrs, hrt] at hrowsum
  rw [hcol]
  have key : ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card : ℤ) =
      ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw χ.ω.W (x.val : ℤ) = 1)).card : ℤ) := by
    by_cases a : s ≤ k <;> by_cases b : t ≤ k <;>
      simp only [a, b, ↓reduceIte] at hrowsum hkh <;> omega
  exact_mod_cast key


/-- **The mixed chart exit on the charts of a shape**: the conclusion of the class exits, for an
arbitrary predicate `P` on charts. -/
def MixedShapeExit (P : Chart → Prop) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
    P χ → ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- **The classified case-(c) charts.**  A live interior step (`MixedLiveShape`, or
`MixedAllLiveShapeTwo` when there are two grids), an all-east chart with a connected spanning zero
board (`MixedSpanningShape`), or an all-east chart with extreme or lower-only contacts
(`MixedT0aC`, `MixedT0eShape`). -/
def MixedClassified (χ : Chart) : Prop :=
  MixedLiveShape χ ∨ MixedAllLiveShapeTwo χ ∨ MixedSpanningShape χ ∨ MixedT0aC χ ∨
    MixedT0eShape χ

/-- **The extreme contacts with two grids**: all-east, \(M=2\), \((t,s)=(0,w)\).  The shape
`MixedT0eShape` requires \(M\ge3\). -/
def MixedT0eTwoShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ span χ.D = 2 ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    ∀ s t : ℤ, χ.ω.IsPhases s t → t = 0 ∧ s = (χ.ω.width : ℤ)

/-- **The upper contact with a cut**: all-east, \(t>0\), \(s=w\), and a zero board that is not
spanning.  The forward first cap has no row at \(w\), so it has no reader start and the owner chain
does not apply; the class is not in `MixedSpanningShape` because the zero board has a cut. -/
def MixedTopContactShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    ¬ MixedSpanningZero χ ∧
    ∀ s t : ℤ, χ.ω.IsPhases s t → 0 < t ∧ s = (χ.ω.width : ℤ)

/-- **The equal reader starts of the two first caps.**  As `MixedCoveredReaders`, with
\(c_f=c_t\) in place of \(c_f\ne c_t\). -/
def MixedTieReaders (χ : Chart) : Prop :=
  ∀ {s t : ℤ}, χ.ω.IsPhases s t → 0 < t ∧
    ∃ (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
      (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
      (cf ct : Fin (χ.ω.width + 1)),
      BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf ∧
      BlockCorner.ReaderStart
        (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct ∧
      t < (cf.val : ℤ) ∧ (χ.ω.width : ℤ) - s < ct.val ∧ cf.val = ct.val

/-- **The tie**: all-east, at least two grids, and the two first caps have the same reader start. -/
def MixedTieShape (χ : Chart) : Prop :=
  χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
    (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
    MixedTieReaders χ

/-- **The case-(c) charts outside the covered shape and outside every class that has an exit
theorem**: the three classes `MixedT0eTwoShape`, `MixedTopContactShape`, `MixedTieShape`. -/
def MixedUncoveredResidualShape (χ : Chart) : Prop :=
  MixedT0eTwoShape χ ∨ MixedTopContactShape χ ∨ MixedTieShape χ

/-- **The residual exit.**  The mixed chart exit on the case-(c) charts of the three classes that
no exit theorem of the tree covers:

* all-east with two grids and \((t,s)=(0,w)\) (`MixedT0eTwoShape`; the class `MixedT0eShape` is the
  same with at least three grids);
* all-east with \(t>0\), \(s=w\) and a cut of the zero board (`MixedTopContactShape`: the forward
  first cap has no row at \(w\));
* all-east with \(0<t\), \(s<w\), a cut, and equal reader starts of the two first caps
  (`MixedTieShape`).

A live interior step is never residual (`MixedLiveShape`, `MixedAllLiveShapeTwo`), whatever the
contacts and the zero board.  **Not proved.** -/
def MixedUncoveredResidual : Prop := MixedShapeExit MixedUncoveredResidualShape

/-- **Classification of the case-(c) charts outside the covered shape.**  A case-(c) chart of the
mixed exit that is not of the covered shape is in a class with an exit theorem
(`MixedClassified`) or in one of the three residual classes.  Decided by the live interior bits of
the outer, then by the phases \((t,s)\), then by the zero board (spanning or with a cut) and the
reader starts of the first caps. -/
theorem mixed_uncovered_classification {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hmix : RibbonMixedCase χ) (hc : χ.ω.case = .c)
    (hnc : ¬ MixedCoveredC χ) :
    MixedClassified χ ∨ MixedUncoveredResidualShape χ := by
  classical
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  have hM2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hχ.1.1 hχ.1.2.1
  by_cases hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D (j : ℤ) = true
  · by_cases h3 : 3 ≤ span χ.D
    · exact Or.inl (Or.inl ⟨hc, h3, hlive⟩)
    · refine Or.inl (Or.inr (Or.inl ⟨hc, by omega, fun j hj hjM => ?_⟩))
      obtain ⟨j', hj', hj'M, hb⟩ := hlive
      have : j = j' := by omega
      subst this
      exact hb
  have hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false := by
    intro j hj hjM
    by_contra hne
    exact hlive ⟨j, hj, hjM, by simpa using hne⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  have hph' : ∀ s' t' : ℤ, χ.ω.IsPhases s' t' → s' = s ∧ t' = t := fun s' t' h => by
    obtain ⟨h1, h2⟩ := isPhases_unique h hph
    exact ⟨h1, h2⟩
  have hst : t < s := hωn.phases_lt (Or.inl hc) hph
  have hs0 := hph.1
  have hsw : s ≤ (χ.ω.width : ℤ) := hph.2.1
  have ht0 := hph.2.2.1
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  by_cases ht : t = 0
  · by_cases hsW : s = (χ.ω.width : ℤ)
    · by_cases h3 : 3 ≤ span χ.D
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, h3, hAE, fun s' t' h => by
          obtain ⟨h1, h2⟩ := hph' s' t' h
          exact ⟨by omega, by omega⟩⟩))))
      · exact Or.inr (Or.inl ⟨hc, by omega, hAE, fun s' t' h => by
          obtain ⟨h1, h2⟩ := hph' s' t' h
          exact ⟨by omega, by omega⟩⟩)
    · have hsl : s < (χ.ω.width : ℤ) := lt_of_le_of_ne hsw hsW
      by_cases h3 : 3 ≤ span χ.D
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨hc, h3, hAE,
          fun {s' t'} h => by
            obtain ⟨h1, h2⟩ := hph' s' t' h
            exact ⟨by omega, by omega⟩⟩)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨hc, by omega, hAE,
          fun {s' t'} h => by
            obtain ⟨h1, h2⟩ := hph' s' t' h
            exact ⟨by omega, by omega⟩⟩)))))
  have htp : 0 < t := by omega
  by_cases hspan : MixedSpanningZero χ
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hc, hM2, hAE, hspan⟩)))
  by_cases hsW : s = (χ.ω.width : ℤ)
  · exact Or.inr (Or.inr (Or.inl ⟨hc, hM2, hAE, hspan, fun s' t' h => by
      obtain ⟨h1, h2⟩ := hph' s' t' h
      exact ⟨by omega, by omega⟩⟩))
  have hsl : s < (χ.ω.width : ℤ) := lt_of_le_of_ne hsw hsW
  -- the chart at its own parent
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  obtain ⟨N, hNF⟩ : ∃ N, span (χ.ω.compose χ.D) = N + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF₀; omega⟩
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span hF₀ hNF
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    xi_zero_of_span (isConnectedSkew_rotate hF₀) (span_rotate.trans hNF)
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ₀ hmix.1 hI hH hEq₀
  have hM0 : 0 < span χ.D := by omega
  have hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa [add_assoc] using cF.2 0 hM0
  have hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa [add_assoc] using cFr.2 0 hM0
  obtain ⟨cf, hcf⟩ := mixed_c_forward_readerStart hχ₀ hmix.1 hc hph (by omega) hF₀ hM0 hcut
  obtain ⟨ct, hct⟩ := mixed_c_turned_readerStart hχ₀ hmix.1 hc hph htp hF₀ hFspan hM0 hcutr
  -- the zero board has a cut
  have hk : ∃ k : ℤ, 0 ≤ k ∧ k < (χ.ω.width : ℤ) ∧
      SkewRibbonPeriod.height (insert t ((SkewRibbonPeriod.betaX χ.ω.W).erase s))
        (SkewRibbonPeriod.betaY χ.ω.W) k ≤ 0 := by
    by_contra hcon
    push Not at hcon
    exact hspan (fun {s' t'} h => by
      obtain ⟨h1, h2⟩ := hph' s' t' h
      subst h1 h2
      exact ⟨htp, fun k hk0 hkw => hcon k hk0 hkw⟩)
  obtain ⟨L, hL1, hLw, hsplit⟩ := mixed_split_of_not_spanning hχ₀ hmix.1 hc hI hph hAE hk
  obtain ⟨hstart1, hstart2⟩ := mixed_starts_of_cut hχ₀ hmix.1 hc hI hph hF₀ hNF hFTop hGr hAE hcut
    hcutr hcf hct hL1 hLw hsplit
  by_cases hne : cf.val = ct.val
  · exact Or.inr (Or.inr (Or.inr ⟨hc, hM2, hAE, fun {s' t'} h => by
      obtain ⟨h1, h2⟩ := hph' s' t' h
      subst h1 h2
      exact ⟨htp, hcut, hcutr, cf, ct, hcf, hct, hstart1, hstart2, hne⟩⟩))
  · exfalso
    apply hnc
    by_cases h3 : 3 ≤ span χ.D
    · exact Or.inl ⟨hc, h3, hAE, fun {s' t'} h => by
        obtain ⟨h1, h2⟩ := hph' s' t' h
        subst h1 h2
        exact ⟨htp, hcut, hcutr, cf, ct, hcf, hct, hstart1, hstart2, hne⟩⟩
    · exact Or.inr ⟨hc, by omega, hAE, fun {s' t'} h => by
        obtain ⟨h1, h2⟩ := hph' s' t' h
        subst h1 h2
        exact ⟨htp, hcut, hcutr, cf, ct, hcf, hct, hstart1, hstart2, hne⟩⟩


/-- **The case-(c) exit on the uncovered charts, from the exits of the classes.** -/
theorem mixed_exit_case_c_of_classes (hLive : MixedShapeExit MixedLiveShape)
    (hTwo : MixedShapeExit MixedAllLiveShapeTwo) (hSp : MixedShapeExit MixedSpanningShape)
    (hE : MixedShapeExit MixedT0eShape) (hRes : MixedUncoveredResidual)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hc : χ.ω.case = .c) (hnc : ¬ MixedCoveredC χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  rcases mixed_uncovered_classification hχ hH hs hI hmix hc hnc with
    (h | h | h | h | h) | h
  · exact hLive F H χ hχ hH hs hI hmix h
  · exact hTwo F H χ hχ hH hs hI hmix h
  · exact hSp F H χ hχ hH hs hI hmix h
  · exact ribbon_mixed_exit_t0a hχ hH hs hI hmix h
  · exact hE F H χ hχ hH hs hI hmix h
  · exact hRes F H χ hχ hH hs hI hmix h

/-- **The mixed exit on the charts outside the covered shape, from the exits of the classes.**  The
five classes with an exit theorem (the T0a class has none to assume) and the residual exit
`MixedUncoveredResidual` give `RibbonMixedUncoveredExit`; a case-(d) chart is the rotation of a
case-(c) chart. -/
theorem mixed_uncovered_exit_of_classes (hLive : MixedShapeExit MixedLiveShape)
    (hTwo : MixedShapeExit MixedAllLiveShapeTwo) (hSp : MixedShapeExit MixedSpanningShape)
    (hE : MixedShapeExit MixedT0eShape) (hRes : MixedUncoveredResidual) :
    RibbonMixedUncoveredExit := by
  intro F H χ hχ hH hs hI hmix hnc
  rcases hmix.2 with hc | hd
  · exact mixed_exit_case_c_of_classes hLive hTwo hSp hE hRes hχ hH hs hI hmix hc
      (fun h => hnc (Or.inl h))
  · have hcase : χ.rotate.ω.case = .c := by
      change χ.ω.case.rotate = .c
      rw [hd]
      rfl
    have hmix' : RibbonMixedCase χ.rotate := ⟨rotate_W_nonempty hmix.1, Or.inl hcase⟩
    have hχ' := isSourceMinimal_rotate hχ
    have hH' := isConnectedSkew_rotate hH
    have hs' : cellSchur (rotate F) = cellSchur (rotate H) := by
      rw [cellSchur_rotate, cellSchur_rotate]; exact hs
    have hI' := interior_rotate_eq_empty hχ.1.1 hI
    obtain ⟨ψ, hψ, hch⟩ := mixed_exit_case_c_of_classes hLive hTwo hSp hE hRes hχ' hH' hs' hI'
      hmix' hcase (fun h => hnc (Or.inr h))
    refine ⟨ψ.rotate, hψ.rotate, ?_⟩
    have := TwoRoots.chart_rotate hψ hch
    rwa [SkewGluing.rotate_rotate] at this

/-- **The uncovered mixed exit from the named premises of the classes.**  The live site
(`MixedLiveNativeT`, `MixedLiveDecomposition`, `MixedLiveUnitExcluded`), the all-live shape with two
grids (`MixedAllLiveDecompositionTwo`, `MixedAllLiveUnitExcludedTwo`), the spanning shape
(`MixedSpanningDecomposition`, `MixedSpanningUnitExcluded`), the extreme contacts
(`MixedT0eUpper`, `MixedT0eMarked`, `MixedT0ePrivate`), and the residual exit. -/
theorem ribbonMixedUncoveredExit_of_premises (hN : MixedLiveNativeT)
    (hD : MixedLiveDecomposition) (hU : MixedLiveUnitExcluded)
    (hD2 : MixedAllLiveDecompositionTwo) (hU2 : MixedAllLiveUnitExcludedTwo)
    (hDs : MixedSpanningDecomposition) (hUs : MixedSpanningUnitExcluded)
    (hE1 : MixedT0eUpper) (hE2 : MixedT0eMarked) (hE3 : MixedT0ePrivate)
    (hRes : MixedUncoveredResidual) : RibbonMixedUncoveredExit :=
  mixed_uncovered_exit_of_classes
    (mixedLiveSiteChartExit_of_native_decomposition_T hN hD hU)
    (fun _ _ _ hχ hH hs hI hmix hP =>
      mixedAllLiveExit_of_decomposition_two hD2 hU2 hχ hH hs hI hmix hP)
    (fun _ _ _ hχ hH hs hI hmix hP => mixedSpanningExit_of_data hDs hUs hχ hH hs hI hmix hP)
    (fun _ _ _ hχ hH hs hI hmix hP => ribbon_mixed_exit_t0e hE1 hE2 hE3 hχ hH hs hI hmix hP)
    hRes

/-- **The mixed chart exit from the named premises of the classes.** -/
theorem ribbonMixedChartExit_of_premises (hN : MixedLiveNativeT)
    (hD : MixedLiveDecomposition) (hU : MixedLiveUnitExcluded)
    (hD2 : MixedAllLiveDecompositionTwo) (hU2 : MixedAllLiveUnitExcludedTwo)
    (hDs : MixedSpanningDecomposition) (hUs : MixedSpanningUnitExcluded)
    (hE1 : MixedT0eUpper) (hE2 : MixedT0eMarked) (hE3 : MixedT0ePrivate)
    (hRes : MixedUncoveredResidual) : RibbonMixedChartExit :=
  ribbonMixedChartExit_of_uncovered
    (ribbonMixedUncoveredExit_of_premises hN hD hU hD2 hU2 hDs hUs hE1 hE2 hE3 hRes)

end SkewRestorationBash
