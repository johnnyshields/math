/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewAreaInduction.NativeFlagIntervals
import SkewRestorationBash.LeastCrossing

/-!
# The true ordinary source cap lists

At the inclusive first cuts the ordinary HH source has the literal end lists from
`a27geometry:head-table` and `lem:ordinary-zero-pinch`. The lower reading drops its true
outside column and row `s`. In the opposite reading the actual rows are the reflection of
columns other than `t`, and its columns are the reflection of rows other than the outside
terminal row. The two lists are matched separately, so all coincident flags are retained.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast rowPos_pos colPos_pos
  rowPos_strictAnti colPos_strictAnti rowPos_sub_colPos rowSet colSet mem_range_row mem_range_col
  letterOf letterOf_of_neg letterOf_of_nonneg properMatrixOf)

private theorem ordinary_closed_words_turn {D : Diagram} (hD : IsConnectedSkew D) {k : ℤ}
    (hk : 0 ≤ k) (hN : k ≤ (span D : ℤ)) :
    Xw (rotate D) ((span D : ℤ) - k) = Yw D k ∧
    Yw (rotate D) ((span D : ℤ) - k) = Xw D k := by
  have hr : span (rotate D) = span D := span_rotate
  rcases eq_or_lt_of_le hk with he | hl
  · subst k
    rw [sub_zero, ← hr]
    exact ⟨(Xw_span (span_pos (isConnectedSkew_rotate hD))).trans (Yw_zero D).symm,
      (Yw_span (span_pos (isConnectedSkew_rotate hD))).trans (Xw_zero D).symm⟩
  rcases eq_or_lt_of_le hN with he | hu
  · subst k
    rw [sub_self]
    exact ⟨(Xw_zero _).trans (Yw_span (span_pos hD)).symm,
      (Yw_zero _).trans (Xw_span (span_pos hD)).symm⟩
  rw [Xw_of_mem (P := rotate D) (by omega) (by omega),
    Yw_of_mem (P := rotate D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) (by omega), Yw_of_mem (P := D) (by omega) (by omega),
    wordB_rotate hD, wordA_rotate hD, sub_sub_cancel]
  exact ⟨rfl, rfl⟩

private theorem ordinary_closed_words_translate {D : Diagram} (hD : IsConnectedSkew D)
    (v : ℤ × ℤ) {k : ℤ} (hk : 0 ≤ k) (hN : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  have ht : span (translate v D) = span D := span_translate _
  rcases eq_or_lt_of_le hk with he | hl
  · subst k
    simp [Xw_zero, Yw_zero]
  rcases eq_or_lt_of_le hN with he | hu
  · subst k
    have hDt := isConnectedSkew_translate v hD
    rw [← ht, Xw_span (span_pos hDt), Yw_span (span_pos hDt), ht,
      Xw_span (span_pos hD), Yw_span (span_pos hD)]
    exact ⟨rfl, rfl⟩
  rw [Xw_of_mem (P := translate v D) (by omega) (by omega),
    Yw_of_mem (P := translate v D) (by omega) (by omega),
    Xw_of_mem (P := D) (by omega) hu, Yw_of_mem (P := D) (by omega) hu]
  exact ⟨wordB_translate hD v (by omega) hu, wordA_translate hD v (by omega) hu⟩

private theorem ordinary_turned_mark_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ ω.widthZ) :
    Xw ω.rotate.W (ω.widthZ - k) = Yw ω.W k ∧
    Yw ω.rotate.W (ω.widthZ - k) = Xw ω.W k := by
  have hW := hω.nonemptyMark.2.1
  have hr := ordinary_closed_words_turn (isConnectedSkew_translate ω.v hW) hk
    (by rw [span_translate]; exact hkw)
  rw [span_translate] at hr
  have ht := ordinary_closed_words_translate hW ω.v hk hkw
  exact ⟨hr.1.trans ht.2, hr.2.trans ht.1⟩

private theorem ordinary_first_words_eq_inner {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hca : ω.case = .a) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.IsPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) {k : ℤ} (hk : 0 ≤ k) (hkp : k < ω.period) :
    Xw (ω.compose A) k = Xw ω.E k ∧ Yw (ω.compose A) k = Yw ω.E k := by
  let U : Diagram := {(0, 0)}
  have hU : IsConnectedSkew U := isConnectedSkew_singleton _
  have hp : ω.HasPhases s t := Or.inr ⟨hω.2, hph⟩
  have hwords := native_words_first_period hω.1 hp hf hA hU hk hkp
  have hUE : ω.compose U = ω.E := compose_zero_cell ω
  rw [hUE] at hwords
  have hport {B : Diagram} (hB : IsConnectedSkew B) :
      Xw (ω.compose B) s = 0 ∧ Yw (ω.compose B) t = 1 := by
    have h := hω.ports_a hB hca hph (0 : ℤ) le_rfl (by have := span_pos hB; omega)
    simpa only [hca, portDecode, zero_mul, zero_add, Xw_zero, Yw_zero, Prod.mk.injEq] using h
  have hAU := hport hU
  rw [hUE] at hAU
  have hAA := hport hA
  have hem := Int.emod_eq_of_lt hk hkp
  constructor
  · by_cases hks : k = s
    · subst k
      exact hAA.1.trans hAU.1.symm
    · exact hwords.1 (by simp [hem, holesB, hca, hks])
  · by_cases hkt : k = t
    · subst k
      exact hAA.2.trans hAU.2.symm
    · exact hwords.2 (by simp [hem, holesA, hca, hkt])

/-- The complete low marked word of the true HH composite deletes just row `s` from the full
mark. At this stage the true initial column remains in the closed word. -/
theorem ordinary_first_mark_closed_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hca : ω.case = .a) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.IsPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ ω.widthZ) :
    Xw (ω.compose A) k = Xw ω.W k - (if k = s then 1 else 0) ∧
    Yw (ω.compose A) k = Yw ω.W k := by
  have hcTurn : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hca, AttachCase.rotate]
  have he := ordinary_first_words_eq_inner hω hca hf hph hA hk
    (hkw.trans_lt hω.width_lt_period)
  have hW := ordinary_turned_mark_words hω hk hkw
  have hspan : (span ω.E : ℤ) = ω.period + ω.widthZ := hω.1.1.span_eq
  have hE := ordinary_closed_words_turn hω.isConnectedSkew_E hk
    (by rw [hspan]; have := hω.1.period_pos; omega)
  rw [hspan] at hE
  have hmark := native_upper_mark_words hω.rotate (hω.isPhases_rotate hph)
    (k := ω.widthZ - k) (by omega) (by rw [MarkedInner.widthZ_rotate]; omega)
  dsimp only at hmark
  simp only [hcTurn, MarkedInner.period_rotate, MarkedInner.rotate_E, reduceCtorEq, or_self,
    false_and, not_false_eq_true, true_and, ite_false, sub_zero] at hmark
  have hpos : ω.period + (ω.widthZ - k) = ω.period + ω.widthZ - k := by omega
  have heq : ω.widthZ - k = ω.widthZ - s ↔ k = s := by omega
  rw [hpos, hW.1, hW.2, hE.1, hE.2] at hmark
  simp only [heq] at hmark
  exact ⟨by rw [he.1]; omega, he.2.trans hmark.1.symm⟩

/-- In the turned reading the actual HH source deletes the reflection of column `t`.
Thus its input word is the reflected original mark's column word with this sole removal. -/
theorem ordinary_turned_first_mark_closed_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hca : ω.case = .a) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.IsPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) {k : ℤ} (hk : 0 ≤ k) (hkw : k ≤ ω.widthZ) :
    Xw (rotate (ω.compose A)) (ω.widthZ - k) = Yw ω.W k - (if k = t then 1 else 0) ∧
    Yw (rotate (ω.compose A)) (ω.widthZ - k) = Xw ω.W k := by
  have hcTurn : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hca, AttachCase.rotate]
  have h := ordinary_first_mark_closed_words hω.rotate hcTurn
    (by rwa [MarkedInner.period_rotate]) (hω.isPhases_rotate hph) (isConnectedSkew_rotate hA)
    (k := ω.widthZ - k) (by omega) (by rw [MarkedInner.widthZ_rotate]; omega)
  have hW := ordinary_turned_mark_words hω hk hkw
  have heq : ω.widthZ - k = ω.widthZ - t ↔ k = t := by omega
  rw [MarkedInner.rotate_compose hA.2.1 ω, hW.1, hW.2] at h
  simpa only [heq] using h

open SkewRibbonPeriod.Response (flagI flagC mem_flagI mem_flagC)

local notation "Bof" D => profileBetaDiagram (Sigma.snd (cellProfile D))

private noncomputable abbrev seatRow (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) : ℤ :=
  rowPos (Bof D) i.val

private noncomputable abbrev seatCol (D : Diagram) (w : ℕ) (j : MarkedCapSeat D w) : ℤ :=
  colPos (Bof D) j.val

private theorem seat_row_bounds (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w) :
    0 < seatRow D w i ∧ seatRow D w i ≤ w := by
  change 0 < (rowPos (Bof D) i.val : ℤ) ∧ (rowPos (Bof D) i.val : ℤ) ≤ w
  have hi := rowPos_pos (Bof D) i.val
  have hb := i.property
  change rowPos (Bof D) i.val < w + 1 at hb
  omega

private theorem seat_col_bounds (D : Diagram) (w : ℕ) (i : MarkedCapSeat D w)
    (hcut : HasSquareCutBefore (rowPos (Bof D)) (colPos (Bof D)) (w + 1)) :
    0 < seatCol D w i ∧ seatCol D w i ≤ w := by
  change 0 < (colPos (Bof D) i.val : ℤ) ∧ (colPos (Bof D) i.val : ℤ) ≤ w
  have hi := colPos_pos (Bof D) i.val
  have hb := (hcut i.val).mp i.property
  omega

private theorem cap_seat_words {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ}
    (hw : w < span D) (hcut : HasPhysicalSquareCutBefore D (w + 1))
    {x : ℤ} (hx : 0 < x) (hxw : x ≤ w) :
    ((∃ i, seatRow D w i = x) ↔ Xw D x = 1) ∧
    ((∃ i, seatCol D w i = x) ↔ Yw D x = 1) := by
  let B := Bof D
  have hn : B.col (Fin.last _) = 0 := (cellProfile D).2.zeta_last
  have hspan : SkewCoframeRigidity.Coframe.span B = span D := by
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    change SkewCoframeRigidity.Coframe.span (Bof D) = span D
    rw [profileBetaDiagram_span]
    exact ((congrArg SkewGluing.span hv).trans (span_translate v)).symm
  have hr : x ∈ SkewRibbonPeriod.betaX D ↔ x ∈ Set.range B.row := by
    change x ∈ Finset.univ.image (cellProfile D).2.xi ↔ x ∈ Set.range (cellProfile D).2.xi
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hc : x ∈ SkewRibbonPeriod.betaY D ↔ x ∈ Set.range B.col := by
    change x ∈ Finset.univ.image (cellProfile D).2.zeta ↔ x ∈ Set.range (cellProfile D).2.zeta
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
  have hword := native_beta_words hD hx.le (by omega)
  have hrow := hr.symm.trans hword.1
  have hcol := hc.symm.trans hword.2
  rw [mem_range_row B hn, hspan, or_iff_right (by omega : x ≠ span D)] at hrow
  rw [mem_range_col B hn, or_iff_right hx.ne'] at hcol
  have hsq : HasSquareCutBefore (rowPos B) (colPos B) (w + 1) := hcut
  refine ⟨?_, ?_⟩
  · rw [← hrow]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨rowPos B i.val, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi.symm⟩
    · rintro ⟨r, hr', hxr⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr'
      change x = (rowPos B i : ℤ) at hxr
      refine ⟨⟨i, ?_⟩, hxr.symm⟩
      change rowPos B i < w + 1
      omega
  · rw [← hcol]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨colPos B i.val, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi.symm⟩
    · rintro ⟨c, hc', hxc⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc'
      change x = (colPos B i : ℤ) at hxc
      exact ⟨⟨i, (hsq i).mpr (by omega)⟩, hxc.symm⟩

private theorem full_mark_words {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ}
    (hx : 0 ≤ x) (hw : x ≤ span D) :
    (x ∈ ordinaryFullRows D ↔ Xw D x = 1) ∧
    (x ∈ ordinaryFullCols D ↔ Yw D x = 1) := by
  have h := native_beta_words hD hx hw
  simpa only [SkewRibbonPeriod.betaX, SkewRibbonPeriod.betaY,
    SkewRibbonPeriod.mem_xi_iff_word hD, SkewRibbonPeriod.mem_zeta_iff_word hD,
    ordinaryFullRows, ordinaryFullCols, Finset.mem_insert, mem_flagI, mem_flagC] using h

private theorem full_row_bounds {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ}
    (hx : x ∈ ordinaryFullRows D) : 0 < x ∧ x ≤ span D := by
  rcases Finset.mem_insert.mp hx with rfl | hi
  · have := span_pos hD
    omega
  · have := mem_flagI.mp hi
    omega

private theorem full_col_bounds {D : Diagram} (hD : IsConnectedSkew D) {x : ℤ}
    (hx : x ∈ ordinaryFullCols D) : 0 ≤ x ∧ x < span D := by
  rcases Finset.mem_insert.mp hx with rfl | hi
  · have := span_pos hD
    omega
  · have := mem_flagC.mp hi
    omega

private theorem sub_contact_eq_one {x v : ℤ} (hx : x = 0 ∨ x = 1) (s : ℤ) :
    x - (if v = s then 1 else 0) = 1 ↔ v ≠ s ∧ x = 1 := by
  rcases hx with rfl | rfl <;> by_cases he : v = s <;> simp [he]

private noncomputable def capFlagEquiv {I : Type*} (f : I → ℤ) (hf : Function.Injective f)
    (S : Finset ℤ) (hs : ∀ x, (∃ i, f i = x) ↔ x ∈ S) : I ≃ S :=
  Equiv.ofBijective (fun i => (⟨f i, (hs (f i)).mp ⟨i, rfl⟩⟩ : S)) ⟨
    fun _ _ h => hf (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (hs x.val).mpr x.property
      exact ⟨i, Subtype.ext hi⟩⟩

private theorem seat_row_injective (D : Diagram) (w : ℕ) : Function.Injective (seatRow D w) :=
  fun _ _ h => Subtype.ext ((rowPos_strictAnti (Bof D)).injective (by exact_mod_cast h))

private theorem seat_col_injective (D : Diagram) (w : ℕ) : Function.Injective (seatCol D w) :=
  fun _ _ h => Subtype.ext ((colPos_strictAnti (Bof D)).injective (by exact_mod_cast h))

local notation "lowRows[" W "," s "]" => Finset.erase (ordinaryFullRows W) s
local notation "lowCols[" W "]" => Finset.erase (ordinaryFullCols W) 0
local notation "highRows[" W "]" => Finset.erase (ordinaryFullRows W) (span W : ℤ)
local notation "highCols[" W "," t "]" => Finset.erase (ordinaryFullCols W) t

/-- The native ordinary HH words give the four literal retained source lists, at their proper
inclusive cuts. The high cap uses the source coordinates `w - i` before transposition. -/
noncomputable def ordinarySourceCapLabels_of_compose {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (hca : ω.case = .a) (hf : 2 ≤ ω.period)
    {s t : ℤ} (hph : ω.IsPhases s t) {A : Diagram} (hA : IsConnectedSkew A) :
    OrdinarySourceCapLabels (ω.compose A) ω.W s t := by
  let F := ω.compose A
  let Fr := rotate F
  let w := ω.width
  have hW := hω.nonemptyMark.2.1
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hA
  have hFr : IsConnectedSkew Fr := isConnectedSkew_rotate hF
  obtain ⟨hw, hcut, hcutR⟩ := ordinary_source_marked_square_cuts hω hf hA
  have hwR : w < span Fr := by simpa only [Fr, span_rotate] using hw
  have hsq : HasSquareCutBefore (rowPos (Bof F)) (colPos (Bof F)) (w + 1) := hcut
  have hsqR : HasSquareCutBefore (rowPos (Bof Fr)) (colPos (Bof Fr)) (w + 1) := hcutR
  have hlow (x : ℤ) (hx : 0 < x) (hxw : x ≤ w) :
      -- The width is the span of the actual overlap.
      (Xw F x = 1 ↔ x ∈ lowRows[ω.W,s]) ∧ (Yw F x = 1 ↔ x ∈ lowCols[ω.W]) := by
    have he := ordinary_first_mark_closed_words hω hca hf hph hA hx.le hxw
    have hb := full_mark_words hW hx.le hxw
    constructor
    · rw [he.1, Finset.mem_erase, hb.1]
      exact sub_contact_eq_one (Xw_bit hW hx.le hxw) s
    · rw [he.2, Finset.mem_erase, hb.2]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  have hhigh (x : ℤ) (hx : 0 ≤ x) (hxw : x < w) :
      (Xw Fr ((w : ℤ) - x) = 1 ↔ x ∈ highCols[ω.W,t]) ∧
      (Yw Fr ((w : ℤ) - x) = 1 ↔ x ∈ highRows[ω.W]) := by
    have he := ordinary_turned_first_mark_closed_words hω hca hf hph hA hx hxw.le
    change Xw Fr ((w : ℤ) - x) = Yw ω.W x - (if x = t then 1 else 0) ∧
      Yw Fr ((w : ℤ) - x) = Xw ω.W x at he
    have hb := full_mark_words hW hx hxw.le
    constructor
    · rw [he.1, Finset.mem_erase, hb.2]
      exact sub_contact_eq_one (Yw_bit hW hx hxw.le) t
    · rw [he.2, Finset.mem_erase, hb.1]
      exact ⟨fun h => ⟨by exact ne_of_lt hxw, h⟩, fun h => h.2⟩
  have hlr (x : ℤ) : (∃ i, seatRow F w i = x) ↔ x ∈ lowRows[ω.W,s] := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨hi, hi'⟩ := seat_row_bounds F w i
      exact (hlow (seatRow F w i) hi hi').1.mp
        ((cap_seat_words hF hw hcut hi hi').1.mp ⟨i, rfl⟩)
    · intro hx
      obtain ⟨h₀, h_w⟩ := full_row_bounds hW (Finset.mem_of_mem_erase hx)
      exact (cap_seat_words hF hw hcut h₀ h_w).1.mpr ((hlow _ h₀ h_w).1.mpr hx)
  have hlc (x : ℤ) : (∃ i, seatCol F w i = x) ↔ x ∈ lowCols[ω.W] := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨hi, hi'⟩ := seat_col_bounds F w i hsq
      exact (hlow (seatCol F w i) hi hi').2.mp
        ((cap_seat_words hF hw hcut hi hi').2.mp ⟨i, rfl⟩)
    · intro hx
      have h₀ : 0 < x := by
        have := (full_col_bounds hW (Finset.mem_of_mem_erase hx)).1
        have := (Finset.mem_erase.mp hx).1
        omega
      have h_w := (full_col_bounds hW (Finset.mem_of_mem_erase hx)).2.le
      exact (cap_seat_words hF hw hcut h₀ h_w).2.mpr ((hlow _ h₀ h_w).2.mpr hx)
  have hhr (x : ℤ) : (∃ i, (w : ℤ) - seatRow Fr w i = x) ↔ x ∈ highCols[ω.W,t] := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨hi, hi'⟩ := seat_row_bounds Fr w i
      have he : (w : ℤ) - ((w : ℤ) - seatRow Fr w i) = seatRow Fr w i := by omega
      apply (hhigh ((w : ℤ) - seatRow Fr w i) (by omega) (by omega)).1.mp
      rw [he]
      exact (cap_seat_words hFr hwR hcutR hi hi').1.mp ⟨i, rfl⟩
    · intro hx
      obtain ⟨h₀, h_w⟩ := full_col_bounds hW (Finset.mem_of_mem_erase hx)
      change x < (w : ℤ) at h_w
      obtain ⟨i, hi⟩ := (cap_seat_words hFr hwR hcutR (x := (w : ℤ) - x)
        (by omega) (by omega)).1.mpr ((hhigh x h₀ h_w).1.mpr hx)
      exact ⟨i, by omega⟩
  have hhc (x : ℤ) : (∃ i, (w : ℤ) - seatCol Fr w i = x) ↔ x ∈ highRows[ω.W] := by
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨hi, hi'⟩ := seat_col_bounds Fr w i hsqR
      have he : (w : ℤ) - ((w : ℤ) - seatCol Fr w i) = seatCol Fr w i := by omega
      apply (hhigh ((w : ℤ) - seatCol Fr w i) (by omega) (by omega)).2.mp
      rw [he]
      exact (cap_seat_words hFr hwR hcutR hi hi').2.mp ⟨i, rfl⟩
    · intro hx
      have h₀ := (full_row_bounds hW (Finset.mem_of_mem_erase hx)).1.le
      have h_w : x < w := by
        exact lt_of_le_of_ne (full_row_bounds hW (Finset.mem_of_mem_erase hx)).2
          (Finset.mem_erase.mp hx).1
      obtain ⟨i, hi⟩ := (cap_seat_words hFr hwR hcutR (x := (w : ℤ) - x)
        (by omega) (by omega)).2.mpr ((hhigh x h₀ h_w).2.mpr hx)
      exact ⟨i, by omega⟩
  exact
    { lowRow := capFlagEquiv (seatRow F w) (seat_row_injective F w) _ hlr
      lowCol := capFlagEquiv (seatCol F w) (seat_col_injective F w) _ hlc
      highRow := capFlagEquiv (fun i => (w : ℤ) - seatRow Fr w i)
        (fun i j h => by
          change (w : ℤ) - seatRow Fr w i = (w : ℤ) - seatRow Fr w j at h
          exact seat_row_injective Fr w (by omega)) _ hhr
      highCol := capFlagEquiv (fun i => (w : ℤ) - seatCol Fr w i)
        (fun i j h => by
          change (w : ℤ) - seatCol Fr w i = (w : ℤ) - seatCol Fr w j at h
          exact seat_col_injective Fr w (by omega)) _ hhc
      lowRow_pos := fun _ => rfl
      lowCol_pos := fun _ => rfl
      highRow_pos := fun i => by
        change seatRow Fr w i = (w : ℤ) - ((w : ℤ) - seatRow Fr w i)
        omega
      highCol_pos := fun i => by
        change seatCol Fr w i = (w : ℤ) - ((w : ℤ) - seatCol Fr w i)
        omega }

private theorem map_lower_raw_eq_physical {w : ℕ} {d : ℤ} (hd : d < w) :
    algebraMap (markedCapLowerField w) PhysicalCoframeField (markedCapLowerRaw w d) =
      algebraMap Lambda PhysicalCoframeField (hh d) := by
  rw [← letterOf_physical]
  rcases lt_trichotomy d 0 with h | rfl | h
  · simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega, show d ≠ 0 by omega,
      letterOf_of_neg _ h]
  · change _ = physicalCoframeLetters 0
    simp [markedCapLowerRaw]
  · rw [markedCapLowerRaw, dite_eq_left ⟨h, hd⟩, letterOf_of_nonneg _ h.le]
    rfl

/-- The true retained cap matrix is invertible already over the lower raw field. -/
theorem retained_lower_matrix_isUnit (D : Diagram) (w : ℕ) :
    IsUnit (markedCapLowerMatrix D w) := by
  classical
  let S := MarkedCapSeat D w
  let m := Fintype.card S
  let e : Fin m ≃o S := Fintype.orderIsoFinOfCardEq S rfl
  let I : Fin m → ℤ := seatRow D w ∘ e
  let C : Fin m → ℤ := seatCol D w ∘ e
  have hI : StrictAnti I := fun i j hij => by
    have h := (rowPos_strictAnti (Bof D)) (show (e i).val < (e j).val from e.strictMono hij)
    change (rowPos (Bof D) (e j).val : ℤ) < rowPos (Bof D) (e i).val
    exact_mod_cast h
  have hC : StrictAnti C := fun i j hij => by
    have h := (colPos_strictAnti (Bof D)) (show (e i).val < (e j).val from e.strictMono hij)
    change (colPos (Bof D) (e j).val : ℤ) < colPos (Bof D) (e i).val
    exact_mod_cast h
  have hle (i : Fin m) : C i ≤ I i := by
    have hB := profileBetaDiagram_connected (cellProfile D).2
    have h := hB.2 (e i).val.castSucc (by simp)
    change (Bof D).col (e i).val.castSucc ≤ (Bof D).row (e i).val.succ at h
    have hd := rowPos_sub_colPos (Bof D) (e i).val (e i).val
    change (colPos (Bof D) (e i).val : ℤ) ≤ rowPos (Bof D) (e i).val
    omega
  let f := algebraMap (markedCapLowerField w) PhysicalCoframeField
  let A := (markedCapLowerMatrix D w).submatrix e.toEquiv e.toEquiv
  have hm : A.map f = SkewRibbonPeriod.Response.srcMat I C := by
    ext i j
    change f (markedCapLowerRaw w (I i - C j)) = algebraMap Lambda PhysicalCoframeField
      (hh (I i - C j))
    apply map_lower_raw_eq_physical
    have hi := (e i).property
    have hj := colPos_pos (Bof D) (e j).val
    change (rowPos (Bof D) (e i).val : ℤ) - colPos (Bof D) (e j).val < w
    omega
  have hu := SkewRibbonPeriod.Response.srcMat_unit I C
    (SkewRibbonPeriod.jt_det_ne_zero hI hC hle)
  have hd : A.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hm
    change (f.mapMatrix A).det = (SkewRibbonPeriod.Response.srcMat I C).det at hh
    rw [← RingHom.map_det, hz, map_zero] at hh
    exact hu.ne_zero hh.symm
  exact (Matrix.isUnit_submatrix_equiv e.toEquiv e.toEquiv).mp
    ((Matrix.isUnit_iff_isUnit_det A).mpr hd.isUnit)

private theorem exists_reindexed_lower_inverse {D : Diagram} {w : ℕ} {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (er : MarkedCapSeat D w ≃ I) (ec : MarkedCapSeat D w ≃ J)
    (A : Matrix I J (markedCapLowerField w))
    (hA : A.submatrix er ec = markedCapLowerMatrix D w) :
    ∃ B : Matrix J I (markedCapLowerField w), B * A = 1 ∧ A * B = 1 := by
  let T := markedCapLowerMatrix D w
  have hu := retained_lower_matrix_isUnit D w
  have hv : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hu
  have hr : A = T.submatrix er.symm ec.symm := by
    apply Matrix.ext
    intro i j
    have he := congrFun (congrFun hA (er.symm i)) (ec.symm j)
    simpa only [T, Matrix.submatrix_apply, Equiv.apply_symm_apply] using he
  refine ⟨T⁻¹.submatrix ec.symm er.symm, ?_, ?_⟩
  · rw [hr, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hv, Matrix.submatrix_one_equiv]
  · rw [hr, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hv, Matrix.submatrix_one_equiv]

/-- Both true weak cap inverses are obtained from their physical labels. The opposite inverse
is brought back by transpose; turning preserves each signed raw index `i - j`. -/
theorem ordinary_source_cap_inverses {F W : Diagram}
    {s t : ℤ} (labels : OrdinarySourceCapLabels F W s t) :
    ∃ (lo : Matrix lowCols[W] lowRows[W,s] (markedCapLowerField (span W)))
      (hi : Matrix highCols[W,t] highRows[W] (markedCapLowerField (span W))),
      lo * ordinaryCapMatrix (markedCapLowerRaw (span W)) lowRows[W,s] lowCols[W] = 1 ∧
      hi * ordinaryCapMatrix (markedCapLowerRaw (span W)) highRows[W] highCols[W,t] = 1 := by
  let w := span W
  let Al := ordinaryCapMatrix (markedCapLowerRaw w) lowRows[W,s] lowCols[W]
  let Ah := ordinaryCapMatrix (markedCapLowerRaw w) highRows[W] highCols[W,t]
  have hl : Al.submatrix labels.lowRow labels.lowCol = markedCapLowerMatrix F w := by
    apply Matrix.ext
    intro i j
    change markedCapLowerRaw w ((labels.lowRow i : ℤ) - (labels.lowCol j : ℤ)) =
      markedCapLowerRaw w (seatRow F w i - seatCol F w j)
    rw [← labels.lowRow_pos i, ← labels.lowCol_pos j]
  have hh : Ahᵀ.submatrix labels.highRow labels.highCol = markedCapLowerMatrix (rotate F) w := by
    apply Matrix.ext
    intro i j
    change markedCapLowerRaw w ((labels.highCol j : ℤ) - (labels.highRow i : ℤ)) =
      markedCapLowerRaw w (seatRow (rotate F) w i - seatCol (rotate F) w j)
    rw [show seatRow (rotate F) w i = (w : ℤ) - labels.highRow i from labels.highRow_pos i,
      show seatCol (rotate F) w j = (w : ℤ) - labels.highCol j from labels.highCol_pos j]
    congr 1
    omega
  obtain ⟨lo, hlo, _⟩ := exists_reindexed_lower_inverse labels.lowRow labels.lowCol Al hl
  obtain ⟨B, _, hB⟩ := exists_reindexed_lower_inverse labels.highRow labels.highCol Ahᵀ hh
  refine ⟨lo, Bᵀ, hlo, ?_⟩
  change Bᵀ * Ah = 1
  have ht := congrArg Matrix.transpose hB
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using ht

/-- In the genuine two-tail HH sector, the deleted contact flags are actual internal flags
of the mark. The first outer ports read zero in the forward and turned row words. -/
theorem ordinary_source_contact_flags {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hca : ω.case = .a) (hf : 2 ≤ ω.period) {s t : ℤ}
    (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (ht : 0 < t)
    {A : Diagram} (hA : IsConnectedSkew A) : s ∈ flagI ω.W ∧ t ∈ flagC ω.W := by
  have hcTurn : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, hca, AttachCase.rotate]
  have hsPort := congrArg Prod.fst
    (hω.ports_a hA hca hph (0 : ℤ) le_rfl (by have := span_pos hA; omega))
  have htPort := congrArg Prod.fst (hω.rotate.ports_a (isConnectedSkew_rotate hA) hcTurn
    (hω.isPhases_rotate hph) (0 : ℤ) le_rfl
    (by have := span_pos (isConnectedSkew_rotate hA); omega))
  simp only [hca, hcTurn, portDecode, zero_mul, zero_add, Xw_zero] at hsPort htPort
  rw [MarkedInner.rotate_compose hA.2.1 ω] at htPort
  have hlow := (ordinary_first_mark_closed_words hω hca hf hph hA
    (k := s) (by have := hph.1; omega) hs.le).1
  have hhigh := (ordinary_turned_first_mark_closed_words hω hca hf hph hA
    (k := t) ht.le hph.2.2.2.1.le).1
  rw [hsPort, ite_eq_left rfl] at hlow
  rw [htPort, ite_eq_left rfl] at hhigh
  have hsr : 1 ≤ s := hph.1
  have htr : 1 ≤ t := by omega
  have htn : t < (span ω.W : ℤ) := hph.2.2.2.1
  rw [Xw_of_mem hsr hs] at hlow
  rw [Yw_of_mem htr htn] at hhigh
  exact ⟨mem_flagI.mpr ⟨hsr, hs, by omega⟩, mem_flagC.mpr ⟨htr, htn, by omega⟩⟩

/-- The actual ordinary two-tail source supplies its literals, its two proper weak inverses
and its inclusive first cuts. The original whole transports the cuts to the unchanged mate. -/
theorem ordinary_two_tail_pinch_of_cellSchur_eq {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hca : ω.case = .a) (hf : 2 ≤ ω.period) {s t : ℤ}
    (hph : ω.IsPhases s t) (hs : s < ω.widthZ) (ht : 0 < t)
    {A H : Diagram} (hA : IsConnectedSkew A) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose A) = cellSchur H)
    (hnon : ¬ OrdinaryZeroSpans ω.W s t) (α : markedCapLowerField ω.width) :
    ∀ n ≤ ω.width,
      (directedMarkedCapSlope (ω.compose A) ω.width *
        directedMarkedCapSlope (rotate (ω.compose A)) ω.width).coeff n = 0 ∧
      (directedMarkedCapSlope H ω.width * directedMarkedCapSlope (rotate H) ω.width).coeff n =
        0 := by
  have hF := hω.1.isConnectedSkew_compose hA
  obtain ⟨hw, cF, cFr⟩ := ordinary_source_marked_square_cuts hω hf hA
  obtain ⟨cH, cHr⟩ := paired_physical_square_cut_of_whole hF hH hwhole (by omega) cF cFr
  obtain ⟨hs', ht'⟩ := ordinary_source_contact_flags hω hca hf hph hs ht hA
  let labels := ordinarySourceCapLabels_of_compose hω hca hf hph hA
  obtain ⟨lo, hi, hlo, hhi⟩ := ordinary_source_cap_inverses labels
  exact ordinary_pinch_of_transported_first_cuts hF hH hwhole hω.nonemptyMark.2.1 hw
    cF cFr cH cHr hs' ht' hnon labels lo hi hlo hhi α

end SkewRestorationBash
