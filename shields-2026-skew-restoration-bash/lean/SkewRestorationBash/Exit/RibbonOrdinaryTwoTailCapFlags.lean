/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCapFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapWords

/-!
# Literal end flags of the two source caps of an ordinary two-tail mark

For phases \(s<w\) and \(0<t\) the forward cap of the source omits the row \(s\), and the turned
cap omits the row \(w-t\).  With one tail the turned cap omitted the terminal row.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw
  mem_betaX_rotate)
open SkewCoframeRigidity.Coframe (rowSet colSet rowPos colPos rowPos_cast colPos_cast colPos_pos)

variable {N M p w : ℕ}
local notation "Seat" => Fin (w + 1)

-- TODO-COPIED from `OrdinaryOneTailCapFlags` (private there): `capSeatLabel`,
-- `cap_seat_label_injective`, `cap_seat_image_mem`, `cap_first_clip`, `cap_first_row_zero`,
-- `cap_first_omission_of_words`.
private abbrev capSeatLabel (i : Seat) : ℤ := i.val

private theorem cap_seat_label_injective :
    Function.Injective (capSeatLabel (w := w)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

private theorem cap_seat_image_mem (S : Finset Seat) (i : Seat) :
    capSeatLabel i ∈ S.image capSeatLabel ↔ i ∈ S := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    exact cap_seat_label_injective he ▸ hj
  · exact Finset.mem_image_of_mem _


private theorem cap_first_clip (D : NoTailRead N) (A : OneTailActualCap D.diagram w)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1)
    (i : Seat) (hi : 0 < i.val) :
    (i ∈ A.rows ↔ capSeatLabel i ∈ betaX D.diagram) ∧
      (i ∈ A.cols ↔ capSeatLabel i ∈ betaY D.diagram) := by
  have hf := driver_proper_flags D (strideWindow ha i) (by change 0 < 0 + i.val; omega)
  have h := one_tail_original_cap_flag_ranges D A hc ha i
  have hv : ((strideWindow ha i).val : ℤ) = capSeatLabel i := by
    change ((0 + i.val : ℕ) : ℤ) = (i.val : ℤ)
    rw [Nat.zero_add]
  rw [hv] at hf
  exact ⟨h.1.symm.trans hf.1, h.2.symm.trans hf.2⟩

private theorem cap_first_row_zero (D : NoTailRead N) (A : OneTailActualCap D.diagram w)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1) :
    0 ∉ A.rows := by
  intro hr
  obtain ⟨i, hi⟩ := (one_tail_original_cap_flag_ranges D A hc ha 0).1.mpr hr
  exact whole_proper_rows_ne_zero _ D.top i (hi.trans (Fin.ext rfl))

private theorem cap_first_omission_of_words (D : NoTailRead N) (A : OneTailActualCap D.diagram w)
    (hD : IsConnectedSkew D.diagram) {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (hDspan : w < span D.diagram)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1)
    (C : OneTailClosedFlags U w) (s : Seat) (hs : Xw U (capSeatLabel s) = 1)
    (hwords : ∀ k : ℤ, 0 ≤ k → k ≤ w →
      Xw D.diagram k = Xw U k - (if k = capSeatLabel s then 1 else 0) ∧
      Yw D.diagram k = Yw U k) :
    C.OmitsRow A.physicalBoard s := by
  have hsr : s ∈ C.rows := by
    apply (cap_seat_image_mem C.rows s).mp
    have hr : C.rows.image capSeatLabel = betaX U := C.row_labels
    rw [hr, mem_betaX_iff_Xw hU, hUw]
    have ht := s.isLt
    refine ⟨?_, by change (s.val : ℤ) ≤ w; omega, hs⟩
    by_contra hn
    have hval : s.val = 0 := by change ¬1 ≤ (s.val : ℤ) at hn; omega
    have he : s = 0 := Fin.ext (by rw [Fin.val_zero]; exact hval)
    rw [he, show capSeatLabel (0 : Seat) = 0 from by simp [capSeatLabel], Xw_zero] at hs
    omega
  have check (i : Seat) (hi : i ≠ 0) := cap_first_clip D A hc ha i
    (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))
  refine ⟨hsr, ?_, ?_⟩
  · ext i
    by_cases hi : i = 0
    · subst i
      have h0 : (0 : Seat) ∉ C.rows := by
        have hr : C.rows.image capSeatLabel = betaX U := C.row_labels
        rw [← cap_seat_image_mem C.rows, hr, mem_betaX_iff_Xw hU]
        simp [capSeatLabel]
      exact iff_of_false (cap_first_row_zero D A hc ha) (fun h => h0 (Finset.mem_of_mem_erase h))
    have hw : capSeatLabel i ≤ (w : ℤ) := by
      change (i.val : ℤ) ≤ w
      have := i.isLt
      omega
    have hz : 1 ≤ capSeatLabel i := by
      change 1 ≤ (i.val : ℤ)
      have := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      omega
    have hword := (hwords (capSeatLabel i) (by omega) hw).1
    change i ∈ A.rows ↔ i ∈ C.rows.erase s
    have hr : C.rows.image capSeatLabel = betaX U := C.row_labels
    have hDspan' : (w : ℤ) < span D.diagram := by exact_mod_cast hDspan
    have hb := hw.trans hDspan'.le
    rw [(check i hi).1, Finset.mem_erase, ← cap_seat_image_mem C.rows, hr,
      mem_betaX_iff_Xw hD, mem_betaX_iff_Xw hU, hUw, hword]
    simp only [hz, hb, hw, true_and]
    by_cases e : i = s
    · subst i
      simp [hs]
    · have hne : capSeatLabel i ≠ capSeatLabel s :=
        fun h => e (Fin.ext (Int.ofNat_inj.mp h))
      simp [e, hne]
  · ext i
    by_cases hi : i = 0
    · subst i
      change (0 : Seat) ∈ A.cols ↔ 0 ∈ C.cols.erase 0
      exact iff_of_false A.no_zero (by simp)
    have hw : capSeatLabel i ≤ (w : ℤ) := by
      change (i.val : ℤ) ≤ w
      have := i.isLt
      omega
    have hz : 0 ≤ capSeatLabel i := by unfold capSeatLabel; positivity
    have hy := (hwords (capSeatLabel i) hz hw).2
    change i ∈ A.cols ↔ i ∈ C.cols.erase 0
    have hc' : C.cols.image capSeatLabel = betaY U := C.col_labels
    have hDspan' : (w : ℤ) < span D.diagram := by exact_mod_cast hDspan
    have hb := hw.trans_lt hDspan'
    rw [(check i hi).2, Finset.mem_erase, and_iff_right hi, ← cap_seat_image_mem C.cols,
      hc', mem_betaY_iff_Yw hD, mem_betaY_iff_Yw hU, hUw, hy]
    simp only [hz, hb, true_and]
    by_cases htop : capSeatLabel i < (w : ℤ)
    · simp only [htop, true_and]
    · have he : capSeatLabel i = (span U : ℤ) := by rw [hUw]; omega
      have hyu := Yw_span (span_pos hU)
      rw [← he] at hyu
      simp [hyu]


/-- The literal source cap words of a two-tail mark give both physical cap omissions: the forward
cap omits the row \(s\) and the turned cap omits the row \(w-t\). -/
theorem two_tail_source_cap_flags {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    {s t : ℤ} (hph : ω.IsPhases s t) (ht : 0 < t)
    (hsize : span (ω.compose D) = N + 1)
    (A : OneTailActualCap (ω.compose D) ω.width)
    (B : OneTailActualCap (rotate (ω.compose D)) ω.width) :
    let hW := hω.nonemptyMark.2.1
    let C := OneTailClosedFlags.ofSpan ω.W hW rfl
    let C' := OneTailClosedFlags.ofSpan (rotate ω.W) (isConnectedSkew_rotate hW) span_rotate
    ∃ a b : Fin (ω.width + 1), (a.val : ℤ) = s ∧ (b.val : ℤ) = ω.width - t ∧
      C.OmitsRow A.physicalBoard a ∧ C'.OmitsRow B.physicalBoard b ∧
      A.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile ω.W).2) ∧
      B.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile (rotate ω.W)).2) := by
  intro hW C C'
  let w := ω.width
  let F := ω.compose D
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hD
  obtain ⟨hwidth, hc, hc'⟩ := ordinary_source_marked_square_cuts hω hp hD
  have hbound : 0 + (w + 1) ≤ N + 1 := by rw [← hsize]; omega
  let f := oneTailOriginalRead F hF hsize
  have h1 : 1 ≤ s := hph.1
  have hle : s ≤ (w : ℤ) := hph.2.1
  have htw : t < (w : ℤ) := hph.2.2.2.1
  have ht0 : 0 ≤ t := hph.2.2.1
  have hsA := Int.toNat_of_nonneg (show 0 ≤ s by omega)
  have hbA := Int.toNat_of_nonneg (show 0 ≤ (w : ℤ) - t by omega)
  let a : Fin (w + 1) := ⟨s.toNat, by omega⟩
  let b : Fin (w + 1) := ⟨((w : ℤ) - t).toNat, by omega⟩
  have ha : capSeatLabel a = s := hsA
  have hb : capSeatLabel b = (w : ℤ) - t := hbA
  have hw : span ω.W = w := rfl
  have hwr : span (rotate ω.W) = w := span_rotate
  have hcontact := ordinary_source_hh_live_contacts hω hD hHH hp hph
  have hA : C.OmitsRow A.physicalBoard a := by
    apply cap_first_omission_of_words (f false) A hF hW hw hwidth hc hbound C a
    · rw [ha]
      exact hcontact.1
    · intro k hk hk'
      rw [ha]
      exact ordinary_first_mark_closed_words hω hHH hp hph hD hk hk'
  have hwidth' : w < span (rotate F) := by rwa [span_rotate]
  have hB : C'.OmitsRow B.physicalBoard b := by
    apply cap_first_omission_of_words (f true) B (isConnectedSkew_rotate hF)
      (isConnectedSkew_rotate hW) hwr hwidth' hc' hbound C' b
    · rw [hb]
      have hr := terminal_closed_words_rotate hW (x := t) ht0 (by rw [hw]; omega)
      rw [hw] at hr
      rw [hr.1]
      exact hcontact.2
    · intro k hk hk'
      rw [hb]
      have hn : (w : ℤ) - (w - k) = k := by ring
      have he := ordinary_turned_first_mark_closed_words hω hHH hp hph hD
        (k := (w : ℤ) - k) (by omega) (by change (w : ℤ) - k ≤ w; omega)
      change Xw (rotate F) ((w : ℤ) - (w - k)) = _ ∧
        Yw (rotate F) ((w : ℤ) - (w - k)) = _ at he
      have hr := terminal_closed_words_rotate hW (x := (w : ℤ) - k) (by omega) (by rw [hw]; omega)
      rw [hw, hn] at hr
      rw [hn, ← hr.1, ← hr.2] at he
      change Xw (rotate F) k = Xw (rotate ω.W) k - (if k = (w : ℤ) - t then 1 else 0) ∧
        Yw (rotate F) k = Yw (rotate ω.W) k
      simpa only [show (w : ℤ) - k = t ↔ k = (w : ℤ) - t by omega] using he
  refine ⟨a, b, ha, hb, hA, hB, ?_, ?_⟩
  · rw [show A.cols = C.cols.erase 0 from hA.2.2]
    exact C.proper_column_labels
  · rw [show B.cols = C'.cols.erase 0 from hB.2.2]
    exact C'.proper_column_labels

end SkewRestorationBash
