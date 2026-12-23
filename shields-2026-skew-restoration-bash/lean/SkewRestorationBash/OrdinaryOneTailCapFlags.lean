/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricDriver
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.TerminalNativeDictionary

/-!
# Literal end flags of the original one-tail windows

The original cap ranks and contact separation concern actual placed flags.
These conversions between square-window flags and closed words retain the
true outside seats, and do not identify either cap of coequal diagrams
(`subsec:asymmetric-bit-allocations-e10`, `subsec:asymmetric-bit-allocations-e13`).
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewRibbonPeriod (betaX betaY mem_betaX_iff_Xw mem_betaY_iff_Yw
  mem_betaX_rotate)
open SkewCoframeRigidity.Coframe (rowSet colSet rowPos colPos rowPos_cast colPos_cast colPos_pos)

variable {N M p w : ℕ}
local notation "Seat" => Fin (w + 1)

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

private theorem cap_seat_image_erase (S : Finset Seat) (i : Seat) :
    (S.erase i).image capSeatLabel = (S.image capSeatLabel).erase (capSeatLabel i) := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => hji (cap_seat_label_injective h),
      Finset.mem_image_of_mem _ hj⟩
  · intro hk
    obtain ⟨hki, hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
      ⟨fun h => hki (congrArg capSeatLabel h), hj⟩)

private theorem cap_closed_labels (S : Finset ℤ) (h : ∀ k ∈ S, 0 ≤ k ∧ k ≤ (w : ℤ)) :
    ((Finset.univ : Finset Seat).filter (fun i => capSeatLabel i ∈ S)).image capSeatLabel = S := by
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hi).2
  · intro hk
    obtain ⟨h0, hw⟩ := h k hk
    let i : Seat := ⟨k.toNat, by have ht := Int.toNat_of_nonneg h0; omega⟩
    have hi : capSeatLabel i = k := Int.toNat_of_nonneg h0
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hk⟩, hi⟩

/-- The closed flags of a connected mark are its actual complete lists in
its own origin, including its two distinct exterior flags. -/
noncomputable def OneTailClosedFlags.ofSpan (D : Diagram) (hD : IsConnectedSkew D)
    (hw : span D = w) : OneTailClosedFlags D w where
  rows := Finset.univ.filter (fun i => capSeatLabel i ∈ betaX D)
  cols := Finset.univ.filter (fun i => capSeatLabel i ∈ betaY D)
  row_labels := cap_closed_labels _ fun k hk => by
    obtain ⟨h0, h1, _⟩ := (mem_betaX_iff_Xw hD k).mp hk
    rw [hw] at h1
    exact ⟨by omega, h1⟩
  col_labels := cap_closed_labels _ fun k hk => by
    obtain ⟨h0, h1, _⟩ := (mem_betaY_iff_Yw hD k).mp hk
    rw [hw] at h1
    exact ⟨h0, h1.le⟩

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

/-- Numerical proper columns are the closed actual columns minus the true exterior zero. -/
theorem OneTailClosedFlags.proper_column_labels {U : Diagram} (C : OneTailClosedFlags U w) :
    (C.cols.erase 0).map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile U).2) := by
  let P := (cellProfile U).2
  let B := profileBetaDiagram P
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    obtain ⟨hi0, hi⟩ := Finset.mem_erase.mp hi
    have hc : capSeatLabel i ∈ betaY U := by
      rw [← C.col_labels]
      exact (cap_seat_image_mem C.cols i).mpr hi
    change capSeatLabel i ∈ Finset.univ.image P.zeta at hc
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
    have hj' : j ≠ Fin.last _ := by
      intro he
      rw [he, P.zeta_last] at hj
      exact hi0 (Fin.ext (Int.ofNat_inj.mp (show (i.val : ℤ) = (0 : ℕ) from hj.symm)))
    let q : Fin (cellProfile U).1 := ⟨j.val, by
      by_contra hn
      exact hj' (Fin.ext (by rw [Fin.val_last]; have := j.isLt; omega))⟩
    have hq : q.castSucc = j := Fin.ext rfl
    have hp := colPos_cast B q
    change (SkewCoframeRigidity.Coframe.colPos B q : ℤ) =
      P.zeta q.castSucc - P.zeta (Fin.last _) at hp
    rw [hq, P.zeta_last, sub_zero, hj] at hp
    exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, Int.ofNat_inj.mp hp⟩
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have hp := colPos_cast B j
    change (SkewCoframeRigidity.Coframe.colPos B j : ℤ) =
      P.zeta j.castSucc - P.zeta (Fin.last _) at hp
    rw [P.zeta_last, sub_zero, hj] at hp
    have hmem : (k : ℤ) ∈ betaY U :=
      Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, hp.symm⟩
    have hne : k ≠ 0 := hj ▸ Nat.ne_of_gt (colPos_pos B j)
    rw [← C.col_labels] at hmem
    obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp hmem
    have he : i.val = k := Int.ofNat_inj.mp hei
    exact Finset.mem_map.mpr
      ⟨i, Finset.mem_erase.mpr ⟨fun h => hne (he.symm.trans (congrArg Fin.val h)), hi⟩, he⟩

/-- Numerical full rows include the actual terminal row, in addition
to the retained rows of the intrinsic proper flag board. -/
theorem OneTailClosedFlags.full_row_labels {U : Diagram} (C : OneTailClosedFlags U w)
    (hU : IsConnectedSkew U) (hw : span U = w) :
    C.rows.map Fin.valEmbedding = insert w (rowSet (profileBetaDiagram (cellProfile U).2)) := by
  let P := (cellProfile U).2
  let B := profileBetaDiagram P
  have ht : P.xi 0 = (w : ℤ) := by rw [← SkewRibbonPeriod.span_eq_xi_zero hU, hw]
  have hr (j : Fin (cellProfile U).1) : (rowPos B j : ℤ) = P.xi j.succ := by
    have he := rowPos_cast B j
    change (rowPos B j : ℤ) = P.xi j.succ - P.zeta (Fin.last _) at he
    rwa [P.zeta_last, sub_zero] at he
  ext k
  have hm : k ∈ C.rows.map Fin.valEmbedding ↔ (k : ℤ) ∈ betaX U := by
    rw [← C.row_labels]
    constructor
    · intro hk
      obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp hk
      exact Finset.mem_image.mpr ⟨i, hi, by exact_mod_cast hei⟩
    · intro hk
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hk
      exact Finset.mem_map.mpr ⟨i, hi, Int.ofNat_inj.mp he⟩
  rw [hm, Finset.mem_insert]
  constructor
  · intro hk
    change (k : ℤ) ∈ Finset.univ.image P.xi at hk
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
    revert hi
    refine Fin.cases ?_ (fun j hj => ?_) i
    · intro hi
      exact Or.inl (Int.ofNat_inj.mp (hi.symm.trans ht))
    · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Int.ofNat_inj.mp ((hr j).trans hj)⟩)
  · rintro (rfl | hk)
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, (hr j).symm⟩

private theorem cap_val_mem (A : Finset Seat) (i : Seat) :
    i.val ∈ A.map Fin.valEmbedding ↔ i ∈ A :=
  Finset.mem_map' Fin.valEmbedding

/-- Convert the exact numerical output of first-live calibration back
to a deletion in the actual closed flags of the chosen full mark. -/
theorem OneTailClosedFlags.omitsRow_of_numerical {U F : Diagram} (C : OneTailClosedFlags U w)
    (hU : IsConnectedSkew U) (hw : span U = w) (A : OneTailActualCap F w)
    (hcols : A.cols.map Fin.valEmbedding = colSet (profileBetaDiagram (cellProfile U).2))
    {a : ℕ} (ha : a ∈ insert w (rowSet (profileBetaDiagram (cellProfile U).2)))
    (hrows : A.rows.map Fin.valEmbedding =
      (insert w (rowSet (profileBetaDiagram (cellProfile U).2))).erase a) :
    ∃ i : Seat, i.val = a ∧ C.OmitsRow A.physicalBoard i := by
  have hR := C.full_row_labels hU hw
  rw [← hR] at ha hrows
  obtain ⟨i, hi, he⟩ := Finset.mem_map.mp ha
  change i.val = a at he
  refine ⟨i, he, hi, ?_, ?_⟩
  · change A.rows = C.rows.erase i
    ext j
    rw [← cap_val_mem A.rows j, hrows, Finset.mem_erase, cap_val_mem C.rows,
      Finset.mem_erase, ← he]
    exact and_congr ⟨fun h e => h (congrArg Fin.val e), fun h e => h (Fin.ext e)⟩ Iff.rfl
  · change A.cols = C.cols.erase 0
    ext j
    rw [← cap_val_mem A.cols j, hcols, ← C.proper_column_labels, cap_val_mem]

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

/-- The literal source cap words give both physical cap omissions. In the
turned direction the source column zero becomes an omitted terminal row;
translation of the lower copy does not change the placed closed words. -/
theorem ordinary_one_tail_source_cap_flags {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    {s : ℤ} (hph : ω.IsPhases s 0) (hsize : span (ω.compose D) = N + 1)
    (A : OneTailActualCap (ω.compose D) ω.width)
    (B : OneTailActualCap (rotate (ω.compose D)) ω.width) :
    let hW := hω.nonemptyMark.2.1
    let C := OneTailClosedFlags.ofSpan ω.W hW rfl
    let C' := OneTailClosedFlags.ofSpan (rotate ω.W) (isConnectedSkew_rotate hW) span_rotate
    ∃ a : Fin (ω.width + 1), (a.val : ℤ) = s ∧ C.OmitsRow A.physicalBoard a ∧
      C'.OmitsRow B.physicalBoard (Fin.last ω.width) ∧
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
  have hs₀ : 0 ≤ s := by omega
  have hsA := Int.toNat_of_nonneg hs₀
  let a : Fin (w + 1) := ⟨s.toNat, by omega⟩
  have ha : capSeatLabel a = s := hsA
  have hw : span ω.W = w := rfl
  have hwr : span (rotate ω.W) = w := span_rotate
  have hA : C.OmitsRow A.physicalBoard a := by
    apply cap_first_omission_of_words (f false) A hF hW hw hwidth hc hbound C a
    · rw [ha]
      exact (ordinary_source_hh_live_contacts hω hD hHH hp hph).1
    · intro k hk hk'
      rw [ha]
      exact ordinary_first_mark_closed_words hω hHH hp hph hD hk hk'
  have hwidth' : w < span (rotate F) := by rwa [span_rotate]
  have hB : C'.OmitsRow B.physicalBoard (Fin.last w) := by
    apply cap_first_omission_of_words (f true) B (isConnectedSkew_rotate hF)
      (isConnectedSkew_rotate hW) hwr hwidth' hc' hbound C' (Fin.last w)
    · change Xw (rotate ω.W) (w : ℤ) = 1
      rw [← hwr]
      exact Xw_span (span_pos (isConnectedSkew_rotate hW))
    · intro k hk hk'
      have hn : (w : ℤ) - (w - k) = k := by ring
      have he := ordinary_turned_first_mark_closed_words hω hHH hp hph hD
        (k := (w : ℤ) - k) (by omega) (by change (w : ℤ) - k ≤ w; omega)
      change Xw (rotate F) ((w : ℤ) - (w - k)) = _ ∧
        Yw (rotate F) ((w : ℤ) - (w - k)) = _ at he
      have hr := terminal_closed_words_rotate hW (x := (w : ℤ) - k) (by omega) (by rw [hw]; omega)
      rw [hw, hn] at hr
      rw [hn, ← hr.1, ← hr.2] at he
      change Xw (rotate F) k = Xw (rotate ω.W) k - (if k = (w : ℤ) then 1 else 0) ∧
        Yw (rotate F) k = Yw (rotate ω.W) k
      simpa only [show (w : ℤ) - k = 0 ↔ k = w by omega] using he
  refine ⟨a, ha, hA, hB, ?_, ?_⟩
  · rw [show A.cols = C.cols.erase 0 from hA.2.2]
    exact C.proper_column_labels
  · rw [show B.cols = C'.cols.erase 0 from hB.2.2]
    exact C'.proper_column_labels

private theorem cap_first_clip_int (D : NoTailRead N) (A : OneTailActualCap D.diagram w)
    (hc : HasPhysicalSquareCutBefore D.diagram (w + 1)) (ha : 0 + (w + 1) ≤ N + 1) :
    ∀ k : ℤ, 0 < k → k ≤ w →
      (k ∈ A.rows.image capSeatLabel ↔ k ∈ betaX D.diagram) ∧
        (k ∈ A.cols.image capSeatLabel ↔ k ∈ betaY D.diagram) := by
  intro k hk hw
  let i : Seat := ⟨k.toNat, by have := Int.toNat_of_nonneg hk.le; omega⟩
  have hi : capSeatLabel i = k := Int.toNat_of_nonneg hk.le
  have hpos : 0 < i.val := by change (0 : ℕ) < k.toNat; omega
  rw [← hi, cap_seat_image_mem, cap_seat_image_mem]
  exact cap_first_clip D A hc ha i hpos

/-- The two actual calibrated cap omissions give the original endpoint
words, with the terminal omission returned to its unturned column slot. -/
theorem ordinary_one_tail_end_words_of_calibrated_caps {H U : Diagram}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U)
    (hNH : span H = N + 1) (hw : 0 < w) (hUw : span U = w)
    {d : ℤ} (hd : 0 < d) (hsize : (span H : ℤ) = d + w)
    (hLeft : HasPhysicalSquareCutBefore H (w + 1))
    (hRight : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (C : OneTailClosedFlags U w) (C' : OneTailClosedFlags (rotate U) w)
    (a b : Seat) (hA : C.OmitsRow A.physicalBoard a) (hB : C'.OmitsRow B.physicalBoard b) :
    let s := (a.val : ℤ)
    let t := (w : ℤ) - b.val
    0 < s ∧ s ≤ w ∧ 0 ≤ t ∧ t < w ∧
      s ∈ betaX U ∧ t ∈ betaY U ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H k = Xw U k - (if k = s then 1 else 0) ∧ Yw H k = Yw U k) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ w →
        Xw H (d + k) = Xw U k ∧ Yw H (d + k) = Yw U k - (if k = t then 1 else 0)) := by
  intro s t
  have hr : C.rows.image capSeatLabel = betaX U := C.row_labels
  have hc : C.cols.image capSeatLabel = betaY U := C.col_labels
  have hr' : C'.rows.image capSeatLabel = betaX (rotate U) := C'.row_labels
  have hc' : C'.cols.image capSeatLabel = betaY (rotate U) := C'.col_labels
  have hI : A.rows.image capSeatLabel = (betaX U).erase s := by
    rw [show A.rows = C.rows.erase a from hA.2.1, cap_seat_image_erase, hr]
  have hC : A.cols.image capSeatLabel = (betaY U).erase 0 := by
    rw [show A.cols = C.cols.erase 0 from hA.2.2, cap_seat_image_erase, hc]
    simp [capSeatLabel]
  have hIo : B.rows.image capSeatLabel = (betaX (rotate U)).erase ((w : ℤ) - t) := by
    rw [show B.rows = C'.rows.erase b from hB.2.1, cap_seat_image_erase, hr']
    change _ = (betaX (rotate U)).erase ((w : ℤ) - ((w : ℤ) - b.val))
    rw [sub_sub_cancel]
  have hCo : B.cols.image capSeatLabel = (betaY (rotate U)).erase 0 := by
    rw [show B.cols = C'.cols.erase 0 from hB.2.2, cap_seat_image_erase, hc']
    simp [capSeatLabel]
  let f := oneTailOriginalRead H hH hNH
  have hbound : 0 + (w + 1) ≤ N + 1 := by
    have : (w : ℤ) < span H := by omega
    omega
  have hpair := ordinary_end_flags_of_directed_omissions hH hU
    (by exact_mod_cast hw) hd hsize (by exact_mod_cast hUw)
    _ _ _ _ hI hC hIo hCo
    (cap_first_clip_int (f false) A hLeft hbound)
    (cap_first_clip_int (f true) B hRight hbound)
  have hsa : s ∈ betaX U := by
    rw [← hr]
    exact Finset.mem_image_of_mem _ hA.1
  have htb' : capSeatLabel b ∈ betaX (rotate U) := by
    rw [← hr']
    exact Finset.mem_image_of_mem _ hB.1
  have htb := (mem_betaX_rotate hU _).mp htb'
  rw [hUw] at htb
  change t ∈ betaY U at htb
  obtain ⟨hs₀, hs₁, _⟩ := (mem_betaX_iff_Xw hU s).mp hsa
  obtain ⟨ht₀, ht₁, _⟩ := (mem_betaY_iff_Yw hU t).mp htb
  rw [hUw] at hs₁ ht₁
  exact ⟨by omega, hs₁, ht₀, ht₁, hsa, htb,
    ordinary_live_words_of_flag_deletions hH hU hd.le hsize (by exact_mod_cast hUw)
      hsa htb hpair.1 hpair.2⟩

end SkewRestorationBash
