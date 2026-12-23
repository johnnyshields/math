/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedMateCuts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedAssemble

/-!
# The cuts after the leading component, from the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The source neutral head has separate components `[0, d]`, `[w - d, w]` ...
Thus the two cuts separating the middle `[d + 1, w - d - 1]` hold through both ends and transfer."

A cut of the mate boards at `q`, in both readings, is a cut of the source boards at `q`: the transfer
of `isCut_transfer` is symmetric in the two boards.  A cut of the proper board of a profile at `q` is
the height `1` of its word at `q - 1` (`height_of_isCut`: the selected square has equally many rows
and columns before `q`).  So the heights `H(t p + d) = H(N - (t p + d + 1)) = 1` follow from the cuts
of the two mate readings at `t p + d + 1`, that is, from the statement that the leading components of
the two mate heads close at `d`; the heights of the neutral head `1` follow by `hneutral`.
`lem_tied_leading_chart_mate` is `lem_tied_leading_chart_ends` with `hlead`, `htrail` replaced by those
two mate cuts.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **A cut of a padded inverse balances the selection.**  The selected rows and columns before the cut
position are equally many. -/
theorem card_lt_eq_of_isCut {m : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {q : ℕ} (hc : IsCut L q) :
    (I.filter fun i : Fin (m + 1) => (i : ℕ) < q).card =
      (C.filter fun i : Fin (m + 1) => (i : ℕ) < q).card := by
  classical
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hL)
  have hweak := padded_col_le_row hL e he
  refine (Finset.card_bij (fun (c : Fin (m + 1)) hc' =>
    ((e ⟨c, (Finset.mem_filter.mp hc').1⟩ : I) : Fin (m + 1))) ?_ ?_ ?_).symm
  · intro c hc'
    have hcC := (Finset.mem_filter.mp hc').1
    have hcq := (Finset.mem_filter.mp hc').2
    exact Finset.mem_filter.mpr ⟨(e ⟨c, hcC⟩).2,
      balanced_of_isCut he hweak hL hc ⟨c, hcC⟩ hcq⟩
  · intro c hc' c' hc'' h
    have := e.injective (Subtype.ext h)
    exact congrArg (fun x : C => (x : Fin (m + 1))) this
  · intro b hb
    have hbI := (Finset.mem_filter.mp hb).1
    have hbq := (Finset.mem_filter.mp hb).2
    refine ⟨((e.symm ⟨b, hbI⟩ : C) : Fin (m + 1)), Finset.mem_filter.mpr ⟨(e.symm ⟨b, hbI⟩).2, ?_⟩, ?_⟩
    · have h1 := hweak (e.symm ⟨b, hbI⟩)
      rw [Equiv.apply_symm_apply] at h1
      exact lt_of_le_of_lt h1 hbq
    · simp

/-- **A cut of the proper board is the height `1` of the word.** -/
theorem height_of_isCut {r : ℕ} (P : Profile (r + 1)) {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ Prof.span P)
    (h : IsCut (Prof.properPaddedInverse P) q) : heightB P.cells (q - 1) = 1 := by
  classical
  have hcard := card_lt_eq_of_isCut (Prof.isPaddedInverse_properPaddedInverse P) h
  refine (Domino.cut_iff_heightB P (show q - 1 < Prof.span P by omega)).mp ?_
  have e1 : ∀ S : Finset (Fin (Prof.span P + 1)),
      (S.filter fun i : Fin (Prof.span P + 1) => (i : ℕ) ≤ q - 1) =
        S.filter fun i : Fin (Prof.span P + 1) => (i : ℕ) < q := fun S =>
    Finset.filter_congr fun i _ => by omega
  rw [e1, e1]
  exact hcard

/-- **The heights of the source at `q - 1` and `N - q` from the cuts of the mate at `q`.** -/
theorem source_heights_of_mate_cuts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : q ≤ Prof.span PF) (c1 : IsCut (hm ▸ Prof.properPaddedInverse PH) q)
    (c2 : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) q) :
    heightB PF.cells (q - 1) = 1 ∧ heightB PF.cells (Prof.span PF - q) = 1 := by
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hF, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχ : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  obtain ⟨t1, t2⟩ := isCut_transfer hH hF h0H h0F hlH hlF hχ.symm c1 c2
  refine ⟨height_of_isCut PF hq1 hq t1, ?_⟩
  have t3 : IsCut (Prof.properPaddedInverse PF) (Prof.span PF + 1 - q) := by
    have := isCut_antiT_of (antiT (Prof.properPaddedInverse PF)) (d := Prof.span PF + 1 - q)
      (by omega) (by rw [show Prof.span PF + 1 - (Prof.span PF + 1 - q) = q by omega]; exact t2)
    rwa [antiT_antiT] at this
  have := height_of_isCut PF (q := Prof.span PF + 1 - q) (by omega) (by omega) t3
  rwa [show Prof.span PF + 1 - q - 1 = Prof.span PF - q by omega] at this

/-- **The heights of the neutral head `1` from those of the internal head `t`.**  Internal heads with
the same lists have the same height at every phase. -/
theorem heights_head_one_of_internal (X Y : ℕ → ℤ) {M p w d t : ℕ} (hp : 1 ≤ p) (hdw : d + 1 ≤ w)
    (ht1 : 1 ≤ t) (htM : t < M)
    (hbin : ∀ k, k ≤ M * p + w → (X k = 0 ∨ X k = 1) ∧ (Y k = 0 ∨ Y k = 1))
    (hneutral : ∀ j, 1 ≤ j → j < M → headLists X Y p w j = headLists X Y p w 1)
    (hcut : ∀ j, j < M → wordHeight X Y ((j + 1) * p - 1) = 1)
    (hlead : wordHeight X Y (t * p + d) = 1)
    (htrail : wordHeight X Y (M * p + w - (t * p + d + 1)) = 1) :
    wordHeight X Y (p + d) = 1 ∧ wordHeight X Y (p + (w - d - 1)) = 1 := by
  have hpre : ∀ j, 1 ≤ j → j < M → wordHeight X Y (j * p - 1) = 1 := fun j hj1 hjM => by
    have := hcut (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  have hjp : ∀ j, 1 ≤ j → 1 ≤ j * p := fun j hj => Nat.mul_pos hj hp
  have hbound : ∀ j, j < M → j * p + w ≤ M * p + w := fun j hj => by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p hj.le
    omega
  have hcong : ∀ j, 1 ≤ j → j < M → ∀ r, r ≤ w →
      wordHeight X Y (j * p + r) = wordHeight X Y (1 * p + r) := by
    intro j hj1 hjM r hr
    have hM1 : 1 < M := by omega
    refine height_block_congr X Y p w j 1 (hjp j hj1) (by simpa using hp) ?_ ?_ (hneutral j hj1 hjM)
      hr
    · intro i hi
      have h1 := hbin (j * p + i) (by have := hbound j hjM; omega)
      have h2 := hbin (1 * p + i) (by
        have : 1 * p ≤ M * p := Nat.mul_le_mul_right p hM1.le
        omega)
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · rw [hpre j hj1 hjM, hpre 1 le_rfl hM1]
  have hMt : M - t < M := by omega
  have hMt1 : 1 ≤ M - t := by omega
  have e : M * p + w - (t * p + d + 1) = (M - t) * p + (w - d - 1) := by
    have : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  refine ⟨?_, ?_⟩
  · have := hcong t ht1 htM d (by omega)
    rw [one_mul] at this
    rw [← this]; exact hlead
  · rw [e] at htrail
    have := hcong (M - t) hMt1 hMt (w - d - 1) (by omega)
    rw [one_mul] at this
    rw [← this]; exact htrail

/-- **`lem:tied`, the leading interval of a ribbon chart, from the cuts of the mate.**
`lem_tied_leading_chart_ends` with the heights of the source neutral head (`hlead`, `htrail`) replaced
by the statement that the leading components of the two mate heads at `t` close at `d`: the boards of
the mate have cuts at `t p + d + 1` in both readings (`hcutM`). -/
theorem lem_tied_leading_chart_mate {F : Diagram} {χ : Chart} {p : ℕ}
    (hchart : IsProperLegalOfPitch χ p) (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {t d : ℕ} (ht1 : 1 ≤ t)
    (ht : t < span χ.D) (hd0 : 0 < d) (hdw : d + 1 ≤ χ.ω.width)
    -- no internal head of the mate spans
    (hnosp : ∀ t, 1 ≤ t → t < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0)
    -- the leading components of the two mate heads close at `d`
    (hcutM : IsCut (hm ▸ Prof.properPaddedInverse PH) (t * p + (d + 1)) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p + (d + 1)))
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1)
    -- the tied signatures of the mate
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH ∧ Fin.last d ∈ winSel (t * p) d hw IH ∧
        NoStart (winSel (t * p) d hw CH) (winSel (t * p) d hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (0 : Fin (d + 1)) ∈ winSel (t * p) d hw CH' ∧ Fin.last d ∈ winSel (t * p) d hw IH' ∧
        NoStart (winSel (t * p) d hw CH') (winSel (t * p) d hw IH'))
    (hassoc : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw CH →
        ∃ h : d + 1 ≤ Prof.span PF + 1, winEmb 0 d (by omega) x ∈ CH) ∧
      (∀ x : Fin (d + 1), x ≠ 0 → x ∈ winSel (t * p) d hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : d + 1 ≤ Prof.span PF + 1,
          winEmb 0 d (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hneutral := source_heads_eq_of_nospan hchart hF' hD PF PH v hFeq hS hm (by omega) hnosp
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := hchart.span_data hF'
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF'
    exact isConnectedSkew_translate t (hchart.1.2.2.2.isConnectedSkew_compose hchart.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hchart.1 hF' hchart.2 rfl hp hM hwp hspanF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have h2 : ∀ j, j < span χ.D → heightB PF.cells ((j + 1) * p - 1) = 1 := by
    intro j hj
    obtain ⟨e1, e2, -⟩ := hfacts j hj
    rw [hhF _ (by
      have := Nat.mul_le_mul_right p (show j + 1 ≤ span χ.D by omega)
      omega), ← e2, ← e1]
    exact hD.2 j hj
  have hB := PF.isConnectedSkew_cells
  have hcw := closedWord_wordX_wordY hB
  have hN' : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [Prof.span_cells]; exact hspanP
  have hbin : ∀ k, k ≤ span χ.D * p + χ.ω.width →
      (wordX PF.cells k = 0 ∨ wordX PF.cells k = 1) ∧ (wordY PF.cells k = 0 ∨ wordY PF.cells k = 1) :=
    fun k hk => hcw.binary_le (by rw [hN']; exact hk)
  -- the heights at the head `t` from the cuts of the mate
  obtain ⟨htd1, htd2⟩ := source_heights_of_mate_cuts PF PH hS hm
    (q := t * p + (d + 1)) (by omega) (by
      have : t * p ≤ span χ.D * p := Nat.mul_le_mul_right p ht.le
      omega) hcutM.1 hcutM.2
  have e1 : t * p + (d + 1) - 1 = t * p + d := by omega
  rw [e1] at htd1
  have e2 : Prof.span PF - (t * p + (d + 1)) = span χ.D * p + χ.ω.width - (t * p + d + 1) := by
    rw [hspanP]; omega
  rw [e2] at htd2
  obtain ⟨hlead, htrail⟩ := heights_head_one_of_internal (wordX PF.cells) (wordY PF.cells)
    (M := span χ.D) (p := p) (w := χ.ω.width) (d := d) (t := t) (by omega) hdw ht1 ht hbin
    hneutral h2 htd1 htd2
  exact lem_tied_leading_chart_ends hchart hF' hD PF PH v hFeq hS hm ht1 ht hd0 hdw hnosp hlead
    htrail hw hspanp hspanm hassoc

end SkewRestorationClock.Operators
