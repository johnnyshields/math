/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/RibbonJoin.lean (ribbon join, with the two-varying-residues and ribbon-outer reductions)
import SkewRestorationClock.Ribbon.HeadPop
import SkewRestorationClock.Ribbon.Homog.Hrank
import SkewRestorationClock.Operators.SourceResidue
import SkewRestorationClock.Operators.TiedMiddle
import SkewRestorationClock.Ribbon.MateProfile
import SkewRestorationClock.Operators.UpperWitnesses
import SkewRestorationClock.Operators.UniqueEndWindow
import SkewRestorationClock.Operators.HeadsCuts

/-!
# The join for `prop:ribbon-outer`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, proof): "At positive width `prop:spanning` and the nonspanning arguments give the
initial inclusion in both readings.  Reflection gives the terminal inclusion.  The initial and
terminal populations are `w + 2`, `w` by the unit cuts.  Hence all but two slots are fixed on every
head."

`headSupp_incl_of_sel`: the inclusion of the support pairs of the heads of the closed words of a
profile `P` (`hincl` of `atMostTwoVary_mate_of_incl`) from the inclusions of the window selections of
the proper board (`Incl`, the inclusion of `lem:include`) in the two readings: the plus reading at
the windows `j p` (parts (A), (C): columns of the head `j` among those of the head `0`, rows of the
head `0` among those of the head `j`) and the turned reading at the windows `(M - j) p` (parts (D),
(B): columns of the head `M` among those of the head `j`, rows of the head `j` among those of the
head `M`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

theorem mem_headSupp_iff (B : Diagram) (p w j : ℕ) (ℓ : Label) (r : ℕ) :
    (ℓ, r) ∈ headSupp B p w j ↔ r < w + 1 ∧ support (wordX B) (wordY B) ℓ (j * p + r) = 1 := by
  simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range]

/-- **`hincl` from the inclusions of the window selections in the two readings.** -/
theorem headSupp_incl_of_sel {r : ℕ} (P : Profile (r + 1)) {p w M : ℕ} (hp : 1 ≤ p)
    (hconn : IsConnectedSkew P.cells) (hN : Prof.span P = M * p + w)
    (hw0 : 0 + (w + 1) ≤ Prof.span P + 1)
    (hA : ∀ j, 1 ≤ j → j < M → ∀ hws : j * p + (w + 1) ≤ Prof.span P + 1,
      Incl w (j * p) hw0 hws (Finset.univ.image (Prof.properCol P))
        (Finset.univ.image (Prof.properRow P)))
    (hB : ∀ j, 1 ≤ j → j < M → ∀ hws : (M - j) * p + (w + 1) ≤ Prof.span P + 1,
      Incl w ((M - j) * p) hw0 hws ((Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding)
        ((Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding)) :
    ∀ j, 1 ≤ j → j < M →
      headSupp P.cells p w j ⊆ headSupp P.cells p w 0 ∧
        headSupp P.cells p w M ⊆ headSupp P.cells p w j := by
  classical
  intro j h1 h2
  have hword : ∀ k, wordX P.cells k = 0 ∨ wordX P.cells k = 1 := fun k => by
    rw [Prof.wordX_cells]; split_ifs <;> simp
  have hwordY : ∀ k, wordY P.cells k = 0 ∨ wordY P.cells k = 1 := fun k => by
    rw [Prof.wordY_cells]; split_ifs <;> simp
  have hjp : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hmp : j * p ≤ M * p := Nat.mul_le_mul_right p h2.le
  have hjlt : j * p < M * p := Nat.mul_lt_mul_of_pos_right h2 (by omega)
  have hMp : 0 < M * p := by omega
  have hmp' : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
  have hws : j * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwM : M * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hwb : (M - j) * p + (w + 1) ≤ Prof.span P + 1 := by omega
  have hspanE : SkewGluing.span P.cells = M * p + w := by rw [Prof.span_cells]; exact hN
  set m := Prof.span P with hm
  set Ci := Finset.univ.image (Prof.properCol P) with hCi
  set Ii := Finset.univ.image (Prof.properRow P) with hIi
  have hAj := hA j h1 h2 hws
  have hBj := hB j h1 h2 hwb
  constructor
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    cases ℓ
    · -- the label X: the row r of the head 0 lies in the head j
      simp only [support] at hs ⊢
      by_contra hne
      have hX0 : wordX P.cells (0 * p + r) = 1 := by
        rcases hword (0 * p + r) with h | h
        · exfalso; apply hne; rw [h]; norm_num
        · exact h
      have hmem0 : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel 0 w hw0 Ii :=
        (mem_winSel_rows P hw0 _).mpr ⟨by simpa using hX0, by simp; omega⟩
      have hmemj := hAj.1 hmem0
      have := ((mem_winSel_rows P hws _).mp hmemj).1
      simp only at this
      omega
    · -- the label Y: the column of the head j lies in the head 0
      simp only [support] at hs ⊢
      by_cases hr0 : r = 0
      · subst hr0; simpa using wordY_zero P.cells
      · have hx : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (j * p) w hws Ci :=
          (mem_winSel_cols P hws _).mpr ⟨hs, by simp; omega⟩
        rcases Finset.mem_insert.mp (hAj.2 hx) with h | h
        · exfalso; apply hr0; simpa [Fin.ext_iff] using h
        · simpa using ((mem_winSel_cols P hw0 _).mp h).1
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    have hwr : (m + 1 - ((M - j) * p + (w + 1))) = j * p := by omega
    have hw0r : (m + 1 - (0 + (w + 1))) = M * p := by omega
    have hrw : (m + 1 - ((M - j) * p + (w + 1))) + (w + 1) ≤ m + 1 := by omega
    have hrw0 : (m + 1 - (0 + (w + 1))) + (w + 1) ≤ m + 1 := by omega
    cases ℓ
    · -- X: the row r of the head j lies in the head M
      simp only [support] at hs ⊢
      by_contra hne
      have hXj : wordX P.cells (j * p + r) = 1 := by
        rcases hword (j * p + r) with h | h
        · exfalso; apply hne; rw [h]; norm_num
        · exact h
      have hmj : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (j * p) w hws Ii :=
        (mem_winSel_rows P hws _).mpr ⟨hXj, by simp; omega⟩
      have hrev : Fin.rev (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel ((M - j) * p) w hwb
          (Ii.map Fin.revPerm.toEmbedding) := by
        rw [mem_winSel_rev hwb hrw, Fin.rev_rev, winSel_congr_pos hwr hrw hws]
        exact hmj
      rcases Finset.mem_insert.mp (hBj.2 hrev) with h | h
      · have : r = w := by
          have := congrArg Fin.val h
          simp [Fin.val_rev] at this; omega
        subst this
        have := wordX_span hconn
        rw [hspanE] at this
        simp at hs
        omega
      · rw [mem_winSel_rev hw0 hrw0, Fin.rev_rev, winSel_congr_pos hw0r hrw0 hwM] at h
        have := ((mem_winSel_rows P hwM _).mp h).1
        simp only at this
        omega
    · -- Y: the column of the head M lies in the head j
      simp only [support] at hs ⊢
      have hx : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (M * p) w hwM Ci :=
        (mem_winSel_cols P hwM _).mpr ⟨hs, by simp; omega⟩
      have hrev : Fin.rev (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel 0 w hw0
          (Ci.map Fin.revPerm.toEmbedding) := by
        rw [mem_winSel_rev hw0 hrw0, Fin.rev_rev, winSel_congr_pos hw0r hrw0 hwM]
        exact hx
      have hrev' := hBj.1 hrev
      rw [mem_winSel_rev hwb hrw, Fin.rev_rev, winSel_congr_pos hwr hrw hws] at hrev'
      exact ((mem_winSel_cols P hws _).mp hrev').1

/-- **At positive private width, at most two labeled residues of every connected mate vary, from the
inclusions of the window selections in the two readings** (the join for `prop:ribbon-outer`).  The
inputs `hA` (plus reading, windows `j p`) and `hB` (turned reading, windows `(M - j) p`) are the
inclusions of `lem:include` for the internal heads of the mate profile. -/
theorem atMostTwoVary_of_selIncl {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ}
    (PF : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) (hw2 : χ.ω.width + 2 ≤ p)
    {L M' : ℕ} (hL : p = χ.ω.width + 1 + L + 1) (hM' : span χ.D = M' + 1)
    (e : (Finset.univ.image (Prof.properCol PF)) ≃ (Finset.univ.image (Prof.properRow PF)))
    (he : ∀ c d : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) < (d : Fin (Prof.span PF + 1)) →
          ((e c : Fin (Prof.span PF + 1)) : ℕ) < ((e d : Fin (Prof.span PF + 1)) : ℕ))
    (hweak : ∀ c : (Finset.univ.image (Prof.properCol PF)),
        ((c : Fin (Prof.span PF + 1)) : ℕ) ≤ ((e c : Fin (Prof.span PF + 1)) : ℕ))
    (hsel : ∀ (PH : Profile (r + 1)) (v' : ℤ × ℤ), H = translate v' PH.cells →
      PF.schur = PH.schur → ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))) :
    (diagramVariesSet H p).card ≤ 2 := by
  obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile PF v hFeq hH hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    have : Prof.span PF = span χ.D * p + χ.ω.width := by
      rw [← hspanF, hFeq, SkewGluing.span_translate]
      unfold Prof.span
      exact (Prof.span_cells (P := PF)).symm
    rw [this, hM']
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hPS)
  have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
    rw [← hsp, Prof.span_cells]; exact hspanPF
  have hNP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [← hN]; exact (Prof.span_cells (P := PH)).symm
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have : 0 ≤ (M' + 1) * p := Nat.zero_le _
    omega
  obtain ⟨hA, hB⟩ := hsel PH v' hHeq hPS hw0
  have hincl := headSupp_incl_of_sel PH (by omega) PH.isConnectedSkew_cells hNP hw0
    (fun j h1 h2 hws => hA j h1 h2 hws) (fun j h1 h2 hws => hB j h1 h2 hws)
  rw [hHeq, diagramVariesSet_translate PH.isConnectedSkew_cells]
  exact atMostTwoVary_of_incl hχ hF hD PF PH v hFeq hPS hw2 hL hM' e he hweak
    (Homog.chart_private_rank hχ hF hD PF PH v hFeq hPS hw2 hL hM' e he hweak) hincl

/-- **The inclusions of `lem:include` for the internal heads of the mate, in both readings** (the
four parts (A)-(D)): for a proper legal ribbon chart and a mate profile `PH` with the Schur function of
`PF`, the plus reading at the windows `j p` and the turned reading at the windows `(M - j) p`.  These
are what the cases of the proof of `prop:ribbon-outer` (`prop:spanning`, `lem:unique-end` with
`lem:lower-entry`, `lem:tied`) must produce. -/
def RibbonSelIncl : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))

/-- **`AtMostTwoVaryRibbon` from the inclusions of the internal heads.**  The case `p = w + 1`
(empty private intervals) is handled by `card_varies_le_two` with no private window, the case
`w + 2 ≤ p` by `atMostTwoVary_of_incl` (ranks of the private windows by `chart_private_rank`).
`hrows`: the diagram `F` of a chart has a profile with at least two rows (the single-row case is not
treated). -/
theorem atMostTwoVaryRibbon_of_selIncl (hsel : RibbonSelIncl)
    (hrows : ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells) :
    AtMostTwoVaryRibbon := by
  classical
  intro F χ p hχ hF hD H hH hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  obtain ⟨r, PF, v, hFeq⟩ := hrows F χ p hχ hF
  by_cases hw2 : χ.ω.width + 2 ≤ p
  · obtain ⟨e, he⟩ := exists_sorted_pairing
      (padded_card_eq (Prof.isPaddedInverse_properPaddedInverse PF))
    have hweak := padded_col_le_row (Prof.isPaddedInverse_properPaddedInverse PF) e he
    exact atMostTwoVary_of_selIncl hχ hF hD PF v hFeq hH hS hw2
      (L := p - χ.ω.width - 2) (by omega) hM' e he hweak
      (fun PH v' _ hPS hw0 => hsel F χ p hχ hF hD PF v hFeq PH hPS hM' hw0)
  · obtain ⟨PH, v', hHeq, hPS⟩ := exists_mate_profile PF v hFeq hH hS
    have hspanPF : Prof.span PF = (M' + 1) * p + χ.ω.width := by
      have : Prof.span PF = span χ.D * p + χ.ω.width := by
        rw [← hspanF, hFeq, SkewGluing.span_translate]
        unfold Prof.span
        exact (Prof.span_cells (P := PF)).symm
      rw [this, hM']
    have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
      span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hPS)
    have hN : SkewGluing.span PH.cells = (M' + 1) * p + χ.ω.width := by
      rw [← hsp, Prof.span_cells]; exact hspanPF
    have hNP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
      rw [← hN]; exact (Prof.span_cells (P := PH)).symm
    have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
      have : 0 ≤ (M' + 1) * p := Nat.zero_le _
      omega
    obtain ⟨hA, hB⟩ := hsel F χ p hχ hF hD PF v hFeq PH hPS hM' hw0
    have hincl := headSupp_incl_of_sel PH (by omega) PH.isConnectedSkew_cells hNP hw0
      (fun j h1 h2 hws => hA j h1 h2 hws) (fun j h1 h2 hws => hB j h1 h2 hws)
    have hword : ∀ k, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
        (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k =>
      ⟨by rw [Prof.wordX_cells]; split_ifs <;> simp, by rw [Prof.wordY_cells]; split_ifs <;> simp⟩
    have hp1 : p = χ.ω.width + 1 := by omega
    rw [hHeq, diagramVariesSet_translate PH.isConnectedSkew_cells]
    refine card_varies_le_two (M := M' + 1) (by omega) (by omega) hN hword ?_ hincl
      (headSupp_pop hχ hF hD PF PH v hFeq hPS hM')
    intro ℓ r0 h1 h2
    omega

/-- **The inclusion of `lem:include` from the strict lower triangularity of `X`**
(`converse_include_sorted` for the head blocks of the mate).  If the principal block `B` of the
projection at the window `a` and the initial one `A` satisfy `B - A = e f + X` with `X i j = 0` for
`i ≤ j`, then the selection of the window `0` is included in that of the window `a`: the rows of the
initial head among those of the head, the columns of the head among those of the initial head with
`0`. -/
theorem incl_of_lower {m w a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a) (caw : IsCut L (a + (w + 1)))
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (blk (projOp m L jtSeries) a a (w + 1) 0) +
        (1 : LambdaField) • Y)
    (hY : ∀ x y : Fin (w + 1), x ≤ y → Y x y = 0) :
    Incl w a hw0 hws C I := by
  classical
  set H0 := HeadBoard.ofWindow he hweak hL hw0 c0 cH0 with hH0
  set H1 := HeadBoard.ofWindow he hweak hL hws ca caw with hH1
  have h0' : (0 : Fin (w + 1)) ∉ H0.C := by
    intro h
    have : winEmb 0 w hw0 0 ∈ C := by simpa [hH0, HeadBoard.ofWindow] using h
    exact h0 (by simpa [winEmb] using this)
  have hUc : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have cHw : IsCut L (w + 1) := by simpa using cH0
  have hagree := unitU_blk_agree (H := jtSeries) (w := w) L (by omega) cHw
  have hlocal : ∀ (b : ℕ) (hb : b + (w + 1) ≤ m + 1) (c1 : IsCut L b) (c2 : IsCut L (b + (w + 1))),
      blk (projOp m L jtSeries) b b (w + 1) =
        projOpOf (blk L b b (w + 1)) jtSeries (unitU w (blk L 0 0 (w + 1)) jtSeries) := by
    intro b hb c1 c2
    exact blk_projOpOf_local L jtSeries (unitU m L jtSeries) hb c1 c2 _ hagree hUc
  have hlow : ∀ x y : Fin (w + 1), x ≤ y →
      (projOpOf H1.L jtSeries (unitU w H0.L jtSeries) -
        projOpOf H0.L jtSeries (unitU w H0.L jtSeries) -
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (projOpOf H1.L jtSeries (unitU w H0.L jtSeries) 0)) x y = 0 := by
    intro x y hxy
    have e1 := hlocal a hws ca caw
    have e0 := hlocal 0 hw0 c0 cH0
    have hP : projOpOf H1.L jtSeries (unitU w H0.L jtSeries) =
        blk (projOp m L jtSeries) a a (w + 1) := e1.symm
    have hP0 : projOpOf H0.L jtSeries (unitU w H0.L jtSeries) =
        blk (projOp m L jtSeries) 0 0 (w + 1) := e0.symm
    rw [hP, hP0]
    have := congrFun (congrFun hp x) y
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, one_smul, hY x y hxy,
      add_zero] at this
    rw [Matrix.sub_apply, Matrix.sub_apply, this]
    ring
  exact converse_include_sorted H0.hL H1.hL h0' H0.e H0.he H0.hweak H1.e H1.he H1.hweak hlow

/-- **`prop:ribbon-outer` from the inclusions of the internal heads.** -/
theorem propRibbonOuter_of_selIncl (hsel : RibbonSelIncl)
    (hrows : ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      ∃ (r : ℕ) (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells) :
    PropRibbonOuter :=
  propRibbonOuter_of_atMostTwoVary (atMostTwoVaryRibbon_of_selIncl hsel hrows)

end SkewRestorationClock.Ribbon
