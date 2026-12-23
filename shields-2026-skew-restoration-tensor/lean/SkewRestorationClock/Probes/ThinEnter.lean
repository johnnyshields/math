/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/ThinEnter.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Split
import SkewRestorationClock.Probes.EndCuts
import SkewRestorationClock.Operators.EnterObserved
import SkewRestorationClock.Operators.ChartFamilies
import SkewRestorationClock.Operators.ConjWindow
import SkewRestorationClock.Operators.UniqueEndMateAll
import SkewRestorationClock.Operators.SpanHeadAbs

/-!
# The window inclusion at a head from `lem:enter` and the lower triangularity of its deviation

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:enter`, `lem:lower-entry`).

`incl_of_enter_lower`: for boards of two Schur-equal profiles with the cuts and the source
inclusions that `lem:enter` needs at the window `s`, and the strict lower triangularity of the
deviation `Y` of `lem:enter`, the selection of the window `0` of the mate is included in that of the
window `s`.  The cuts are only those at `w + 1`, `s` and `s + w + 1` in both readings.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- The deviation of `lem:enter` is strictly lower triangular: the statement `hlow` of
`incl_of_enter_lower`. -/
def EnterDeviationLower {m w s : ℕ}
    (LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  ∀ Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField, (∀ j, Y 0 j = 0) →
    blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
            (blk (projOp m LH jtSeries) s s (w + 1) 0) + (1 : LambdaField) • Y →
    ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → Y i j = 0

/-- **The window inclusion at a head from `lem:enter` and the strict lower triangularity of its
deviation.** -/
theorem incl_of_enter_lower {m w s : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : s + (w + 1) ≤ m + 1)
    (cF1 : IsCut LF s) (cF2 : IsCut LF (s + (w + 1))) (cF0 : IsCut LF (w + 1))
    (cG1 : IsCut (antiT LF) s) (cG2 : IsCut (antiT LF) (s + (w + 1)))
    (cG0 : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH s) (cH2 : IsCut LH (s + (w + 1))) (cH0 : IsCut LH (w + 1))
    (cK1 : IsCut (antiT LH) s) (cK2 : IsCut (antiT LH) (s + (w + 1)))
    (cK0 : IsCut (antiT LH) (w + 1))
    (hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ IF)
    (hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding))
    (hs1 : 1 ≤ s)
    (hlow : EnterDeviationLower (m := m) (w := w) (s := s) LH) :
    Incl w s (by omega) hws CH IH := by
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hweak := padded_col_le_row hH e he
  obtain ⟨Y, hY0, hp, -, -, -⟩ := lem_enter_mate hF hH h0F h0H hlastF hlastH hχ hws cF1 cF2 cF0
    cG1 cG2 cG0 cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 (exists_variation m)
  exact incl_of_lower he hweak hH h0H (by omega) hws (fun k l hk => by omega)
    (by simpa using cH0) cH1 cH2 Y hp (hlow Y hY0 hp)

/-- **The window inclusions at a head in both readings from `lem:enter` and the lower
triangularity of its deviations.**  The windows `s` and `s'` with `s + s' + (w + 1) = m + 1` are the
reflections of one another; the source cuts at `w + 1`, `s`, `s + w + 1`, `s'`, `s' + w + 1`, `s + s'`
and the source inclusions at both windows give the cuts of the four boards and the hypotheses of
`lem:enter` for the plus application at `s` and the turned application at `s'`. -/
theorem incl_both_of_enter_lower {m w s s' : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hss : s + s' + (w + 1) = m + 1) (hs1 : 1 ≤ s) (hs1' : 1 ≤ s')
    (a1 : IsCut LF s) (a2 : IsCut LF (s + (w + 1))) (a3 : IsCut LF s')
    (a4 : IsCut LF (s' + (w + 1))) (a0 : IsCut LF (w + 1)) (a5 : IsCut LF (s + s'))
    (hI : InclAt CF IF s w (by omega)) (hI' : InclAt CF IF s' w (by omega))
    (hlow : EnterDeviationLower (m := m) (w := w) (s := s) LH)
    (hlow' : EnterDeviationLower (m := m) (w := w) (s := s') (antiT LH)) :
    Incl w s (by omega) (by omega) CH IH ∧
      Incl w s' (by omega) (by omega) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  -- the turned source cuts
  have g1 : IsCut (antiT LF) s := isCut_antiT_of LF (by omega) (by
    rw [show m + 1 - s = s' + (w + 1) by omega]; exact a4)
  have g2 : IsCut (antiT LF) (s + (w + 1)) := isCut_antiT_of LF (by omega) (by
    rw [show m + 1 - (s + (w + 1)) = s' by omega]; exact a3)
  have g3 : IsCut (antiT LF) s' := isCut_antiT_of LF (by omega) (by
    rw [show m + 1 - s' = s + (w + 1) by omega]; exact a2)
  have g4 : IsCut (antiT LF) (s' + (w + 1)) := isCut_antiT_of LF (by omega) (by
    rw [show m + 1 - (s' + (w + 1)) = s by omega]; exact a1)
  have g0 : IsCut (antiT LF) (w + 1) := isCut_antiT_of LF (by omega) (by
    rw [show m + 1 - (w + 1) = s + s' by omega]; exact a5)
  -- the mate cuts, in both readings
  obtain ⟨t1, t1'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a1 g1
  obtain ⟨t2, t2'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a2 g2
  obtain ⟨t3, t3'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a3 g3
  obtain ⟨t4, t4'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a4 g4
  obtain ⟨t0, t0'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a0 g0
  obtain ⟨i1, i2, i3, i4⟩ := hI
  obtain ⟨j1, j2, j3, j4⟩ := hI'
  refine ⟨incl_of_enter_lower hF hH h0F h0H hlastF hlastH hχ (by omega) a1 a2 a0 g1 g2 g0 t1 t2 t0
    t1' t2' t0' i1 i2 i3 i4 hs1 hlow, ?_⟩
  have hχ' : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  refine incl_of_enter_lower hF' hH' h0F' h0H' hlF' hlH' hχ' (by omega) g3 g4 g0
    (by rw [antiT_antiT]; exact a3) (by rw [antiT_antiT]; exact a4) (by rw [antiT_antiT]; exact a0)
    t3' t4' t0' (by rw [antiT_antiT]; exact t3) (by rw [antiT_antiT]; exact t4)
    (by rw [antiT_antiT]; exact t0) j3 j4 (by rw [map_rev_rev]; exact j1)
    (by rw [map_rev_rev]; exact j2) hs1' hlow'

/-- **The deviation of `lem:enter` is strictly lower at the thin heads** (both readings): the
statement that `lem:lower-entry` provides for the mate of a nonribbon outer, with the case inputs of
`lem:unique-end`, `prop:spanning`, `lem:tied` and the first-head case of `prop:admission`
(`Cell.first_head_lower`) at a thin head. -/
def NonribbonThinLower : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := j * p)
          (Prof.properPaddedInverse PH) ∧
        EnterDeviationLower (m := Prof.span PH) (w := χ.ω.width) (s := (M' + 1 - j) * p)
          (antiT (Prof.properPaddedInverse PH))

/-- Source inclusions of a padded inverse transported along an equality of spans. -/
theorem inclAt_transport {n n' : ℕ} (h : n = n')
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField) (s w : ℕ) (hws : s + (w + 1) ≤ n + 1)
    (hws' : s + (w + 1) ≤ n' + 1)
    (hL : ∀ C I : Finset (Fin (n + 1)), IsPaddedInverse (mulMat n jtSeries) L C I →
      InclAt C I s w hws) :
    ∀ C I : Finset (Fin (n' + 1)), IsPaddedInverse (mulMat n' jtSeries) (h ▸ L) C I →
      InclAt C I s w hws' := by
  subst h; exact hL

/-- **`NonribbonThinIncl` from the lower triangularity of the deviation at the thin heads.** -/
theorem nonribbonThinIncl_of_lower (h : NonribbonThinLower) : NonribbonThinIncl := by
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM' hw0 j hj1 hjM hth
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hspanP : Prof.span PF = (M' + 1) * p + χ.ω.width := by
    rw [← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
  have hm : Prof.span PF = Prof.span PH := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  -- heights of the source word
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells u (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hD1 : IsConnectedSkew χ.D := hχ.1.1
  have hDfirst : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have hDlast : heightB χ.D M' = 1 := by
    have := heightB_pred hD1
    rwa [hM', Nat.add_sub_cancel] at this
  have hw1 : ∀ k, k < M' + 1 → heightB F (k * p + χ.ω.width) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).1).symm
  have hw2 : ∀ k, k < M' + 1 → heightB F ((k + 1) * p - 1) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).2.1.symm.trans ((hfacts k (by omega)).1.symm))
  obtain ⟨hth1, hth2, hth3, hth4⟩ := hth
  rw [hM'] at hth3 hth4
  have hMj : 1 ≤ M' + 1 - j := by omega
  -- the board data
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFpad, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PH) hm
  obtain ⟨CH, IH, hHpad, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PH) rfl
  have hχ' : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
        jtSeries) := by
    rw [hχF, hχH, hSch]
  -- cuts of the transported source board
  have hcut : ∀ d, 1 ≤ d → d ≤ Prof.span PF → heightB F (d - 1) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PF) d := fun d hd1 hd2 hh =>
    (isCut_cast hm _).mpr (isCut_properPadded PF hd1 hd2 (by rw [hhF _ (by omega)]; exact hh))
  have hjp : j * p + (M' + 1 - j) * p = (M' + 1) * p := by rw [← Nat.add_mul]; congr 1; omega
  have hj1p : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hMjp : 1 ≤ (M' + 1 - j) * p := Nat.mul_pos hMj (by omega)
  have a1 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p) := by
    refine hcut _ hj1p (by omega) ?_
    have := hw2 (j - 1) (by omega)
    rw [Nat.sub_add_cancel hj1] at this
    rw [this]; exact hth1
  have a2 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by have := Nat.mul_le_mul_right p hjM.le; nlinarith) ?_
    rw [show j * p + (χ.ω.width + 1) - 1 = j * p + χ.ω.width by omega, hw1 j hjM]; exact hth2
  have a3 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p) := by
    refine hcut _ hMjp (by omega) ?_
    have := hw2 (M' + 1 - j - 1) (by omega)
    rw [Nat.sub_add_cancel hMj] at this
    rw [this]; exact hth4
  have a4 : IsCut (hm ▸ Prof.properPaddedInverse PF) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show (M' + 1 - j) * p + (χ.ω.width + 1) - 1 = (M' + 1 - j) * p + χ.ω.width by omega,
      hw1 _ (by omega)]; exact hth3
  have a0 : IsCut (hm ▸ Prof.properPaddedInverse PF) (χ.ω.width + 1) := by
    refine hcut _ (by omega) (by omega) ?_
    rw [show χ.ω.width + 1 - 1 = 0 * p + χ.ω.width by omega, hw1 0 (by omega)]; exact hDfirst
  have a5 : IsCut (hm ▸ Prof.properPaddedInverse PF) (j * p + (M' + 1 - j) * p) := by
    rw [hjp]
    refine hcut _ (by nlinarith) (by omega) ?_
    have := hw2 M' (by omega)
    rw [this]; exact hDlast
  -- the source inclusions
  have hsrc := chart_source_incl hχ hF PF u hFeq
  have hI : ∀ s, (∃ j', 1 ≤ j' ∧ j' < span χ.D ∧ s = j' * p) →
      ∀ hws : s + (χ.ω.width + 1) ≤ Prof.span PH + 1, InclAt CF IF s χ.ω.width hws := by
    intro s hs hws
    exact inclAt_transport hm (Prof.properPaddedInverse PF) s χ.ω.width (by omega) hws
      (fun C I hC => hsrc C I hC s hs (by omega)) CF IF hFpad
  have hss : j * p + (M' + 1 - j) * p + (χ.ω.width + 1) = Prof.span PH + 1 := by omega
  obtain ⟨hl1, hl2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM ⟨hth1, hth2, by rwa [hM'],
    by rwa [hM']⟩
  have key := incl_both_of_enter_lower (s := j * p) (s' := (M' + 1 - j) * p) hFpad hHpad h0F h0H
    hlF hlH hχ' hss hj1p hMjp a1 a2 a3 a4 a0 a5
    (hI _ ⟨j, hj1, by omega, rfl⟩ (by omega))
    (hI _ ⟨M' + 1 - j, hMj, by omega, rfl⟩ (by omega)) hl1 hl2
  obtain ⟨hCe, hIe⟩ := padded_sel_unique hHpad (Prof.isPaddedInverse_properPaddedInverse PH)
  rw [hCe, hIe] at key
  exact ⟨fun _ => key.1, fun _ => key.2⟩

/-- **`thm:pitch` from the ribbon head inclusions, the layout inputs, the lower triangularity of the
deviation at the thin heads and the covered heads of the nonribbon case.** -/
theorem thmPitch_of_layout_thin (hsel : RibbonSelIncl) (hL : NonribbonLayout)
    (hlow : NonribbonThinLower) (hC : NonribbonCoveredHeads) : ThmPitch :=
  thmPitch_of_layout_split hsel hL (nonribbonThinIncl_of_lower hlow) hC

end SkewRestorationClock.Ribbon
