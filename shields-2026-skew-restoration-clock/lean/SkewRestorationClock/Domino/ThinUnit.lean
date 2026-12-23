/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.ThinEnter
import SkewRestorationClock.Operators.Tied2UnitEnd

/-!
# The window inclusions at the thin heads from the unit indicators

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:include`, `lem:unique-end`, `d = 0`).

* `UnitWindowData L C I s w`: the three inputs of `incl_of_unit_window` that are not cuts or source
  inclusions, for every sorted pairing of the board `(L, C, I)`: the first rows of the two head
  boards at the window `s` vanish off the corner, and the unit start indicators of the plus reading
  at the windows `0` and `s` agree at every local position \(x \ge 1\).
* `incl_both_of_unit`: the board-level analogue of `incl_both_of_enter_lower` with the deviation
  hypotheses replaced by `UnitWindowData` at the plus window `s` and at the turned window `s'`.
* `NonribbonThinUnit`: the statement that the mate boards of a nonribbon outer carry the unit data
  at every thin head, in both readings.
* `nonribbonThinIncl_of_unit`: `NonribbonThinIncl` from `NonribbonThinUnit`; the same assembly as
  `nonribbonThinIncl_of_lower`, with the unit data in place of `EnterDeviationLower`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- The first rows and the unit start indicators of a board at the window `s`: for every sorted
pairing of the board and every choice of the cuts, the first rows of the head boards of the plain
and the turned reading at the window `s` vanish off the corner, and the unit start indicators of the
plain reading at the windows `0` and `s` agree at every local position \(x \ge 1\). -/
def UnitWindowData {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (C I : Finset (Fin (m + 1))) (s w : ℕ) : Prop :=
  ∀ (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hws : s + (w + 1) ≤ m + 1)
    (cH1 : IsCut L s) (cH2 : IsCut L (s + (w + 1)))
    (cK1 : IsCut (antiT L) s) (cK2 : IsCut (antiT L) (s + (w + 1))),
    (∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hL hws cH1 cH2).L 0 y = 0) ∧
    (∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hL h0 hlast).1 hws cK1 cK2).L 0 y = 0) ∧
    (∀ x, 1 ≤ x → x ≤ w → (s + x ∈ startsColor e 1 ↔ 0 + x ∈ startsColor e 1))

/-- **The window inclusion at a head from the unit data of the board.** -/
theorem incl_of_unit_data {m w s : ℕ}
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
    (hs1 : 1 ≤ s) (hU : UnitWindowData LH CH IH s w) :
    Incl w s (by omega) hws CH IH := by
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hweak := padded_col_le_row hH e he
  obtain ⟨hrP, hrM, hunit⟩ := hU e he hweak hH h0H hlastH hws cH1 cH2 cK1 cK2
  exact (incl_of_unit_window he hweak hH h0H hlastH hF h0F hlastF hχ hws cF1 cF2 cF0 cG1 cG2 cG0
    cH1 cH2 cH0 cK1 cK2 cK0 hIp hCp hIm hCm hs1 (exists_variation m) hrP hrM hunit).1

/-- **The window inclusions at a head in both readings from the unit data at the windows `s` and
`s'`.**  The windows `s` and `s'` with `s + s' + (w + 1) = m + 1` are the reflections of one
another; the cuts and the source inclusions are those of `incl_both_of_enter_lower`. -/
theorem incl_both_of_unit {m w s s' : ℕ}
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
    (hU : UnitWindowData LH CH IH s w)
    (hU' : UnitWindowData (antiT LH) (IH.map Fin.revPerm.toEmbedding)
      (CH.map Fin.revPerm.toEmbedding) s' w) :
    Incl w s (by omega) (by omega) CH IH ∧
      Incl w s' (by omega) (by omega) (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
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
  obtain ⟨t1, t1'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a1 g1
  obtain ⟨t2, t2'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a2 g2
  obtain ⟨t3, t3'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a3 g3
  obtain ⟨t4, t4'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a4 g4
  obtain ⟨t0, t0'⟩ := isCut_transfer hF hH h0F h0H hlastF hlastH hχ a0 g0
  obtain ⟨i1, i2, i3, i4⟩ := hI
  obtain ⟨j1, j2, j3, j4⟩ := hI'
  refine ⟨incl_of_unit_data hF hH h0F h0H hlastF hlastH hχ (by omega) a1 a2 a0 g1 g2 g0 t1 t2 t0
    t1' t2' t0' i1 i2 i3 i4 hs1 hU, ?_⟩
  have hχ' : coeff m (valueV m (antiT LF) jtSeries) = coeff m (valueV m (antiT LH) jtSeries) := by
    rw [chi_antiT, chi_antiT]; exact hχ
  exact incl_of_unit_data hF' hH' h0F' h0H' hlF' hlH' hχ' (by omega) g3 g4 g0
    (by rw [antiT_antiT]; exact a3) (by rw [antiT_antiT]; exact a4) (by rw [antiT_antiT]; exact a0)
    t3' t4' t0' (by rw [antiT_antiT]; exact t3) (by rw [antiT_antiT]; exact t4)
    (by rw [antiT_antiT]; exact t0) j3 j4 (by rw [map_rev_rev]; exact j1)
    (by rw [map_rev_rev]; exact j2) hs1' hU'

/-- **The unit data at the thin heads**: the mate boards of a nonribbon outer carry the unit data of
`UnitWindowData` at every thin head, at the window `j p` of the board of `PH` and at the window
`(M' + 1 - j) p` of its turned board. -/
def NonribbonThinUnit : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
    ∀ {CH IH : Finset (Fin (Prof.span PH + 1))},
      IsPaddedInverse (mulMat (Prof.span PH) jtSeries) (Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (Prof.span PH + 1)) ∉ CH → Fin.last (Prof.span PH) ∉ IH →
      UnitWindowData (Prof.properPaddedInverse PH) CH IH (j * p) χ.ω.width ∧
        UnitWindowData (antiT (Prof.properPaddedInverse PH)) (IH.map Fin.revPerm.toEmbedding)
          (CH.map Fin.revPerm.toEmbedding) ((M' + 1 - j) * p) χ.ω.width

/-- **`NonribbonThinIncl` from the unit data at the thin heads.** -/
theorem nonribbonThinIncl_of_unit (h : NonribbonThinUnit) : NonribbonThinIncl := by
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
  have hsrc := chart_source_incl hχ hF PF u hFeq
  have hI : ∀ s, (∃ j', 1 ≤ j' ∧ j' < span χ.D ∧ s = j' * p) →
      ∀ hws : s + (χ.ω.width + 1) ≤ Prof.span PH + 1, InclAt CF IF s χ.ω.width hws := by
    intro s hs hws
    exact inclAt_transport hm (Prof.properPaddedInverse PF) s χ.ω.width (by omega) hws
      (fun C I hC => hsrc C I hC s hs (by omega)) CF IF hFpad
  have hss : j * p + (M' + 1 - j) * p + (χ.ω.width + 1) = Prof.span PH + 1 := by omega
  obtain ⟨hu1, hu2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' j hj1 hjM ⟨hth1, hth2, by rwa [hM'],
    by rwa [hM']⟩ hHpad h0H hlH
  have key := incl_both_of_unit (s := j * p) (s' := (M' + 1 - j) * p) hFpad hHpad h0F h0H
    hlF hlH hχ' hss hj1p hMjp a1 a2 a3 a4 a0 a5
    (hI _ ⟨j, hj1, by omega, rfl⟩ (by omega))
    (hI _ ⟨M' + 1 - j, hMj, by omega, rfl⟩ (by omega)) hu1 hu2
  obtain ⟨hCe, hIe⟩ := padded_sel_unique hHpad (Prof.isPaddedInverse_properPaddedInverse PH)
  rw [hCe, hIe] at key
  exact ⟨fun _ => key.1, fun _ => key.2⟩

end SkewRestorationClock.Ribbon
