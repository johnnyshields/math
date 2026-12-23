/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunClosed
import SkewRestorationBash.Exit.CellsEnteringReads
import SkewRestorationBash.Exit.CellsBoundingMirror
import SkewRestorationBash.Exit.CellsTerminalNodes
import SkewRestorationBash.Exit.CellsNoBadOne
import SkewRestorationBash.Exit.CellsEnterTwo
import SkewRestorationBash.Exit.CellsGaugeRegular
import SkewRestorationBash.Exit.OneTailPlacedRotate
import SkewRestorationBash.Exit.CellsBitOneFlags
import SkewRestorationBash.Exit.CellsWitness


/-!
# The entering and exit equations of a zero-bad run with a bounding grid

`noBadZeroGrids_of_frame_runs` is `noBadZeroGrids_of_frame_first` with the entering equation of
  every
run with `1 ≤ b` and the exit equation of every run with `e + 1 = M` derived from the frame.

* **Entering equation, `b = 1`** (`entering_one_of_free`).  The four reads are free at the grids `1`
  and `2`, so each has the strict cuts at `p` and `2 p + w + 1`; the predecessor statements on the
  tangents are the first-grid defect of the mate and of its half-turn
  (`first_defect_of_tangent`, `first_defect_rotate`), a rank-one matrix with defect row `ρ`.
* **Entering equation, `b ≥ 2`** (`entering_far_of_facts`).  The first node `1 + b` is free in the
  four reads, so no child starts at the bounding grid `b p`: each read is free there or holds the
    end
  of the child that started at `(b - 1) p`, and has the cut with exceptional row and the window row
  proportional to the gap row (`readExc_at_bounding`).  The tangent identities of the two source
  reads are `bounding_tangent_sources_data`, and those of the mate and of its half-turn are
  `bounding_tangents_mate`: the mate's flags at the bounding grid are native by the window equality
  of a grid that is not zero-bad (both source bits zero) or by `NoBadOneAt'` (a source bit one), and
  the half-turned mate is the same statement for the mirror frame carried by
  `tangent_rotate_transport`.
* **Exit equation, `e + 1 = M`** (`exit_one_of_facts`).  The half-turned reads are entered at their
  first grid.  Their window at the grid `2` is the frame turn of the node `r = M - 2`
  (`head_window_turn`), the cuts at the grid `2` are the mirrored cuts of the node
  (`cut_rotate_mirror`), and the entries of the turned node stay in the subfield of low raws
  (`frameTurn_mem`).
* **The last-column input.**  `K_d e_w` vanishes for `d ≥ L` (`Kd_last_col_zero_at`), so the
  equations at those shifts need no terminal kill.  The equations at the shifts `d < L` take
  `TerminalKill L` of the first node, which is derived by `terminal_kill_of_run_equations` from the
  equations at `d ≥ L` and the board facts `ZeroRunBoardFacts` (the terminal data of the native zero
  boards), and `TerminalKill L` of the first node of the half-turned run (`hkillM`).

What remains as binders of the theorem: `ZeroRunBoardFacts`, the terminal kill of the half-turned
first node, and the exit equation of a run with `e + 2 ≤ M` (`hexit`), which needs the mirrored
free-grid statements at the grid `M - e`.  `cells_setting_zero_run_facts` supplies the setting-level
inputs, `cells_frame_data_mirror` produces the mirror frame from the inputs of the frame, and
`zeroRunBoardFacts_wide_nonvacuous` instantiates the terminal data on a concrete board.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- A rank-one matrix with defect row `ρ`, `ρ_w = 1`, kills every tangent. -/
theorem vecMulVec_mulVec_td {w : ℕ} (u ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (d : ℕ) (hd : d < w + 1) : Matrix.vecMulVec u ρ *ᵥ tdVec w d hd ρ = 0 := by
  rw [Matrix.vecMulVec_mulVec]
  have h := row_sum_td_zero ρ hρw ρ 1 (fun l => by ring) d hd
  have h' : ρ ⬝ᵥ tdVec w d hd ρ = 0 := by
    simpa [dotProduct] using h
  rw [h']
  simp

/-- The exact tangent identity of the source read at the first grid. -/
theorem source_tangent_first {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfF : FreeAt (η.compose C) η.period.toNat η.width 1) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hk := grid_fit hη.1 hC hFT 1 h1C
  have hT1 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  exact tangent_free_read (by have := hη.1.period_pos; omega) hF hFT le_rfl hk D.N _ hT1 D.cN
    D.laws.left_gap (D.readF.gauge hFT).1 hfF
    (source_free_flags_at hη hph hq hC rfl hF le_rfl h1C hfF rfl D.N D.tableZ D.tableO)

/-- The exact tangent identity of the half-turned source read at the first grid. -/
theorem source_tangent_first_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfFr : FreeAt (rotate (η.compose C)) η.period.toNat η.width 1) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hk := grid_fit hη.1 hC hFT 1 h1C
  have hT1 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  exact tangent_free_read (by have := hη.1.period_pos; omega) hFr hFrT le_rfl hk D.O _ hT1 D.cO
    D.laws.right_gap (D.readFr.gauge hFrT).1 hfFr
    (source_free_flags_at_rotate hη hph hq hC hC.2.1 rfl hFr le_rfl h1C hfFr D.O D.tableZR
      D.tableOR)


/-- The strict cuts of a read free at the grids `1` and `2`. -/
theorem cutLower_of_free_one {D : Diagram} {n p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1 : FreeAt D p w 1)
    (h2 : FreeAt D p w 2) :
    CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized := by
  refine whole_cap_cutLower hT (fun c hc => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact (freeAt_cuts le_rfl h1).1
  · exact (freeAt_cuts (by norm_num) h2).2

/-- **The entering matrix equation of a run at the second grid, from freeness and the first-grid
defect.** -/
theorem entering_one_of_free {F H : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + 1) * p + 0 + (w + 1) ≤ n + 1)
    (f1 : FourFreeAt F H p w 1) (f2 : FourFreeAt F H p w 2)
    (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (hdef : ∃ u, headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T))
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT p w 1 *ᵥ tdVec w d' hd' (gapRow w T) = N.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT p w 1 *ᵥ tdVec w d' hd' (gapRow w T) = O.zeroModel *ᵥ tdVec w d' hd' (gapRow w
        T))
    (hFm : headWin hFT p w (1 + 1) = N.zeroModel) (hFrm : headWin hFrT p w (1 + 1) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1)
    (hlast : (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - gapRow w T ⟨d, hd⟩ •
            ordinaryStrideShift CohField (w + 1) w) * (N.zeroModel - O.zeroModel) +
          connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0) :
    (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) *
      ((ordinaryStrideShift CohField (w + 1) d - gapRow w T ⟨d, hd⟩ •
          ordinaryStrideShift CohField (w + 1) w) * (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
  have hρw := gapRow_last (w := w) T hT0
  obtain ⟨hfH, hfHr, hfF, hfFr⟩ := f1
  obtain ⟨gH, gHr, gF, gFr⟩ := f2
  obtain ⟨u, hu⟩ := hdef
  obtain ⟨u', hu'⟩ := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT hs T ⟨u, hu⟩
  refine cells_entering_matrix_one hF hH hwhole hFT hFrT hHT hHrT hp hs hm
    (cutLower_of_free_one hHT hfH gH) (cutLower_of_free_one hHrT hfHr gHr)
    (cutLower_of_free_one hFT hfF gF) (cutLower_of_free_one hFrT hfFr gFr)
    (gapRow w T) hρw ?_ ?_ d hd S N O hρK hXK hD0K hFt hFrt hFm hFrm hcal hΔ hlast
  · intro d' hd' _
    have := congrArg (fun M => M *ᵥ tdVec w d' hd' (gapRow w T)) hu
    simp only [Matrix.sub_mulVec, vecMulVec_mulVec_td u _ hρw] at this
    exact sub_eq_zero.mp this
  · intro d' hd' _
    have := congrArg (fun M => M *ᵥ tdVec w d' hd' (gapRow w T)) hu'
    simp only [Matrix.sub_mulVec, vecMulVec_mulVec_td u' _ hρw] at this
    exact sub_eq_zero.mp this


set_option maxHeartbeats 3200000 in
-- The proof dispatches the two source reads of a bounding grid through the free-or-ending dichotomy.
/-- **The tangent-native identities of the two source reads at a bounding grid, from a frame.**
`bounding_tangent_sources` for the frame data `CellsFrameData`. -/
theorem bounding_tangent_sources_data {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H)
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) {n t' : ℕ} (ht1 : 1 ≤ t')
    (htC : t' < span C) (hk : t' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnF : ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hnFr : ¬ PlacedPositiveComponent (chartBeta (rotate (η.compose C))) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width))) :
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) ∧
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨?_, ?_⟩
  · refine tangent_native_read D.readF D.laws.left_gap hT0 hη.1 hF hFT ht1 hk ?_
    rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC (Or.inl rfl) hF rfl hFT hnF
      with hf | ⟨hw, AE, -⟩
    · exact Or.inl ⟨hf, source_free_flags_at hη hph hq hC rfl hF ht1 htC hf rfl D.N D.tableZ
      D.tableO⟩
    · exact Or.inr ⟨hw, AE, trivial⟩
  · refine tangent_native_read D.readFr D.laws.right_gap hT0 hη.1 hFr hFrT ht1 hk ?_
    rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC (Or.inr (Or.inl rfl)) hFr
      (cellSchur_rotate _) hFrT hnFr with hf | ⟨hw, AE, -⟩
    · exact Or.inl ⟨hf, source_free_flags_at_rotate hη hph hq hC hCne rfl hFr ht1 htC hf D.O
        D.tableZR D.tableOR⟩
    · exact Or.inr ⟨hw, AE, trivial⟩

set_option maxHeartbeats 3200000 in
-- Free, ending and singly free cases of the mate read, each with its flags.
/-- **The tangent-native identity of the mate read `H` at a bounding grid, with both source bits.**
`bounding_tangent_H` with the two flag premises split by both source bits: at a four-free grid whose
source bits are both zero the mate's window is the source's; when one of the two bits is one the
mate's flags are native. -/
theorem bounding_tangent_H_bits {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H)
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) {n t' : ℕ} (ht1 : 1 ≤ t')
    (htC : t' < span C) (hk : t' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnH : ¬ PlacedPositiveComponent (chartBeta H) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hZeroL : FreeAt (η.compose C) η.period.toNat η.width t' →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width t' →
      FreeAt H η.period.toNat η.width t' → FreeAt (rotate H) η.period.toNat η.width t' →
      Xw C (t' : ℤ) = 0 → Xw (rotate C) (t' : ℤ) = 0 →
      headWin hHT η.period.toNat η.width t' = headWin hFT η.period.toNat η.width t')
    (hOneL : FreeAt (η.compose C) η.period.toNat η.width t' →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width t' →
      FreeAt H η.period.toNat η.width t' → FreeAt (rotate H) η.period.toNat η.width t' →
      (Xw C (t' : ℤ) = 1 ∨ Xw (rotate C) (t' : ℤ) = 1) →
      (∀ i : Fin (η.width + 1),
        (nativeGridRowWord η s t i.val 0 0 = 1 ↔
          Xw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord η s t i.val 0 0 = 1 ↔
          Yw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
      (∀ i : Fin (η.width + 1),
        (nativeGridRowWord η s t i.val 1 1 = 1 ↔
          Xw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (nativeGridColWord η s t i.val 1 1 = 1 ↔
          Yw H ((t' * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1))) :
    ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  refine tangent_native_read D.readH D.laws.left_gap hT0 hη.1 hH hHT ht1 hk ?_
  rcases read_free_or_ending hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC
    (Or.inr (Or.inr (Or.inl rfl))) hH hwhole.symm hHT hnH with hf | ⟨hw, AE, -⟩
  swap
  · exact Or.inr ⟨hw, AE, trivial⟩
  refine Or.inl ⟨hf, ?_⟩
  have e := pred_mul_add_self (p := η.period.toNat) ht1
  have h1 : ¬ PlacedPositiveComponent (chartBeta H) ((t' - 1) * η.period.toNat)
      ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := hf.1.1
  have h2 : ¬ PlacedPositiveComponent (chartBeta H) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)) := by
    have h := hf.1.2
    rw [e] at h
    exact h
  by_cases hfr : FreeAt (rotate H) η.period.toNat η.width t'
  · have h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((t' - 1) * η.period.toNat)
        ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := hfr.1.1
    have h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
        (t' * η.period.toNat + (η.period.toNat + η.width)) := by
      have h := hfr.1.2
      rw [e] at h
      exact h
    obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC h1 h2
      h3 h4
    have hXb := Xw_bit hC (k := (t' : ℤ)) (by omega) (by
      have : t' < span C := htC
      exact_mod_cast this.le)
    have hXrb := Xw_bit (isConnectedSkew_rotate hC) (k := (t' : ℤ)) (by omega) (by
      have : t' < span C := htC
      rw [span_rotate]
      exact_mod_cast this.le)
    by_cases hz : Xw C (t' : ℤ) = 0 ∧ Xw (rotate C) (t' : ℤ) = 0
    · exact double_free_flags_of_window hη hph hq hC hC₂ hdis hne hH hwhole D.N D.tableZ D.tableO
        (g := t') ht1 htC hFT hHT (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 hk
        (hZeroL hfF hfFr hf hfr hz.1 hz.2) h1 h2 h3 h4
    · have hone : Xw C (t' : ℤ) = 1 ∨ Xw (rotate C) (t' : ℤ) = 1 := by
        rcases hXb with h0 | h1'
        · rcases hXrb with h0' | h1''
          · exact absurd ⟨h0, h0'⟩ hz
          · exact Or.inr h1''
        · exact Or.inl h1'
      exact (hOneL hfF hfFr hf hfr hone).imp
        (fun h i => ⟨((D.tableZ i).1).trans (h i).1, ((D.tableZ i).2).trans (h i).2⟩)
        (fun h i => ⟨((D.tableO i).1).trans (h i).1, ((D.tableO i).2).trans (h i).2⟩)
  · have hopp : PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
          (t' * η.period.toNat + (η.period.toNat + η.width)) ∨
        PlacedPositiveComponent (chartBeta (rotate H)) ((t' - 1) * η.period.toNat)
          ((t' - 1) * η.period.toNat + (η.period.toNat + η.width)) := by
      by_contra hno
      push Not at hno
      exact hfr (freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole ht1 htC
        (Or.inr (Or.inr (Or.inr rfl))) hno.2 hno.1)
    exact (singly_free_core_flags hη hph hq hC hC₂ hdis hne hH hwhole D.toCore (g := t') ht1 htC
      hFT hFrT hHT hHrT hk h1 h2 hopp).2


/-- **The cut and the window row of a read at a bounding grid.**  A read with no child starting at
`t p` has the cut with exceptional row and the window row proportional to the gap row, whether it is
free at `t` or holds the end of the child that started at `(t - 1) p`; the cuts at the first grid
and at `(1 + t) p + w + 1` are the two given. -/
theorem readExc_at_bounding {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C Hm X : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hHm : IsConnectedSkew Hm)
    (hwhole : cellSchur (η.compose C) = cellSchur Hm) {t : ℕ} (ht1 : 1 ≤ t) (htC : t < span C)
    (hXcase : X = η.compose C ∨ X = rotate (η.compose C) ∨ X = Hm ∨ X = rotate Hm)
    (hX : IsConnectedSkew X) (hXw : cellSchur X = cellSchur (η.compose C)) {n : ℕ}
    (hT : (cellProfile X).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnt : ¬ PlacedPositiveComponent (chartBeta X) (t * η.period.toNat)
      (t * η.period.toNat + (η.period.toNat + η.width)))
    (htw : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1) (hqt : (t - 1) * η.period.toNat < n + 1)
    (c1 : HasPhysicalSquareCutBefore X (1 * η.period.toNat))
    (c3 : HasPhysicalSquareCutBefore X ((1 + t) * η.period.toNat + η.width + 1)) :
    ReadExc (centralNativeCellProduct η) hT η.period.toNat η.width t htw hqt := by
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  rcases read_free_or_ending hη hq hC hC₂ hdis hne hHm hwhole ht1 htC hXcase hX hXw hT hnt
    with hf | ⟨hw, AE, -⟩
  · refine free_read_readExc _ hT ht1 hp htw hqt (fun c hc => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1
    · exact (freeAt_cuts ht1 hf).1
    · exact c3
  · refine ending_read_readExc hη hT ht1 AE htw hqt (fun c hc => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact c1
    · exact c3


/-- The window of a read depends on the diagram only through its equality. -/
theorem headWin_congr {D D' : Diagram} (e : D = D') {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hT' : (cellProfile D').2.xi 0 = ((n + 1 :
      ℕ) : ℤ))
    (p w g : ℕ) : headWin hT p w g = headWin hT' p w g := by
  subst e; rfl

/-- The half-turned mark composes with the half-turned outer into the half-turned source. -/
theorem rotate_compose_eq {η : MarkedInner} {C : Diagram} (hC : IsConnectedSkew C) :
    η.rotate.compose (rotate C) = rotate (η.compose C) :=
  MarkedInner.rotate_compose hC.2.1 η

set_option maxHeartbeats 6400000 in
-- The mate and its half-turn each run the bounding-grid statement against their own frame.
/-- **The tangent-native identities of the mate's two reads at a bounding grid of a zero-bad run.**
The grid `t'` is not zero-bad (`hbz`), and no child of `H` or of its half-turn starts at `t' p`.
`H` is read by `bounding_tangent_H_bits` from the frame, with the window equality of a grid
whose source bits both vanish and `NoBadOneAt'` (`noBadOne_supply`) at a grid where one of them is
  one;
`rotate H` is the same statement for the mirror frame `Dm`, carried to the frame by
`tangent_rotate_transport`. -/
theorem bounding_tangents_mate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hC₂' : 2 ≤ (rotate C).card) (hdis' : HasDiscreteInterior (rotate C))
    (hne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (D : CellsFrameData η s t C H)
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1) {n t' : ℕ} (ht1 : 1 ≤ t')
    (htC : t' < span C) (hk : t' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hnH : ¬ PlacedPositiveComponent (chartBeta H) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hnHr : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (t' * η.period.toNat)
      (t' * η.period.toNat + (η.period.toNat + η.width)))
    (hbz : IsBadGrid hFT hHT η.period.toNat η.width t' → Xw C (t' : ℤ) = 0 →
      Xw (rotate C) (t' : ℤ) = 0 → False) :
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) ∧
    (∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrT η.period.toNat η.width t' *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η))) := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hCr : IsConnectedSkew (rotate C) := isConnectedSkew_rotate hC
  have hω' := hη.rotate
  have hphm := hη.isPhases_rotate hph
  have hqm : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have e1 : η.rotate.compose (rotate C) = rotate (η.compose C) := rotate_compose_eq hC
  have hT0m : PowerSeries.coeff 0 (centralNativeCellProduct η.rotate) = 1 := by
    rw [centralNativeCellProduct_rotate]; exact hT0
  have hspan : span (rotate C) = span C := span_rotate
  have hkm : t' * η.rotate.period.toNat + 0 + (η.rotate.width + 1) ≤ n + 1 := by
    rw [MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hk
  have hFTm : (cellProfile (η.rotate.compose (rotate C))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [e1]; exact hFrT
  have hFrTm : (cellProfile (rotate (η.rotate.compose (rotate C)))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [e1, SkewGluing.rotate_rotate]; exact hFT
  have hHrTm : (cellProfile (rotate (rotate H))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [SkewGluing.rotate_rotate]; exact hHT
  -- the pair sum gives the window equality of the half-turned reads from that of the reads
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hk
  have hwinR : headWin hHT η.period.toNat η.width t' = headWin hFT η.period.toNat η.width t' →
      headWin hHrT η.period.toNat η.width t' = headWin hFrT η.period.toNat η.width t' := by
    intro h
    rw [h] at hsum
    exact add_left_cancel hsum
  -- the facts at the grid in the original frame
  have hZeroL : FreeAt (η.compose C) η.period.toNat η.width t' →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width t' →
      FreeAt H η.period.toNat η.width t' → FreeAt (rotate H) η.period.toNat η.width t' →
      Xw C (t' : ℤ) = 0 → Xw (rotate C) (t' : ℤ) = 0 →
      headWin hHT η.period.toNat η.width t' = headWin hFT η.period.toNat η.width t' := by
    intro hfF hfFr hfH hfHr hx hxr
    by_contra hne'
    exact hbz ⟨hfH, hfHr, hfF, hfFr, hne'⟩ hx hxr
  refine ⟨?_, ?_⟩
  · refine bounding_tangent_H_bits hη hph hq hC hC₂ hdis hne hH hwhole D hT0 ht1 htC hk hFT hFrT hHT
      hHrT hnH hZeroL ?_
    intro hfF hfFr hfH hfHr hone
    exact hOne hFT hHT ht1 htC hfF hfFr hfH hfHr hone
  · have hZeroLm : FreeAt (η.rotate.compose (rotate C)) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate (η.rotate.compose (rotate C))) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate H) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate (rotate H)) η.rotate.period.toNat η.rotate.width t' →
        Xw (rotate C) (t' : ℤ) = 0 → Xw (rotate (rotate C)) (t' : ℤ) = 0 →
        headWin hHrT η.rotate.period.toNat η.rotate.width t' =
          headWin hFTm η.rotate.period.toNat η.rotate.width t' := by
      intro h1 h2 h3 h4 hx hxr
      rw [MarkedInner.width_rotate] at h1 h2 h3 h4 ⊢
      rw [e1] at h1 h2
      rw [SkewGluing.rotate_rotate] at h2 h4 hxr
      rw [headWin_congr e1 hFTm hFrT]
      exact hwinR (hZeroL h2 h1 h4 h3 hxr hx)
    have hOneLm : FreeAt (η.rotate.compose (rotate C)) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate (η.rotate.compose (rotate C))) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate H) η.rotate.period.toNat η.rotate.width t' →
        FreeAt (rotate (rotate H)) η.rotate.period.toNat η.rotate.width t' →
        (Xw (rotate C) (t' : ℤ) = 1 ∨ Xw (rotate (rotate C)) (t' : ℤ) = 1) →
        (∀ i : Fin (η.rotate.width + 1),
          (nativeGridRowWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 0 0 = 1 ↔
            Xw (rotate H) ((t' * η.rotate.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
          (nativeGridColWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 0 0 = 1 ↔
            Yw (rotate H) ((t' * η.rotate.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) ∨
        (∀ i : Fin (η.rotate.width + 1),
          (nativeGridRowWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 1 1 = 1 ↔
            Xw (rotate H) ((t' * η.rotate.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
          (nativeGridColWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 1 1 = 1 ↔
            Yw (rotate H) ((t' * η.rotate.period.toNat + 0 + i.val : ℕ) : ℤ) = 1)) :=
      fun h1 h2 h3 h4 hone => hOneM hFTm hHrT ht1 (by rw [hspan]; exact htC) h1 h2 h3 h4 hone
    have hmirror := bounding_tangent_H_bits hω' hphm hqm hCr hC₂' hdis' hne' hHr hwhole' Dm hT0m ht1
      (by rw [hspan]; exact htC) hkm hFTm hFrTm hHrT hHrTm
      (by simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using hnHr)
      hZeroLm hOneLm
    exact tangent_rotate_transport D Dm hHrT hmirror


/-- No child starts at `t p` in a read free at the grid `1 + t`. -/
theorem noStart_of_freeAt_succ {D : Diagram} {p w t : ℕ} (h : FreeAt D p w (1 + t)) :
    ¬ PlacedPositiveComponent (chartBeta D) (t * p) (t * p + (p + w)) := by
  have h1 := h.1.1
  rwa [Nat.add_sub_cancel_left] at h1

/-- `cells_entering_matrix_of_reads` with the last-column input given directly. -/
theorem cells_entering_matrix_of_reads_last {F H : Diagram} {n p w t : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (ht : 2 ≤ t) (hs : 1 * p + 0 + (w + 1) ≤ n + 1)
    (htw : t * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (hq : (t - 1) * p < n + 1) (T : PowerSeries CohField) (hT0 : PowerSeries.coeff 0 T = 1)
    (eH : ReadExc T hHT p w t htw hq) (eHr : ReadExc T hHrT p w t htw hq)
    (eF : ReadExc T hFT p w t htw hq) (eFr : ReadExc T hFrT p w t htw hq)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFT p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        headWin hFrT p w t *ᵥ tdVec w d' hd' (gapRow w T))
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        N.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT p w t *ᵥ tdVec w d' hd' (gapRow w T) =
        O.zeroModel *ᵥ tdVec w d' hd' (gapRow w T))
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd (gapRow w T)) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1)
    (hlast : (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - gapRow w T ⟨d, hd⟩ •
            ordinaryStrideShift CohField (w + 1) w) * (N.zeroModel - O.zeroModel) +
          connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0) :
    (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *
      ((ordinaryStrideShift CohField (w + 1) d -
          gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
  obtain ⟨cH, κH, rH⟩ := eH
  obtain ⟨cHr, κHr, rHr⟩ := eHr
  obtain ⟨cF, κF, rF⟩ := eF
  obtain ⟨cFr, κFr, rFr⟩ := eFr
  refine cells_entering_matrix hF hH hwhole hFT hFrT hHT hHrT hp ht
    (pred_mul_lt (by omega) hp) hs htw hm cH cHr cF cFr (gapRow w T) (gapRow_last T hT0)
    κH κHr κF κFr rH rHr rF rFr hpredN hpredO d hd S N O hρK hXK hD0K hFt hFrt hFm hFrm hcal hΔ ?_
  exact hlast


set_option maxHeartbeats 6400000 in
-- The four reads assemble their cuts, window rows and tangent identities at the bounding grid.
/-- **The entering matrix equation of a run whose first node is at the grid `1 + b`, `2 ≤ b`.**  The
four reads are free at the grid `1` and at the node, so no child starts at the bounding grid `b p`;
each read has the cut and the window row there (`readExc_at_bounding`), the tangent identities of
  the
sources are `bounding_tangent_sources_data` and those of the mate and its half-turn are
`bounding_tangents_mate`, and the terminal kill of the node (width `L` of the support of the last
column of `D_0`) completes the last-column input. -/
theorem entering_far_of_facts {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hC₂' : 2 ≤ (rotate C).card) (hdis' : HasDiscreteInterior (rotate C))
    (hne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (D : CellsFrameData η s t C H)
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    {n b : ℕ} (hb2 : 2 ≤ b) (hbC : b + 1 < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (f1 : FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (fn : FourFreeAt (η.compose C) H η.period.toNat η.width (1 + b))
    (hbz : IsBadGrid hFT hHT η.period.toNat η.width b → Xw C (b : ℤ) = 0 →
      Xw (rotate C) (b : ℤ) = 0 → False)
    (hFm : headWin hFT η.period.toNat η.width (1 + b) = D.N.zeroModel)
    (hFrm : headWin hFrT η.period.toNat η.width (1 + b) = D.O.zeroModel)
    (d : ℕ) (hd : d < η.width + 1)
    (hXK : ∀ i j, (headWin hHT η.period.toNat η.width (1 + b) -
      headWin hFT η.period.toNat η.width (1 + b)) i j ∈
        centralOtherRaws (η.period.toNat + η.width))
    (hcal : ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.N.zeroModel - D.O.zeroModel) -
      (headWin hFT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1)) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1)
    (hΔ : ∀ i, centralInfinity (η.period.toNat + η.width) (((headWin hHT η.period.toNat η.width 1 -
      headWin hFT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1)
    (hlast : (headWin hHT η.period.toNat η.width (1 + b) -
        headWin hFT η.period.toNat η.width (1 + b)) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d -
            gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
              ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.N.zeroModel - D.O.zeroModel) +
          connMat ((D.N.zeroModel - D.O.zeroModel) *ᵥ
            tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0) :
    (headWin hHT η.period.toNat η.width (1 + b) - headWin hFT η.period.toNat η.width (1 + b)) *
      ((ordinaryStrideShift CohField (η.width + 1) d -
          gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
            ordinaryStrideShift CohField (η.width + 1) η.width) * (D.N.zeroModel - D.O.zeroModel) +
        connMat ((D.N.zeroModel - D.O.zeroModel) *ᵥ
          tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) = 0 := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  have hs : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT 1 (by omega)
  have htw : b * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT b (by omega)
  have hm : (1 + b) * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    grid_fit hη.1 hC hFT (1 + b) (by omega)
  have hqt : (b - 1) * η.period.toNat < n + 1 := by
    have : (b - 1) * η.period.toNat ≤ b * η.period.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨fH, fHr, fF, fFr⟩ := f1
  obtain ⟨gH, gHr, gF, gFr⟩ := fn
  have nH := noStart_of_freeAt_succ gH
  have nHr := noStart_of_freeAt_succ gHr
  have nF := noStart_of_freeAt_succ gF
  have nFr := noStart_of_freeAt_succ gFr
  obtain ⟨hFt, hFrt⟩ := bounding_tangent_sources_data hη hph hq hC hC₂ hdis hne hH hwhole D hT0
    (t' := b) (by omega) (by omega) htw hFT hFrT nF nFr
  obtain ⟨hHt, hHrt⟩ := bounding_tangents_mate hη hph hq hC hC₂ hdis hne hH hwhole hC₂' hdis' hne'
    hwhole' D Dm hOne hOneM hT0 (t' := b) (by omega) (by omega) htw hFT hFrT hHT hHrT nH nHr hbz
  have c1 : ∀ X : Diagram, FreeAt X η.period.toNat η.width 1 →
      HasPhysicalSquareCutBefore X (1 * η.period.toNat) := fun X h => (freeAt_cuts le_rfl h).1
  have c3 : ∀ X : Diagram, FreeAt X η.period.toNat η.width (1 + b) →
      HasPhysicalSquareCutBefore X ((1 + b) * η.period.toNat + η.width + 1) :=
    fun X h => (freeAt_cuts (by omega) h).2
  have hbC' : b < span C := by omega
  refine cells_entering_matrix_of_reads_last (t := b) hF hH hwhole hFT hFrT hHT hHrT hp0 hb2 hs
    htw hm hqt (centralNativeCellProduct η) hT0
    (readExc_at_bounding hη.1 hq hC hC₂ hdis hne hH hwhole (by omega) hbC'
      (Or.inr (Or.inr (Or.inl rfl))) hH hwhole.symm hHT nH htw hqt (c1 _ fH) (c3 _ gH))
    (readExc_at_bounding hη.1 hq hC hC₂ hdis hne hH hwhole (by omega) hbC'
      (Or.inr (Or.inr (Or.inr rfl))) hHr ((cellSchur_rotate H).trans hwhole.symm) hHrT nHr htw hqt
      (c1 _ fHr) (c3 _ gHr))
    (readExc_at_bounding hη.1 hq hC hC₂ hdis hne hH hwhole (by omega) hbC'
      (Or.inl rfl) hF rfl hFT nF htw hqt (c1 _ fF) (c3 _ gF))
    (readExc_at_bounding hη.1 hq hC hC₂ hdis hne hH hwhole (by omega) hbC'
      (Or.inr (Or.inl rfl)) hFr (cellSchur_rotate _) hFrT nFr htw hqt (c1 _ fFr) (c3 _ gFr))
    (fun d' hd' hlt => (hHt d' hd' hlt).trans (hFt d' hd' hlt).symm)
    (fun d' hd' hlt => (hHrt d' hd' hlt).trans (hFrt d' hd' hlt).symm)
    d hd (η.period.toNat + η.width) D.N D.O (gapRow_omits_of_pair D.pd) hXK
    (zero_diff_omits_of_pair D.pd) hFt hFrt hFm hFrm hcal hΔ hlast


section FrameTurnMem

variable {w : ℕ}

/-- The matrix of a series with coefficients in a subfield below `w + 1` has entries in it. -/
theorem powerSeriesToeplitz_mem (K : Subfield CohField) (g : PowerSeries CohField)
    (hg : ∀ k ≤ w, PowerSeries.coeff k g ∈ K) (i j : Fin (w + 1)) :
    powerSeriesToeplitz w g i j ∈ K := by
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k g) (w + 1) i j ∈ K
  rw [Shields.toeplitzLower_apply]
  split_ifs with h
  · exact hg _ (by have := i.isLt; omega)
  · exact K.zero_mem

theorem matrix_mul_mem (K : Subfield CohField) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hA : ∀ i j, A i j ∈ K) (hB : ∀ i j, B i j ∈ K) : ∀ i j, (A * B) i j ∈ K := by
  intro i j
  rw [Matrix.mul_apply]
  exact K.sum_mem fun k _ => K.mul_mem (hA i k) (hB k j)

/-- **The frame turn preserves entries in a subfield** that contains the low coefficients of
both gauges. -/
theorem frameTurn_mem (K : Subfield CohField) (g h : (PowerSeries CohField)ˣ)
    (hg : ∀ k ≤ w, PowerSeries.coeff k (g : PowerSeries CohField) ∈ K)
    (hh : ∀ k ≤ w, PowerSeries.coeff k (h : PowerSeries CohField) ∈ K)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (hA : ∀ i j, A i j ∈ K) :
    ∀ i j, ordinaryCapFrameTurn g h A i j ∈ K := by
  have hu : ∀ k ≤ w, PowerSeries.coeff k (↑(h * g) : PowerSeries CohField) ∈ K := by
    intro k hk
    rw [Units.val_mul, PowerSeries.coeff_mul]
    exact K.sum_mem fun x hx => by
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      exact K.mul_mem (hh _ (by omega)) (hg _ (by omega))
  have hui : ∀ k ≤ w, PowerSeries.coeff k (↑((h * g)⁻¹) : PowerSeries CohField) ∈ K :=
    fun k hk => unit_inv_coeff_mem K (h * g) (w + 1) (fun a ha => hu a (by omega)) k (by omega)
  unfold ordinaryCapFrameTurn
  refine matrix_mul_mem K _ _ (matrix_mul_mem K _ _ (powerSeriesToeplitz_mem K _ hui) ?_)
    (powerSeriesToeplitz_mem K _ hu)
  intro i j
  simp only [ordinaryCapTurn, Matrix.transpose_apply, Matrix.submatrix_apply]
  exact hA _ _

/-- The frame turn sends the native zero model of one read to that of the other. -/
theorem frame_turn_zeroModel (N O : H8NativeRead w)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    ordinaryCapFrameTurn O.gauge N.gauge N.zeroModel = O.zeroModel := by
  unfold H8NativeRead.zeroModel
  rw [ordinary_cap_frame_turn_normalized O.gauge N.gauge N.zero.physicalInverse, ← hturn]
  rw [cap_turn_turn']

/-- The frame turn sends the native zero model of the second read to that of the first. -/
theorem frame_turn_zeroModel_swap (N O : H8NativeRead w)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) :
    ordinaryCapFrameTurn N.gauge O.gauge O.zeroModel = N.zeroModel := by
  have hturn' : ordinaryCapTurn N.zero.physicalInverse = O.zero.physicalInverse := by
    rw [← hturn, cap_turn_turn']
  exact frame_turn_zeroModel O N hturn'

end FrameTurnMem


/-- **The mirror cuts.**  With `span D = M p + w`, a cut of `D` before `r p + w + 1` is a cut of the
half-turn before `(M - r) p`, and a cut of `D` before `r p` is a cut of the half-turn before
`(M - r) p + (w + 1)`. -/
theorem cut_rotate_mirror {D : Diagram} (hD : IsConnectedSkew D) {M p w r : ℕ}
    (hSpan : span D = M * p + w) (hr : r ≤ M) (hrp : 0 < r * p) :
    (HasPhysicalSquareCutBefore D (r * p + w + 1) →
      HasPhysicalSquareCutBefore (rotate D) ((M - r) * p)) ∧
    (HasPhysicalSquareCutBefore D (r * p) →
      HasPhysicalSquareCutBefore (rotate D) ((M - r) * p + (w + 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, M = r + k := ⟨M - r, by omega⟩
  have e : (r + k - r) = k := by omega
  rw [e]
  have h1 : (r + k) * p = r * p + k * p := Nat.add_mul _ _ _
  rw [h1] at hSpan
  constructor
  · intro h
    rw [cut_rotate_iff hD (L := k * p) (by omega)]
    have : span D - k * p + 1 = r * p + w + 1 := by omega
    rw [this]; exact h
  · intro h
    rw [cut_rotate_iff hD (L := k * p + (w + 1)) (by omega)]
    have : span D - (k * p + (w + 1)) + 1 = r * p := by omega
    rw [this]; exact h



/-- The coefficients of the whole cap depend on the diagram only through its equality. -/
theorem wholeCap_coeff_congr {D D' : Diagram} (e : D = D') {n : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hT' : (cellProfile D').2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients =
      (wholePhysicalCoframeCap (cellProfile D').2 hT').coefficients := by
  subst e; rfl

/-- The strict cuts of a read with a cut at `p` and at `2 p + w + 1`. -/
theorem cutLower_of_cuts_one {D : Diagram} {n p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (c1 : HasPhysicalSquareCutBefore D (1 * p))
    (c2 : HasPhysicalSquareCutBefore D ((1 + 1) * p + w + 1)) :
    CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized := by
  refine whole_cap_cutLower hT (fun c hc => ?_)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact c1
  · exact c2

set_option maxHeartbeats 6400000 in
-- The half-turned reads assemble the mirrored cuts, windows and first-grid facts.
/-- **The exit matrix equation of a run ending at the grid `M - 1`, from the first-grid facts.**
The half-turned reads are entered at their first grid.  The window of `rotate H` at the grid `2` is
the frame turn of the node `r = M - 2`, the cuts of the half-turned reads are the reflected cuts of
the node, and the terminal kill is that of the half-turned entering node. -/
theorem exit_one_of_facts {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (D : CellsFrameData η s t C H) {n r : ℕ} (hr : 1 ≤ r) (hM : 1 + 1 + r = span C)
    (hSpan : n + 1 = span C * η.period.toNat + η.width)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (f1 : FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (fr : FourFreeAt (η.compose C) H η.period.toNat η.width r)
    (hdef : ∃ u, headWin hHT η.period.toNat η.width 1 - headWin hFT η.period.toNat η.width 1 =
      Matrix.vecMulVec u (gapRow η.width (centralNativeCellProduct η)))
    (hFt1 : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)))
    (hFrt1 : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.O.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)))
    (hFr : headWin hFT η.period.toNat η.width r = D.N.zeroModel)
    (hFrr : headWin hFrT η.period.toNat η.width r = D.O.zeroModel)
    (hXr : ∀ i j, (headWin hHT η.period.toNat η.width r - headWin hFT η.period.toNat η.width r) i
      j ∈
      centralOtherRaws (η.period.toNat + η.width))
    (d : ℕ) (hd : d < η.width + 1)
    (hcal : ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.N.zeroModel - D.O.zeroModel) -
      (headWin hFT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1)) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1)
    (hlast : (headWin hHrT η.period.toNat η.width (1 + 1) -
        headWin hFrT η.period.toNat η.width (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d -
            gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
              ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ
            tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0) :
    ((D.N.zeroModel - D.O.zeroModel) *
          (ordinaryStrideShift CohField (η.width + 1) d -
            gapRow η.width (centralNativeCellProduct η) ⟨d, hd⟩ •
              ordinaryStrideShift CohField (η.width + 1) η.width) -
        connMat ((D.N.zeroModel - D.O.zeroModel) *ᵥ
          tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η)))) *
      (headWin hHT η.period.toNat η.width r - headWin hFT η.period.toNat η.width r) = 0 := by
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hFr' : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
  have hHr' : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1 := by
    have h := D.pd.hT
    rw [← h, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, D.pd.hg0, D.pd.hh0, mul_one]
  have hρw := gapRow_last (w := η.width) (centralNativeCellProduct η) hT0
  have hs : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := grid_fit hη.1 hC hFT 1 (by omega)
  have hm : (1 + 1) * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    grid_fit hη.1 hC hFT (1 + 1) (by omega)
  have hwn : η.width ≤ n := by omega
  have hFrrT : (cellProfile (rotate (rotate (η.compose C)))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [SkewGluing.rotate_rotate]; exact hFT
  have hHrrT : (cellProfile (rotate (rotate H))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [SkewGluing.rotate_rotate]; exact hHT
  obtain ⟨fH, fHr, fF, fFr⟩ := f1
  obtain ⟨rH, rHr, rF, rFr⟩ := fr
  obtain ⟨u, hu⟩ := hdef
  obtain ⟨u', hu'⟩ := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT hs _ ⟨u, hu⟩
  have hrM : r < span C := by omega
  have hMr : span C - r = 1 + 1 := by omega
  have hrp : 0 < r * η.period.toNat := Nat.mul_pos (by omega) hp0
  have spF : span (η.compose C) = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT; exact_mod_cast this
  have spH : span H = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hH).trans hHT; exact_mod_cast this
  have sF : span (η.compose C) = span C * η.period.toNat + η.width := by omega
  have sH : span H = span C * η.period.toNat + η.width := by omega
  have sFr : span (rotate (η.compose C)) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sF
  have sHr : span (rotate H) = span C * η.period.toNat + η.width := by
    rw [span_rotate]; exact sH
  -- the mirrored cuts of the node `r`
  have mir : ∀ X : Diagram, IsConnectedSkew X → span X = span C * η.period.toNat + η.width →
      FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore (rotate X) ((span C - r) * η.period.toNat) ∧
        HasPhysicalSquareCutBefore (rotate X) ((span C - r) * η.period.toNat + (η.width + 1)) := by
    intro X hX hsX hfX
    obtain ⟨c1, c2⟩ := freeAt_cuts hr hfX
    obtain ⟨m1, m2⟩ := cut_rotate_mirror hX hsX hrM.le hrp
    exact ⟨m1 c2, m2 c1⟩
  have cutsOf : ∀ X : Diagram, FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore X (r * η.period.toNat) ∧
        HasPhysicalSquareCutBefore X (r * η.period.toNat + (η.width + 1)) :=
    fun X h => freeAt_cuts hr h
  have hgH := padded_gauge_of_whole hHT hwn D.N.gauge (D.readH.gauge hHT).1
  have hhH := padded_gauge_rotate hH hHT hHrT hwn D.O.gauge (D.readHr.gauge hHrT).1
  have hgF := padded_gauge_of_whole hFT hwn D.N.gauge (D.readF.gauge hFT).1
  have hhF := padded_gauge_rotate hF hFT hFrT hwn D.O.gauge (D.readFr.gauge hFrT).1
  have tH := head_window_turn hH hSpan hp0 hr hrM hHT hHrT (cutsOf H rH).1 (cutsOf H rH).2
    (mir H hH sH rH).1 (mir H hH sH rH).2 D.N.gauge D.O.gauge hgH hhH
  have tF := head_window_turn hF hSpan hp0 hr hrM hFT hFrT (cutsOf _ rF).1 (cutsOf _ rF).2
    (mir _ hF sF rF).1 (mir _ hF sF rF).2 D.N.gauge D.O.gauge hgF hhF
  rw [hMr] at tH tF
  -- the half-turned rotate F
  have hFrcoef : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate (rotate (η.compose
    C)))).2
      hFrrT).coefficients k = PowerSeries.coeff k (D.N.gauge : PowerSeries CohField) := by
    intro k hk
    rw [congrFun (wholeCap_coeff_congr SkewGluing.rotate_rotate hFrrT hFT) k]
    exact (D.readF.gauge hFT).1 k hk
  have hgFr := padded_gauge_of_whole hFrT hwn D.O.gauge (D.readFr.gauge hFrT).1
  have hhFr := padded_gauge_rotate hFr' hFrT hFrrT hwn D.N.gauge hFrcoef
  have tFr := head_window_turn hFr' (n := n) (M := span C) (w := η.width) hSpan hp0 hr hrM hFrT
    hFrrT
    (cutsOf _ rFr).1 (cutsOf _ rFr).2 (mir _ hFr' sFr rFr).1 (mir _ hFr' sFr rFr).2
    D.O.gauge D.N.gauge hgFr hhFr
  rw [hMr] at tFr
  have hD0 := D0_facts_of_turn D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ
  -- the windows of the half-turned reads at the grid `2`
  have hFm : headWin hFrT η.period.toNat η.width (1 + 1) = D.O.zeroModel := by
    rw [← tF, hFr]; exact frame_turn_zeroModel D.N D.O D.pd.hturnZ
  have hFrm : headWin hFrrT η.period.toNat η.width (1 + 1) = D.N.zeroModel := by
    rw [← tFr, hFrr]; exact frame_turn_zeroModel_swap D.N D.O D.pd.hturnZ
  have hXK : ∀ i j, (headWin hHrT η.period.toNat η.width (1 + 1) -
      headWin hFrT η.period.toNat η.width (1 + 1)) i j ∈
        centralOtherRaws (η.period.toNat + η.width) := by
    rw [← tH, ← tF, ← ordinaryCapFrameTurn_sub]
    exact frameTurn_mem _ D.O.gauge D.N.gauge D.pdR.hgL' D.pd.hgL' _ hXr
  -- the first-grid statements of the half-turned reads
  have hwin1 : headWin hFrrT η.period.toNat η.width 1 = headWin hFT η.period.toNat η.width 1 :=
    headWin_congr SkewGluing.rotate_rotate hFrrT hFT _ _ _
  have hwin1H : headWin hHrrT η.period.toNat η.width 1 = headWin hHT η.period.toNat η.width 1 :=
    headWin_congr SkewGluing.rotate_rotate hHrrT hHT _ _ _
  have hpredN : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        headWin hFrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    intro d' hd' _
    have := congrArg (fun M => M *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct
      η))) hu'
    simp only [Matrix.sub_mulVec, vecMulVec_mulVec_td u' _ hρw] at this
    exact sub_eq_zero.mp this
  have hpredO : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hHrrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        headWin hFrrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    intro d' hd' _
    rw [hwin1, hwin1H]
    have := congrArg (fun M => M *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct
      η))) hu
    simp only [Matrix.sub_mulVec, vecMulVec_mulVec_td u _ hρw] at this
    exact sub_eq_zero.mp this
  have hFrt : ∀ d' (hd' : d' < η.width + 1), d' < η.width →
      headWin hFrrT η.period.toNat η.width 1 *ᵥ
          tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) =
        D.N.zeroModel *ᵥ tdVec η.width d' hd' (gapRow η.width (centralNativeCellProduct η)) := by
    intro d' hd' hlt
    rw [hwin1]; exact hFt1 d' hd' hlt
  have hcal' : ∀ i, centralInfinity (η.period.toNat + η.width) ((((D.O.zeroModel - D.N.zeroModel) -
      (headWin hFrT η.period.toNat η.width 1 - headWin hFrrT η.period.toNat η.width 1)) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro i
    have e : (D.O.zeroModel - D.N.zeroModel) -
        (headWin hFrT η.period.toNat η.width 1 - headWin hFrrT η.period.toNat η.width 1) =
        -((D.N.zeroModel - D.O.zeroModel) -
          (headWin hFT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1)) := by
      rw [hwin1]; abel
    rw [e, Matrix.neg_mulVec, Pi.neg_apply, Valuation.map_neg]
    exact hcal i
  have hΔ' : ∀ i, centralInfinity (η.period.toNat + η.width)
      (((headWin hHrT η.period.toNat η.width 1 - headWin hFrT η.period.toNat η.width 1) *ᵥ
        tdVec η.width d hd (gapRow η.width (centralNativeCellProduct η))) i) < 1 := by
    intro i
    rw [hu', vecMulVec_mulVec_td u' _ hρw, Pi.zero_apply]
    exact centralInfinity_zero_lt_one _
  -- the cuts of the half-turned reads
  have c1 : ∀ X : Diagram, FreeAt X η.period.toNat η.width 1 →
      HasPhysicalSquareCutBefore X (1 * η.period.toNat) := fun X h => (freeAt_cuts le_rfl h).1
  have c2 : ∀ X : Diagram, IsConnectedSkew X → span X = span C * η.period.toNat + η.width →
      FreeAt X η.period.toNat η.width r →
      HasPhysicalSquareCutBefore (rotate X) ((1 + 1) * η.period.toNat + η.width + 1) := by
    intro X hX hsX hfX
    have := (mir X hX hsX hfX).2
    rw [hMr] at this
    exact this
  have hc1rr : ∀ X : Diagram, FreeAt X η.period.toNat η.width 1 →
      HasPhysicalSquareCutBefore (rotate (rotate X)) (1 * η.period.toNat) := by
    intro X h
    rw [SkewGluing.rotate_rotate]; exact c1 X h
  refine cells_exit_matrix_one (F := η.compose C) (H := H) (F' := rotate (η.compose C))
    (H' := rotate H) (M := span C) hF hH rfl rfl
    (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) hSpan hr hM hFT hFrT hHT hHrT hFrT
      hFrrT
    hHrT hHrrT hFr' hHr' hp0 hs hm
    (cutLower_of_cuts_one hHrT (c1 _ fHr) (c2 H hH sH rH))
    (cutLower_of_cuts_one hHrrT (hc1rr _ fH) (c2 _ hHr' sHr rHr))
    (cutLower_of_cuts_one hFrT (c1 _ fFr) (c2 _ hF sF rF))
    (cutLower_of_cuts_one hFrrT (hc1rr _ fF) (c2 _ hFr' sFr rFr))
    (gapRow η.width (centralNativeCellProduct η)) hρw hpredN hpredO d hd (η.period.toNat + η.width)
    D.N D.O D.O D.N (gapRow_omits_of_pair D.pd) hXK (zero_diff_omits_of_pair D.pdR) hFrt1 hFrt hFm
    hFrm hcal' hΔ' hlast (cutsOf H rH).1 (cutsOf H rH).2 (mir H hH sH rH).1 (mir H hH sH rH).2
    (cutsOf _ rF).1 (cutsOf _ rF).2 (mir _ hF sF rF).1 (mir _ hF sF rF).2 D.N.gauge D.O.gauge
    hgH hhH hgF hhF hD0.2.2 (neg_sub _ _).symm



section Terminal

variable {w : ℕ}

/-- **The last column of `K_d` vanishes for `d ≥ L`, for any `L` supporting the last column of
`D_0`.** -/
theorem Kd_last_col_zero_at (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hturn : ordinaryCapTurn O.zero.physicalInverse = N.zero.physicalInverse) {L : ℕ} (hLw : L ≤ w)
    (hsupp : ∀ a : Fin (w + 1), a.val + L < w → (N.zeroModel - O.zeroModel) a (Fin.last w) = 0)
    (d : ℕ) (hd : d < w + 1) (hLd : L ≤ d) (ρ : Fin (w + 1) → CohField) :
    ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) +
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
          (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) = 0 := by
  obtain ⟨h0w, -, hΨ⟩ := D0_facts_of_turn N O hg0 hh0 hturn
  ext i
  rw [Matrix.mulVec_single_one]
  have := terminal_U_last_col_zero_of_reflection O.gauge N.gauge
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])
    (N.zeroModel - O.zeroModel) L hLw h0w hsupp hΨ ρ ⟨d, hd⟩ hLd i
  simpa [tdVec, connMat, terminalMult] using this

/-- **The words of a source read at a zero/zero grid are those of the native zero table.** -/
theorem source_zero_words {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) {g : ℕ}
    (hg1 : 1 ≤ g) (hgC : g ≤ span C) (N : H8NativeRead η.width) (tN : NativeZeroTable η s t N)
    (hX : Xw C (g : ℤ) = 0) (hY : Yw C (g : ℤ) = 0) (i : Fin (η.width + 1)) :
    (i ∈ N.zero.rows ↔ Xw (η.compose C) ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ N.zero.cols ↔ Yw (η.compose C) ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) := by
  have hpz : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
  have hxw : (i.val : ℤ) ≤ η.widthZ := by
    have := Nat.le_of_lt_succ i.isLt
    change (i.val : ℤ) ≤ (η.width : ℤ)
    exact_mod_cast this
  have hw' := native_grid_all_closed_words hη hph hp2 hC (j := (g : ℤ)) (x := (i.val : ℤ))
    (by positivity) (by exact_mod_cast hgC) (by positivity) hxw
  have e : (((g * η.period.toNat + 0 + i.val : ℕ)) : ℤ) = (g : ℤ) * η.period + (i.val : ℤ) := by
    push_cast; rw [hpz]; ring
  rw [e, hw'.1, hw'.2, hX, hY]
  exact ⟨(tN i).1, (tN i).2⟩

/-- The entering matrix of a shift `d < w + 1`, unfolded. -/
theorem runK_of_lt (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    runK N O ρ d =
      (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1)
        w) *
          (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ) :=
            by
  simp [runK, hd]

/-- The exit matrix of a shift `d < w + 1`, unfolded. -/
theorem runK'_of_lt (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    runK' N O ρ d =
      (N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w +
            1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ) := by
  simp [runK', hd]

/-- The first node of a run. -/
theorem runDiff_one {F H : Diagram} {n p b R : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hR : 1 ≤ R) :
    RunDiff hFT hHT p w b R 1 = headWin hHT p w (1 + b) - headWin hFT p w (1 + b) := by
  simp [RunDiff, hR, Nat.add_comm b 1]

/-- The last node of a run. -/
theorem runDiff_last {F H : Diagram} {n p b R : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hR : 1 ≤ R) :
    RunDiff hFT hHT p w b R R = headWin hHT p w (b + R) - headWin hFT p w (b + R) := by
  simp [RunDiff, hR]

/-- **The terminal data of the native zero boards of a frame.**  `L` is the larger span of the two
genuine native components ending at `w`, with span `0` when there is only a unit or absence:

> Let \(L<w\) be the larger span of the two genuine native components ending at \(w\), with span
> 0 if there is only a unit or absence. ... Choose the native direction with a terminal component
> on \([w-L,w]\).

`support_end` is the case `L = 0`: both last columns of the physical inverses are supported at the
terminal input alone.  `wide` is a native direction `N` whose last column starts at the output `s`
(the terminal component on `[s, w]` is genuine, in the row list `N.zero.rows`, and `s ≥ 1`
excludes the spanning table), the other direction's last column vanishing below `s` as well.  The
facts are statements about the two zero boards and are checked there; they are hypotheses here
because the Lean tree does not choose the direction: when the other direction is the wider one the
statement is the half-turned run's. -/
inductive ZeroRunBoardFacts (N O : H8NativeRead w) : ℕ → Prop
  | support_end
      (hN : ∀ b : Fin (w + 1), b.val < w → N.zero.physicalInverse b (Fin.last w) = 0)
      (hO : ∀ b : Fin (w + 1), b.val < w → O.zero.physicalInverse b (Fin.last w) = 0) :
      ZeroRunBoardFacts N O 0
  | wide {s : ℕ} (hs1 : 1 ≤ s) (hsw : s < w) (hlastrow : Fin.last w ∈ N.zero.rows)
      (hz : ∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0)
      (hne : N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0)
      (hzO : ∀ b : Fin (w + 1), b.val < s → O.zero.physicalInverse b (Fin.last w) = 0) :
      ZeroRunBoardFacts N O (w - s)

theorem ZeroRunBoardFacts.le {N O : H8NativeRead w} {L : ℕ} (h : ZeroRunBoardFacts N O L) :
    L ≤ w := by
  cases h with
  | support_end => omega
  | wide => omega

/-- The last column of `D_0` is supported on `[w - L, w]`. -/
theorem ZeroRunBoardFacts.supp {N O : H8NativeRead w} {L : ℕ} (h : ZeroRunBoardFacts N O L) :
    ∀ a : Fin (w + 1), a.val + L < w → (N.zeroModel - O.zeroModel) a (Fin.last w) = 0 := by
  intro a ha
  unfold H8NativeRead.zeroModel
  rw [Matrix.sub_apply]
  cases h with
  | support_end hN hO =>
    rw [normalized_last_col_support N.gauge _ 0 (fun b hb => hN b (by omega)) a ha,
      normalized_last_col_support O.gauge _ 0 (fun b hb => hO b (by omega)) a ha, sub_zero]
  | wide hs1 hsw hlr hz hne hzO =>
    rename_i s
    rw [normalized_last_col_support N.gauge _ (w - s) (fun b hb => hz b (by omega)) a ha,
      normalized_last_col_support O.gauge _ (w - s) (fun b hb => hzO b (by omega)) a ha, sub_zero]

/-- The two cases of the terminal data. -/
theorem ZeroRunBoardFacts.cases' {N O : H8NativeRead w} {L : ℕ} (h : ZeroRunBoardFacts N O L) :
    L = 0 ∨ ∃ (s : ℕ) (hsw : s < w), 1 ≤ s ∧ Fin.last w ∈ N.zero.rows ∧
      (∀ b : Fin (w + 1), b.val < s → N.zero.physicalInverse b (Fin.last w) = 0) ∧
      N.zero.physicalInverse ⟨s, by omega⟩ (Fin.last w) ≠ 0 ∧ L = w - s := by
  cases h with
  | support_end => exact Or.inl rfl
  | wide hs1 hsw hlr hz hne hzO => exact Or.inr ⟨_, hsw, hs1, hlr, hz, hne, rfl⟩

end Terminal


theorem noBadZeroGrids_of_frame_runs {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (D : CellsFrameData η s t C H)
    (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hFHH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
      FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
        η.period.toNat)
    (h1free : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    {L : ℕ} (hboards : ZeroRunBoardFacts D.N D.O L)
    (hkillM : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e < span C →
      TerminalKill L
        (headWin (rotate_top hH hHT) η.period.toNat η.width (1 + (span C - e)) -
          headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width
            (1 + (span C - e))))
    (hexit : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
      IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → e + 2 ≤ span C →
      RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O
        (gapRow η.width (centralNativeCellProduct η))) :
    NoBadZeroGrids η C H := by
  classical
  have hF : IsConnectedSkew (η.compose C) := hη.1.isConnectedSkew_compose hC
  have hT0 := centralNativeCellProduct_coeff_zero D
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  apply noBadZeroGrids_of_zero_run_ingredients hη.1 hC hH hwhole D.N
    (fun hHT => (D.readH.gauge hHT).1) (fun hFT => (D.readF.gauge hFT).1)
  intro n hFT hHT b e hbe heM hbad hnb hne hnfree
  have hmax : IsMaximalZeroRun hF hFT hHT b e := ⟨hbe, heM, hbad, hnb, hne, hnfree⟩
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hR : 1 ≤ e - b - 1 := by omega
  have hfit : ∀ g, 1 ≤ g → g ≤ b + (e - b - 1) → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g (by omega)
  have hfit' : ∀ g, 1 ≤ g → g < span C → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g h
  have hnode : ∀ g, b < g → g ≤ b + (e - b - 1) → FourFreeAt (η.compose C) H η.period.toNat
      η.width g := fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 (by omega)).1).1
  have h1C : 1 < span C := by omega
  have h1f : FourFreeAt (η.compose C) H η.period.toNat η.width 1 := by
    by_cases hb0 : b = 0
    · subst hb0
      exact hnode 1 (by omega) (by omega)
    · exact h1free hFT hHT b e hmax (by omega)
  have hzz : ∀ g, b < g → g ≤ b + (e - b - 1) → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
      Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0 := by
    intro g h1 h2
    have hz := hbad g h1 (by omega)
    have hn := hnode g h1 h2
    have hgC : g < span C := by omega
    have e1 := source_bit_of_free hη hph hq hC (by omega) hgC hF hn.2.2.1
    have e2 := source_bit_of_free_rotate hη hph hq hC (by omega) hgC hn.2.2.2
    exact ⟨hz.2.1, by rw [← e1]; exact hz.2.1, hz.2.2, by rw [← e2]; exact hz.2.2⟩
  obtain ⟨hzF, hzFr⟩ := source_zero_nodes hη hph hq hC hFT hFrT hfit (by omega) D.N D.O
    D.tableZ D.tableZR (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1 hzz
    (fun g h1 h2 => (hnode g h1 h2).2.2.1) (fun g h1 h2 => (hnode g h1 h2).2.2.2)
  obtain ⟨hXK, hD0K⟩ := run_membership_of_free_nodes hF hH hFT hFrT hHT hp0 hR hfit hnode D.N D.O
    D.pd.hw (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 (D.readFr.gauge hFrT).1
    D.pd.hgL' D.pdR.hgL' hzF hzFr
  have hρK := gapRow_omits_of_pair D.pd
  have hwn : η.width + 1 ≤ n + 1 := by
    have := grid_fit hη.1 hC hFT 0 (by omega)
    simpa using this
  have hL0 : headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).1
  have hR0 : headWin hHrT η.period.toNat η.width 0 = headWin hFrT η.period.toNat η.width 0 :=
    (grid0_windows_of_frame hη hq hC hH hwhole D hFT hFrT hHT hHrT hwn).2
  have hnc : NativeContactAt hFT hFrT η.period.toNat η.width (b + 1) :=
    nativeContactAt_of_grid0Rows hFT hFrT D.N D.O (hzF (b + 1) (by omega) (by omega))
      (hzFr (b + 1) (by omega) (by omega))
      (grid0Rows_of_frame hη hph hq hC hC.2.1 D hFT hFrT hwn)
  have tF := freeHeadTangent_source hη hph hq hC D hFT h1C h1f.2.2.1
  have tFr := freeHeadTangent_source_rotate hη hph hq hC D hFT hFrT h1C h1f.2.2.2
  have hcal := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_cal_lt_one_of_tangent hFT hFrT D.N D.O _ hT0 tF tFr d hd
  have hΔ := fun (d : ℕ) (hd : d < η.width + 1) =>
    first_grid_diff_lt_one_of_tangent hFT hHT D.N _ hT0 (hFHH hHT h1f h1C) tF d hd
  -- the first-grid defect is exact
  have hX1 : ∀ i j, (headWin hHT η.period.toNat η.width 1 -
      headWin hFT η.period.toNat η.width 1) i j ∈ centralOtherRaws (η.period.toNat + η.width) := by
    intro i j
    rw [Matrix.sub_apply]
    exact (centralOtherRaws _).sub_mem
      (free_head_window_omits (by omega) hp0 hH hHT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readH.gauge hHT).1 D.pd.hgL' h1f.1 i j)
      (free_head_window_omits (by omega) hp0 hF hFT (hfit' 1 le_rfl h1C) D.pd.hw D.N.gauge
        (D.readF.gauge hFT).1 D.pd.hgL' h1f.2.2.1 i j)
  have hdef := first_defect_of_tangent hFT hHT _ hT0 hρK hX1 hΔ
  have hD0 := D0_facts_of_turn D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ
  have hgT : (↑(D.N.gauge * D.O.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul]; exact D.pd.hT
  have hgT' : (↑(D.O.gauge * D.N.gauge) : PowerSeries CohField) =
      centralNativeCellProduct η := by rw [Units.val_mul, mul_comm]; exact D.pd.hT
  set ρ0 := gapRow η.width (centralNativeCellProduct η) with hρ0
  have hrint := run_hint_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hfit hnode h1f D.N D.O
    ρ0 hρK
    hD0K hXK hzF hzFr hcal hΔ
  have hrsame := run_hsame_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hR hfit hnode D.N D.O ρ0
    hzF hzFr hL0 hR0 hnc
  have hrcorner := run_hcorner_of_free_nodes_turn hF hH hwhole hFT hFrT hHT hHrT hw hfit hnode D.N
    D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ hzF hzFr
  have hFt1 := source_tangent_first hη hph hq hC D hFT h1C h1f.2.2.1
  have hFrt1 := source_tangent_first_rotate hη hph hq hC D hFT hFrT h1C h1f.2.2.2
  -- the run ending at the last grid
  have hexitLast : e = span C → RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0
    := by
    intro hes d _ _ hR'
    have hrdef := first_defect_rotate hF hH hwhole hFT hFrT hHT hHrT (hfit' 1 le_rfl h1C) _ hdef
    have hSpan := frame_span_eq hη.1 hC hFT
    have hcuts : ∀ D' : Diagram, ∀ g, 1 ≤ g → FreeAt D' η.period.toNat η.width g →
        HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0) ∧
          HasPhysicalSquareCutBefore D' (g * η.period.toNat + 0 + (η.width + 1)) := by
      intro D' g hg hD'
      obtain ⟨c1, c2⟩ := freeAt_cuts hg hD'
      exact ⟨by simpa only [Nat.add_zero] using c1,
        by simpa only [Nat.add_zero, Nat.add_assoc] using c2⟩
    have hl := hnode (b + (e - b - 1)) (by omega) le_rfl
    have hMr : span C - (b + (e - b - 1)) = 1 := by omega
    have c1 := hcuts H (b + (e - b - 1)) (by omega) hl.1
    have c2 := hcuts (η.compose C) (b + (e - b - 1)) (by omega) hl.2.2.1
    have c3 := hcuts (rotate H) 1 le_rfl h1f.2.1
    have c4 := hcuts (rotate (η.compose C)) 1 le_rfl h1f.2.2.2
    simp only [Nat.add_zero] at c1 c2 c3 c4
    have hwn' : η.width ≤ n := by omega
    exact last_defect_exit (M := span C) hR' hF hH hSpan hp0 (by omega) hFT hFrT hHT hHrT
      c1.1 c1.2 (by rw [hMr]; exact c3.1) (by rw [hMr]; exact c3.2) c2.1 c2.2
      (by rw [hMr]; exact c4.1) (by rw [hMr]; exact c4.2) D.N.gauge D.O.gauge
      (padded_gauge_of_whole hHT hwn' D.N.gauge (D.readH.gauge hHT).1)
      (padded_gauge_rotate hH hHT hHrT hwn' D.O.gauge (D.readHr.gauge hHrT).1)
      (padded_gauge_of_whole hFT hwn' D.N.gauge (D.readF.gauge hFT).1)
      (padded_gauge_rotate hF hFT hFrT hwn' D.O.gauge (D.readFr.gauge hFrT).1)
      D.N D.O _ hgT hD0.2.2 hrdef d
  -- the last-column input for the shifts `d ≥ L`
  have hLw := hboards.le
  have hsupp := hboards.supp
  have hturn' : ordinaryCapTurn D.N.zero.physicalInverse = D.O.zero.physicalInverse := by
    rw [← D.pd.hturnZ, cap_turn_turn']
  have hsupp' : ∀ a : Fin (η.width + 1), a.val + L < η.width →
      (D.O.zeroModel - D.N.zeroModel) a (Fin.last η.width) = 0 := by
    intro a ha
    have := hsupp a ha
    rw [Matrix.sub_apply] at this ⊢
    linear_combination -this
  have hlastE : ∀ d (hd : d < η.width + 1), L ≤ d → runK D.N D.O ρ0 d *ᵥ
      (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) = 0 := by
    intro d hd hLd
    rw [runK_of_lt _ _ _ hd]
    exact Kd_last_col_zero_at D.N D.O D.pd.hg0 D.pdR.hg0 D.pd.hturnZ hLw hsupp d hd hLd ρ0
  have hlastX : ∀ d (hd : d < η.width + 1), L ≤ d →
      ((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
          ordinaryStrideShift CohField (η.width + 1) η.width) * (D.O.zeroModel - D.N.zeroModel) +
        connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
        (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) = 0 := by
    intro d hd hLd
    exact Kd_last_col_zero_at D.O D.N D.pdR.hg0 D.pd.hg0 hturn' hLw hsupp' d hd hLd ρ0
  -- the entering equation of a run with `1 ≤ b`, from its last-column input
  have hentG : 1 ≤ b → ∀ d (hd : d < η.width + 1),
      RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 *ᵥ
        (runK D.N D.O ρ0 d *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 * runK D.N D.O ρ0 d = 0 := by
    intro hb1 d hd hl
    rw [runDiff_one hFT hHT hR] at hl ⊢
    rw [runK_of_lt _ _ _ hd] at hl ⊢
    by_cases hb : b = 1
    · subst hb
      exact entering_one_of_free hF hH hwhole hFT hFrT hHT hHrT hp0 (hfit' 1 le_rfl h1C)
        (hfit' (1 + 1) (by omega) (by omega)) h1f (hnode (1 + 1) (by omega) (by omega))
        (centralNativeCellProduct η) hT0 hdef d hd (η.period.toNat + η.width) D.N D.O hρK
        (hXK (1 + 1) (by omega) (by omega)) hD0K hFt1 hFrt1 (hzF (1 + 1) (by omega) (by omega))
        (hzFr (1 + 1) (by omega) (by omega)) (hcal d hd) (hΔ d hd) hl
    · exact entering_far_of_facts hη hph hq hC hC2 hdisc hintne hH hwhole hC2' hdisc' hintne'
        hwhole' D Dm hOne hOneM (b := b) (by omega) (by omega) hFT hFrT hHT hHrT h1f
        (hnode (1 + b) (by omega) (by omega))
        (fun hb' hx hxr => hnb ⟨hb1, by omega, hb', hx, hxr⟩)
        (hzF (1 + b) (by omega) (by omega)) (hzFr (1 + b) (by omega) (by omega)) d hd
        (hXK (1 + b) (by omega) (by omega)) (hcal d hd) (hΔ d hd) hl
  -- the exit equation of a run with `e + 1 = M`, from the last-column input of the turned node
  have hexitG : e + 1 = span C → ∀ d (hd : d < η.width + 1),
      (headWin hHrT η.period.toNat η.width (1 + 1) - headWin hFrT η.period.toNat η.width (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
            ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel1 d hd hl
    have hr1 : 1 ≤ e - 1 := by omega
    have hRD : b + (e - b - 1) = e - 1 := by omega
    rw [runDiff_last hFT hHT hR, hRD, runK'_of_lt _ _ _ hd]
    exact exit_one_of_facts hη hq hC hH hwhole D hr1 (by omega) (frame_span_eq hη.1 hC hFT)
      hFT hFrT hHT hHrT h1f (hnode (e - 1) (by omega) (by omega)) hdef hFt1 hFrt1
      (hzF (e - 1) (by omega) (by omega)) (hzFr (e - 1) (by omega) (by omega))
      (hXK (e - 1) (by omega) (by omega)) d hd (hcal d hd) hl
  -- the exit equation at the shifts `d ≥ L`
  have hexitGe : e < span C → ∀ d, L ≤ d → d < η.width →
      (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) → 1 ≤ e - b - 1 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel d hLd hdw hceil hR'
    by_cases hel1 : e + 1 = span C
    · exact hexitG hel1 d (by omega) (by
        have := hlastX d (by omega) hLd
        rw [this, Matrix.mulVec_zero])
    · exact hexit hFT hHT b e hmax (by omega) d hdw hceil hR'
  have h0w' : (D.O.zeroModel - D.N.zeroModel) 0 (Fin.last η.width) = 0 := by
    have := hD0.1
    rw [Matrix.sub_apply] at this ⊢
    linear_combination -this
  -- the terminal kill of the first node of a run with `1 ≤ b`
  have hkillX1 : 1 ≤ b → 0 < L →
      TerminalKill L (headWin hHT η.period.toNat η.width (1 + b) -
        headWin hFT η.period.toNat η.width (1 + b)) := by
    intro hb1 hL0'
    obtain hL | ⟨s, hsw, hs1, hlr, hz, hne, hLs⟩ := hboards.cases'
    · omega
    · have hk := terminal_kill_of_run_equations (F := η.compose C) (H := H) (n := n)
        (p := η.period.toNat) (w := η.width) (L := L) (s := s) (r := e - b - 1)
        (fun j => b + j) (runRho ρ0) (runK D.N D.O ρ0) (runK' D.N D.O ρ0)
        (by omega) hL0' (by omega) hs1 hp0 hH hF hHT hFT
        (fun k hk => by
          rw [← congrFun (whole_cap_coefficients_eq hHT) k,
            ← congrFun (whole_cap_coefficients_eq hFT) k, (D.readH.gauge hHT).1 k (by omega),
            (D.readF.gauge hFT).1 k (by omega)])
        (by
          rw [← congrFun (whole_cap_coefficients_eq hHT) 0, (D.readH.gauge hHT).1 0 (Nat.zero_le _),
            PowerSeries.coeff_zero_eq_constantCoeff_apply, D.pd.hg0])
        D.N hlr hz hne D.pd.hg0 (D.readH.gauge hHT).1 (D.readF.gauge hFT).1
        (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1))
        (by simp [RunDiff]) (by simp [RunDiff])
        (fun j h1 h2 => by
          simp [RunDiff, h1, h2])
        (fun d hLd hdw hceil hR' => by
          have hd : d < η.width + 1 := by omega
          refine hentG hb1 d hd ?_
          have := hlastE d hd hLd
          rw [this, Matrix.mulVec_zero])
        (fun d hLd hdw hceil hR' => by
          by_cases hel : e < span C
          · exact hexitGe hel d hLd hdw hceil hR'
          · exact hexitLast (by omega) d hdw hceil hR')
        (fun d hLd hdw j h1 h2 => hrint d hdw j h1 h2)
        (fun d hLd hdw j h1 => hrsame d hdw j h1)
        hrcorner
        (fun j h1 h2 => hfit _ (by omega) (by omega))
        (fun j h1 h2 => by omega)
        (fun j h1 h2 => (hnode (b + j) (by omega) (by omega)).1)
        (fun j h1 h2 => (hnode (b + j) (by omega) (by omega)).2.2.1)
        (fun j h1 h2 => hzF (b + j) (by omega) (by omega))
        (fun j h1 h2 i => source_zero_words hη hph hq hC (by omega) (by omega) D.N D.tableZ
          (hzz (b + j) (by omega) (by omega)).1 (hzz (b + j) (by omega) (by omega)).2.1 i)
      have := hk 1 le_rfl hR
      rwa [runDiff_one hFT hHT hR] at this
  have hent' : RunEnteringEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0 := by
    by_cases hb0 : b = 0
    · intro d _ _ hR'
      subst hb0
      exact first_defect_entering hR' hFT hHT D.N D.O D.O.gauge D.N.gauge _ hgT hD0.2.2 hdef d
    · intro d hdw hceil hR'
      have hd : d < η.width + 1 := by omega
      have hb1 : 1 ≤ b := by omega
      refine hentG hb1 d hd ?_
      by_cases hLd : L ≤ d
      · rw [hlastE d hd hLd, Matrix.mulVec_zero]
      · rw [runDiff_one hFT hHT hR, runK_of_lt _ _ _ hd]
        exact kill_Kd_last_col _ _ (hkillX1 hb1 (by omega)) hD0.1 hsupp ρ0 d hd
  have hexit' : RunExitEq hFT hHT η.period.toNat η.width b (e - b - 1) D.N D.O ρ0 := by
    by_cases hel : e < span C
    · intro d hdw hceil hR'
      by_cases hel1 : e + 1 = span C
      · have hd : d < η.width + 1 := by omega
        refine hexitG hel1 d hd ?_
        by_cases hLd : L ≤ d
        · rw [hlastX d hd hLd, Matrix.mulVec_zero]
        · have hkM := hkillM hFT hHT b e hmax hel
          rw [show span C - e = 1 by omega] at hkM
          exact kill_Kd_last_col _ _ hkM h0w' hsupp' ρ0 d hd
      · exact hexit hFT hHT b e hmax (by omega) d hdw hceil hR'
    · exact hexitLast (by omega)
  exact ⟨runRho ρ0, runK D.N D.O ρ0, runK' D.N D.O ρ0, hent', hexit', hrint, hrsame, hrcorner⟩


/-- **The setting-level inputs of the zero-run theorem.**  For a pure-cell setting the outer has at
least two cells, a discrete nonempty interior, and so does its half-turn (the half-turned setting
is a setting), the half-turned source has the Schur function of the half-turned mate, and the
mate's head flags at the grids where a source bit is one are native in both frames
(`noBadOne_supply`). -/
theorem cells_setting_zero_run_facts {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ) (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : CarriedWin1 χ H) :
    2 ≤ χ.D.card ∧ HasDiscreteInterior χ.D ∧ (SkewRibbonPeriod.interior χ.D).Nonempty ∧
      2 ≤ (rotate χ.D).card ∧ HasDiscreteInterior (rotate χ.D) ∧
      (SkewRibbonPeriod.interior (rotate χ.D)).Nonempty ∧
      cellSchur (χ.ω.rotate.compose (rotate χ.D)) = cellSchur (rotate H) ∧
      NoBadOneAt' χ.ω s0 t0 χ.D H ∧
      NoBadOneAt' χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) (rotate χ.D) (rotate H) := by
  obtain ⟨-, -, -, hD2, hdisc, hne, -, -⟩ := cells_setting_basic hset
  obtain ⟨-, -, -, hD2', hdisc', hne', -, hwhole'⟩ := cells_setting_basic hset.rotate_mate
  obtain ⟨hO, hOM⟩ := (noBadOne_supply F H χ hset s0 t0 hph0 hw1).1 hwin1
  exact ⟨hD2, hdisc, hne, hD2', hdisc', hne', hwhole', hO, hOM⟩

/-- **Non-vacuity of the terminal data.**  The window board of the two-row witness (width `2`,
last column of the inverse starting at the output `1`) satisfies `ZeroRunBoardFacts.wide` with
`L = 1`. -/
theorem zeroRunBoardFacts_wide_nonvacuous : ∃ N O : H8NativeRead 2, ZeroRunBoardFacts N O (2 - 1)
  := by
  obtain ⟨gs, hgs⟩ := wit_gauge_series witC.coefficients witC_zero
  have hgs' : ∀ k ≤ 2, witC.coefficients k = PowerSeries.coeff k (gs : PowerSeries CohField) :=
    fun k _ => (hgs k).symm
  obtain ⟨W, -, -, hlast, hz, hP⟩ := witD_board gs hgs'
  exact ⟨⟨gs, 0, W, W⟩, ⟨gs, 0, W, W⟩, ZeroRunBoardFacts.wide (s := 1) (by omega) (by omega) hlast
    (fun b hb => hz b hb) hP (fun b hb => hz b hb)⟩

/-- **The mirror frame from the inputs of the frame.**  `cells_frame_data` applied to the
half-turned setting (`CellsSetting.rotate_mate`) gives the mirror frame `CellsFrameData` for the
half-turned mark, outer and mate.  Its first-grid inputs are those of the frame: the window
equality at the first grid of the mirror (`hZeroM`), which is also a hypothesis of the frame, and
the window equality of the frame itself, which is the first-grid input of the mirror's own mirror
(the half-turn is an involution on marks, outers and mates); the flags at a source bit one are
`noBadOneAt1_of_setting`. -/
theorem cells_frame_data_mirror {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0)
    (hwin1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width)
    (hZero : NoBadZeroAt1 χ.ω χ.D H)
    (hZeroM : NoBadZeroAt1 χ.rotate.ω χ.rotate.D (rotate H)) :
    Nonempty (CellsFrameData χ.rotate.ω (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) χ.rotate.D
      (rotate H)) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hph' : χ.rotate.ω.IsPhases (χ.ω.widthZ - t0) (χ.ω.widthZ - s0) :=
    hωn.isPhases_rotate hph0
  have hw1' : 1 ≤ χ.rotate.ω.width := by
    change 1 ≤ χ.ω.rotate.width
    rw [MarkedInner.width_rotate]; exact hw1
  have hwin' := mate_windows_mirror hset hw1 hwin1
  have hset' := hset.rotate_mate
  have hZeroMM : NoBadZeroAt1 χ.rotate.rotate.ω χ.rotate.rotate.D (rotate (rotate H)) := by
    change NoBadZeroAt1 χ.ω.rotate.rotate (rotate (rotate χ.D)) (rotate (rotate H))
    rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
    exact hZero
  exact cells_frame_data hset' hw1' hph' hwin' hZeroM (noBadOneAt1_of_setting hset' hw1' hph' hwin')
    hZeroMM (noBadOneAt1_of_setting hset'.rotate_mate (by
      change 1 ≤ χ.ω.rotate.rotate.width
      rw [MarkedInner.width_rotate, MarkedInner.width_rotate]; exact hw1)
      (hωn.rotate.isPhases_rotate hph') (mate_windows_mirror hset' hw1' hwin'))

end SkewRestorationBash
