/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsOccupiedWindow
import SkewRestorationClock.CentralPlacedGeometry
import SkewRestorationClock.Exit.CellsCentralWords
import SkewRestorationClock.PureCellSynchronization

/-!
# A placed block of the mate is an actual child with the same words

`central_actual_component_of_full_placement` turns a placed block of the mate's proper beta
diagram, with square cuts on both sides, into an actual interior component of the mate with the
same profile.  The words of the mate on the block are the block's flag sets, and those of the
component are the flag sets of its own beta diagram, which is the block.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

theorem cells_placed_component {H : Diagram} (hH : IsConnectedSkew H) {c S : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), span Y = S ∧
      minContent Y - minContent H = (c : ℤ) := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  obtain ⟨Y, hY, -, hspan, -, hmin⟩ := central_actual_component_of_full_placement hH E he en rfl
    h1 h2 e hr hc
  exact ⟨Y, hY, hspan, hmin⟩

/-- The flags of the mate on a placed block are the block's flags. -/
theorem cells_placed_flags {H : Diagram} {c m : ℕ}
    (E : SkewCofactorIndependence.BetaDiagram (m + 1))
    (h1 : HasSquareCutBefore (rowPos (chartBeta H)) (colPos (chartBeta H)) c)
    (h2 : HasSquareCutBefore (rowPos (chartBeta H)) (colPos (chartBeta H))
      (c + SkewCoframeRigidity.Coframe.span E + 1))
    (e : Fin (m + 1) ≃ {j : Fin (cellProfile H).1 //
      c ≤ colPos (chartBeta H) j ∧ colPos (chartBeta H) j ≤ c + SkewCoframeRigidity.Coframe.span E})
    (hr : ∀ i, (rowPos (chartBeta H) (e i).val : ℤ) = c + E.row i)
    (hc : ∀ i, (colPos (chartBeta H) (e i).val : ℤ) = c + E.col i) :
    ∀ k : ℕ, k ≤ SkewCoframeRigidity.Coframe.span E →
      ((c + k ∈ Set.range (rowPos (chartBeta H))) ↔ ∃ i, E.row i = (k : ℤ)) ∧
      ((c + k ∈ Set.range (colPos (chartBeta H))) ↔ ∃ i, E.col i = (k : ℤ)) := by
  intro k hk
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨j, hj⟩
    have hcj : c ≤ colPos (chartBeta H) j := by
      by_contra hlt
      have := (h1 j).mpr (by omega)
      omega
    have hcj' : colPos (chartBeta H) j ≤ c + SkewCoframeRigidity.Coframe.span E := by
      by_contra hlt
      have := (h2 j).mp (by omega)
      omega
    obtain ⟨i, hi⟩ : ∃ i, (e i).val = j := ⟨e.symm ⟨j, hcj, hcj'⟩, by simp⟩
    refine ⟨i, ?_⟩
    have := hr i
    rw [hi, hj] at this
    omega
  · rintro ⟨i, hi⟩
    refine ⟨(e i).val, ?_⟩
    have := hr i
    omega
  · rintro ⟨j, hj⟩
    have hcj : c ≤ colPos (chartBeta H) j := by omega
    have hcj' : colPos (chartBeta H) j ≤ c + SkewCoframeRigidity.Coframe.span E := by omega
    obtain ⟨i, hi⟩ : ∃ i, (e i).val = j := ⟨e.symm ⟨j, hcj, hcj'⟩, by simp⟩
    refine ⟨i, ?_⟩
    have := hc i
    rw [hi, hj] at this
    omega
  · rintro ⟨i, hi⟩
    refine ⟨(e i).val, ?_⟩
    have := hc i
    omega

theorem cells_beta_row_range {m : ℕ} (E : SkewCofactorIndependence.BetaDiagram (m + 1))
    (en : SkewCoframeRigidity.IsNorm E) {k : ℕ} (hk0 : 0 < k)
    (hk : k < SkewCoframeRigidity.Coframe.span E) :
    (k ∈ Set.range (rowPos E)) ↔ ∃ i, E.row i = (k : ℤ) := by
  have hl : E.col (Fin.last m) = 0 := en
  have h0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.succ, ?_⟩
    have := SkewCoframeRigidity.Coframe.rowPos_cast E i
    omega
  · rintro ⟨i, hi⟩
    obtain ⟨i', rfl⟩ : ∃ i' : Fin m, i = i'.succ := by
      refine Fin.cases ?_ (fun i' _ => ⟨i', rfl⟩) i hi
      intro h
      omega
    refine ⟨i', ?_⟩
    have := SkewCoframeRigidity.Coframe.rowPos_cast E i'
    omega

theorem cells_beta_col_range {m : ℕ} (E : SkewCofactorIndependence.BetaDiagram (m + 1))
    (en : SkewCoframeRigidity.IsNorm E) {k : ℕ} (hk0 : 0 < k) :
    (k ∈ Set.range (colPos E)) ↔ ∃ i, E.col i = (k : ℤ) := by
  have hl : E.col (Fin.last m) = 0 := en
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.castSucc, ?_⟩
    have := SkewCoframeRigidity.Coframe.colPos_cast E i
    omega
  · rintro ⟨i, hi⟩
    obtain ⟨i', rfl⟩ : ∃ i' : Fin m, i = i'.castSucc := by
      refine Fin.lastCases ?_ (fun i' _ => ⟨i', rfl⟩) i hi
      intro h
      omega
    refine ⟨i', ?_⟩
    have := SkewCoframeRigidity.Coframe.colPos_cast E i'
    omega

/-- A placed block of the mate is an actual interior component, and the mate's words on the
block are the component's words. -/
theorem cells_placed_words {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1) {c S : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), span Y = S ∧
      ∀ k : ℕ, 0 < k → k < S →
        Xw H ((c + k : ℕ) : ℤ) = Xw Y (k : ℤ) ∧ Yw H ((c + k : ℕ) : ℤ) = Yw Y (k : ℤ) := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  have hfl := cells_placed_flags E h1 (by simpa [Nat.add_assoc] using h2) e hr hc
  obtain ⟨Y, hY, hprof, hspanY, -, -⟩ := central_actual_component_of_full_placement hH E he en
    rfl h1 h2 e hr hc
  refine ⟨Y, hY, hspanY, ?_⟩
  intro k hk0 hkS
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have hSn : c + SkewCoframeRigidity.Coframe.span E ≤ n := by
    have h0 := hr 0
    have h3 := SkewCoframeRigidity.Coframe.rowPos_lt_span (chartBeta H) (e 0).val
    rw [hspB, hspan] at h3
    omega
  have hHT := cells_top_of_span hH hspan
  have bH := cells_beta_flags_iff_words hH hHT (k := c + k) (by omega) (by omega)
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hYtop : span Y = (span Y - 1) + 1 := by
    have := span_pos hy; omega
  have hTopY := cells_top_of_span hy hYtop
  have bY := cells_beta_flags_iff_words hy hTopY (k := k) hk0 (by omega)
  have rR : Set.range (rowPos (chartBeta Y)) = Set.range (rowPos E) := by
    unfold chartBeta; rw [hprof]
    show Set.range (rowPos (profileBetaDiagram (connectedBetaProfile E en he))) = _
    rw [placed_profile_beta_eq E en he]
  have rC : Set.range (colPos (chartBeta Y)) = Set.range (colPos E) := by
    unfold chartBeta; rw [hprof]
    show Set.range (colPos (profileBetaDiagram (connectedBetaProfile E en he))) = _
    rw [placed_profile_beta_eq E en he]
  have hfk := hfl k hkS.le
  have eR := cells_beta_row_range E en hk0 hkS
  have eC := cells_beta_col_range E en hk0
  have hspH : c + k ≤ span H := by omega
  have hspY : k ≤ span Y := by omega
  have bit (D : Diagram) (hD : IsConnectedSkew D) {m : ℕ} (hm : m ≤ span D) :
      (Xw D (m : ℤ) = 0 ∨ Xw D (m : ℤ) = 1) ∧ (Yw D (m : ℤ) = 0 ∨ Yw D (m : ℤ) = 1) :=
    ⟨Xw_bit hD (by positivity) (by exact_mod_cast hm), Yw_bit hD (by positivity) (by exact_mod_cast hm)⟩
  refine ⟨cells_bit_eq_of_iff (bit H hH hspH).1 (bit Y hy hspY).1 ?_,
    cells_bit_eq_of_iff (bit H hH hspH).2 (bit Y hy hspY).2 ?_⟩
  · rw [← bH.1, ← bY.1, rR]
    exact hfk.1.trans eR.symm
  · rw [← bH.2, ← bY.2, rC]
    exact hfk.2.trans eC.symm

/-- A placed block of the mate of span period plus width is an actual child: the mate's words
on it are those of an interior component carrying the source's whole. -/
theorem cellsPlacedIsChild : ∀ n, CellsPlacedIsChild n := by
  intro n F H χ hset ω hω c hc
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id hset
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  obtain ⟨Y, hY, hspanY, hwords⟩ := cells_placed_words hH hspan hc
  have hωp : ω.period = χ.ω.period := hω.2.1
  have hωw : ω.width = χ.ω.width := hω.2.2.1
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hp : ω.period.toNat = χ.ω.period.toNat := by rw [hωp]
  have hYp : χ.ω.period.toNat ≤ span Y := by
    rw [hspanY, hp]; omega
  have hYs : cellSchur Y = cellSchur χ.ω.E :=
    (pure_cell_high_whole_iff hω0 hD hD2 hk.2 hH hwhole hY).mp hYp
  exact ⟨Y, hY, hYs, hwords⟩

/-- At the last position of a placed block the mate has the row flag and no column flag. -/
theorem cells_placed_top {H : Diagram} (hH : IsConnectedSkew H) {n : ℕ}
    (hspan : span H = n + 1) {c S : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) c (c + S)) :
    Xw H ((c + S : ℕ) : ℤ) = 1 ∧ Yw H ((c + S : ℕ) : ℤ) = 0 := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  have hfl := cells_placed_flags E h1 (by simpa [Nat.add_assoc] using h2) e hr hc
    (SkewCoframeRigidity.Coframe.span E) le_rfl
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have hSn : c + SkewCoframeRigidity.Coframe.span E ≤ n := by
    have h0 := hr 0
    have h3 := SkewCoframeRigidity.Coframe.rowPos_lt_span (chartBeta H) (e 0).val
    rw [hspB, hspan] at h3
    omega
  have hHT := cells_top_of_span hH hspan
  have hpos : 0 < SkewCoframeRigidity.Coframe.span E := by
    have h5 := E.row_nonempty 0
    have h6 : E.col (Fin.last m) ≤ E.col 0 := E.col_strictAnti.antitone (Fin.zero_le _)
    omega
  have bH := cells_beta_flags_iff_words hH hHT (k := c + SkewCoframeRigidity.Coframe.span E)
    (by omega) hSn
  have hspH : c + SkewCoframeRigidity.Coframe.span E ≤ span H := by omega
  constructor
  · have hx : (∃ i, E.row i = ((SkewCoframeRigidity.Coframe.span E : ℕ) : ℤ)) := ⟨0, hrow0⟩
    have := bH.1.mp (hfl.1.mpr hx)
    exact this
  · have hno : ¬ ∃ i, E.col i = ((SkewCoframeRigidity.Coframe.span E : ℕ) : ℤ) := by
      rintro ⟨i, hi⟩
      have h5 := E.row_nonempty i
      have h6 : E.row i ≤ E.row 0 := E.row_strictAnti.antitone (Fin.zero_le _)
      omega
    have hb := Yw_bit hH (k := ((c + SkewCoframeRigidity.Coframe.span E : ℕ) : ℤ))
      (by positivity) (by exact_mod_cast hspH)
    rcases hb with h | h
    · exact h
    · exact absurd (hfl.2.mp (bH.2.mpr h)) hno

theorem cellsWindowTop : ∀ n, CellsWindowTop n := by
  intro n F H χ hset ω hω c hc
  obtain ⟨hχ, hH, hs, hn, hk⟩ := id hset
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  obtain ⟨hωl, hωp, hωw, Y', hY', hY's, hωE⟩ := id hω
  have hspan : span H = (span H - 1) + 1 := by
    have := span_pos hH; omega
  have htop := cells_placed_top hH hspan hc
  have hy' := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY'
  have hspY : (span Y' : ℤ) = χ.ω.period + χ.ω.widthZ := by
    rw [span_eq_of_cellSchur_eq hy' hω0.1.1 hY's]
    exact hω0.1.span_eq
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg hω0.period_pos.le
  have hpω : ω.period.toNat = χ.ω.period.toNat := by rw [hωp]
  have hSY : ω.period.toNat + ω.width = span Y' := by
    have : ((ω.period.toNat + ω.width : ℕ) : ℤ) = span Y' := by
      rw [hspY]; push_cast; rw [hpω, hpZ, hωw]; rfl
    exact_mod_cast this
  rw [hωE, hSY]
  rw [hSY] at htop
  exact ⟨htop.1.trans (Xw_span (span_pos hy')).symm, htop.2.trans (Yw_span (span_pos hy')).symm⟩

/-- The head words at the grids of a high child hold, under the joint package alone. -/
theorem cellsHeadsOccupied : ∀ n, CellsHeadsOccupied n := fun n =>
  cellsHeadsOccupied_of_window (cellsWindowWords_of_child (cellsPlacedIsChild n)) (cellsWindowTop n)

/-- The pure-cell chart obligation from the free-grid head words and the interior seam words
at positive width. -/
theorem topologyChartExitAt_cells_of_free_heads {n : ℕ} (hJ : JointPackage n)
    (hF : CellsHeadsFree n) (hS : CellsSeamsInteriorPos n) :
    TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_positive_width hJ
    (cellsHeadsInteriorPos_of_split hF (cellsHeadsOccupied n)) hS

end SkewRestorationClock
