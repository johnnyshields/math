/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTerminalNodes
import SkewRestorationBash.Exit.CellsFourFree

/-!
# A concrete instance of the terminal-block interface

The diagram `witD` is the two-row profile with row lengths `(2, 3)` and overlap `1`, of span `4`,
whose proper flags are one row at position `3` and one column at position `2`.  At the grid
`g = 1` with period `p = 1` and width `w = 2` it is free, has strict cuts at `1`, `2` and `4`, and
its window `[1, 3]` is the one-by-one board with row `w` and column `s = 1`, so its corner at
`(s, w)` is nonzero.  With the mate equal to the source and the node `X_1 = 0`, every hypothesis of
`terminal_kill_of_nodes` and of `terminal_kill_of_run_equations` is discharged
(`terminal_kill_of_nodes_witness`, `terminal_kill_of_run_equations_witness`).

The instance has `H = F` and a zero node, so it shows that the binders are jointly satisfiable, not
that a run with a nonzero node exists.  The ceiling, the corner and the cuts are the genuine
hypotheses; the energy identity and the equations at the shifts `d ≥ L` hold because `X = 0`.
-/

open scoped Matrix
namespace SkewRestorationBash
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField rowPos colPos)

noncomputable section

/-- Two rows of lengths 2 and 3 overlapping in one cell. -/
def witP : Profile 1 where
  r := ![2, 3]
  g := ![1]
  r_pos := by intro i; fin_cases i <;> simp
  g_lt_castSucc := by intro j; fin_cases j; simp
  g_lt_succ := by intro j; fin_cases j; simp

def witD : Diagram := translate (0, 0) witP.cells

theorem witD_conn : IsConnectedSkew witD := isConnectedSkew_translate _ witP.isConnectedSkew_cells

theorem witD_profile : cellProfile witD = ⟨1, witP⟩ := cellProfile_of_eq_translate rfl

theorem witP_xi0 : witP.xi 0 = 4 := by
  simp [Profile.xi, Profile.zeta, witP]

theorem witP_xi1 : witP.xi 1 = 3 := by
  simp [Profile.xi, Profile.zeta, witP]

theorem witP_zeta0 : witP.zeta 0 = 2 := by
  simp [Profile.zeta, witP]

theorem witP_zeta1 : witP.zeta 1 = 0 := by
  simp [Profile.zeta, witP]


theorem witD_rowPos (i : Fin (cellProfile witD).1) : rowPos (chartBeta witD) i = 3 := by
  have hcp := witD_profile
  unfold chartBeta
  revert i
  generalize cellProfile witD = cp at hcp ⊢
  rcases cp with ⟨k, Q⟩
  cases hcp
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  have h1 : (profileBetaDiagram witP).row (0 : Fin 1).succ = 3 := witP_xi1
  have h2 : (profileBetaDiagram witP).col (Fin.last 1) = 0 := witP_zeta1
  unfold rowPos
  rw [h1, h2]; rfl

theorem witD_colPos (i : Fin (cellProfile witD).1) : colPos (chartBeta witD) i = 2 := by
  have hcp := witD_profile
  unfold chartBeta
  revert i
  generalize cellProfile witD = cp at hcp ⊢
  rcases cp with ⟨k, Q⟩
  cases hcp
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  have h1 : (profileBetaDiagram witP).col (0 : Fin 1).castSucc = 2 := witP_zeta0
  have h2 : (profileBetaDiagram witP).col (Fin.last 1) = 0 := witP_zeta1
  unfold colPos
  rw [h1, h2]; rfl

theorem witD_top : (cellProfile witD).2.xi 0 = ((3 + 1 : ℕ) : ℤ) := by
  have hcp := witD_profile
  generalize cellProfile witD = cp at hcp ⊢
  rcases cp with ⟨k, Q⟩
  cases hcp
  simpa using witP_xi0

theorem witD_card : (cellProfile witD).1 = 1 := by
  have hcp := witD_profile
  generalize cellProfile witD = cp at hcp ⊢
  rcases cp with ⟨k, Q⟩
  cases hcp
  rfl

theorem witD_cut (L : ℕ) (hL : L ≤ 2 ∨ 4 ≤ L) : HasPhysicalSquareCutBefore witD L := by
  change HasSquareCutBefore (rowPos (chartBeta witD)) (colPos (chartBeta witD)) L
  intro i
  rw [witD_rowPos, witD_colPos]
  omega

theorem witD_placed {q t : ℕ} (h : PlacedPositiveComponent (chartBeta witD) q t) : q = 2 ∧ t = 3 := by
  obtain ⟨m, E, hE, hEn, ht, -, -, e, hr, hc⟩ := h
  have hlast : E.col (Fin.last m) = 0 := hEn
  have hm : m = 0 := by
    by_contra hne
    have h0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
      intro h; apply hne; have := congrArg Fin.val h; simpa using this.symm
    have hcard : Subsingleton (Fin (cellProfile witD).1) := by rw [witD_card]; infer_instance
    exact e.injective.ne h0 (Subtype.ext (Subsingleton.elim _ _))
  subst hm
  have hc0 := hc 0
  have hr0 := hr 0
  have hl : E.col 0 = 0 := hlast
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hEn
  rw [witD_colPos, hl] at hc0
  rw [witD_rowPos, hrow0] at hr0
  omega


theorem witD_return {q S l : ℕ} (hn : ¬ PlacedPositiveComponent (chartBeta witD) q (q + S))
    (hl : q + l ≤ 2 ∨ 4 ≤ q + l) : GridBoundaryReturn witD q S l := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta witD) q (q + S)) then
    CellSlotPrivateCut (chartBeta witD) q S l else HasPhysicalSquareCutBefore witD (q + l))
  rw [if_neg (by simpa using hn)]
  exact witD_cut _ hl

theorem witD_free : FreeAt witD 1 2 1 := by
  have h0 : ¬ PlacedPositiveComponent (chartBeta witD) 0 (0 + 3) := fun h => by
    have := (witD_placed h).1; omega
  have h1 : ¬ PlacedPositiveComponent (chartBeta witD) (0 + 1) (0 + 1 + 3) := fun h => by
    have := (witD_placed h).1; omega
  refine ⟨⟨h0, h1⟩, ?_, ?_⟩
  · exact witD_return (q := (1 - 1) * 1) (S := 1 + 2) (l := 1) h0 (Or.inl (by omega))
  · exact witD_return (q := (1 - 1) * 1 + 1) (S := 1 + 2) (l := 2 + 1) h1 (Or.inr (by omega))


theorem wit_gauge_series (a : ℕ → CohField) (h0 : a 0 = 1) :
    ∃ g : (PowerSeries CohField)ˣ, ∀ i, PowerSeries.coeff i (g : PowerSeries CohField) = a i := by
  have hu : IsUnit (PowerSeries.mk a : PowerSeries CohField) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : PowerSeries.constantCoeff (PowerSeries.mk a : PowerSeries CohField) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h0]
    rw [this]; exact isUnit_one
  exact ⟨hu.unit, fun i => by simp [PowerSeries.coeff_mk]⟩

/-- The whole cap of the witness. -/
abbrev witC := wholePhysicalCoframeCap (cellProfile witD).2 witD_top

theorem witC_zero : witC.coefficients 0 = 1 :=
  embedded_creation_coefficient_zero witC.rowEmbedding witC.colEmbedding witC.inverse
    witC.colEmbedding_ne_zero

theorem witD_creation_zero : wholeCreationCoefficients (cellProfile witD).2 witD_top 0 = 1 :=
  embedded_creation_coefficient_zero (wholeProperRows (cellProfile witD).2 witD_top)
    (wholeProperCols (cellProfile witD).2 witD_top) (wholeProperInverse (cellProfile witD).2)
    (whole_proper_cols_ne_zero (cellProfile witD).2 witD_top)


theorem witD_words (k : ℕ) (hk0 : 0 < k) (hk : k ≤ 3) :
    (Xw witD (k : ℤ) = 1 ↔ k = 3) ∧ (Yw witD (k : ℤ) = 1 ↔ k = 2) := by
  have h := cells_beta_flags_iff_words witD_conn witD_top hk0 hk
  have hr : k ∈ Set.range (rowPos (chartBeta witD)) ↔ k = 3 := by
    have hcard : Subsingleton (Fin (cellProfile witD).1) := by rw [witD_card]; infer_instance
    constructor
    · rintro ⟨j, hj⟩; rw [← hj, witD_rowPos]
    · rintro rfl; exact ⟨⟨0, by rw [witD_card]; omega⟩, witD_rowPos _⟩
  have hc : k ∈ Set.range (colPos (chartBeta witD)) ↔ k = 2 := by
    constructor
    · rintro ⟨j, hj⟩; rw [← hj, witD_colPos]
    · rintro rfl; exact ⟨⟨0, by rw [witD_card]; omega⟩, witD_colPos _⟩
  exact ⟨h.1.symm.trans hr, h.2.symm.trans hc⟩

theorem witD_board (gs : (PowerSeries CohField)ˣ)
    (hgs : ∀ k ≤ 2, witC.coefficients k = PowerSeries.coeff k (gs : PowerSeries CohField)) :
    ∃ W : OrdinaryGapBoard (physicalRawMatrix (2 + 1)),
      (∀ i : Fin (2 + 1), (i ∈ W.rows ↔ Xw witD ((1 * 1 + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ W.cols ↔ Yw witD ((1 * 1 + 0 + i.val : ℕ) : ℤ) = 1)) ∧
      headWin witD_top 1 2 1 = normalizedInverse (capSeriesGauge 2 gs) W.physicalInverse ∧
      Fin.last 2 ∈ W.rows ∧ (∀ b : Fin (2 + 1), b.val < 1 → W.physicalInverse b (Fin.last 2) = 0) ∧
      W.physicalInverse ⟨1, by omega⟩ (Fin.last 2) ≠ 0 := by
  classical
  obtain ⟨W, hW, hQ⟩ := free_window_board (n := 3) (p := 1) (w := 2) (j := 1) le_rfl (by omega)
    witD_conn witD_top (by omega) gs hgs witD_free
  have hcolsEq : ∀ i : Fin 3, i ∈ W.cols ↔ i = ⟨1, by omega⟩ := by
    intro i
    have := (witD_words (1 + i.val) (by omega) (by have := i.isLt; omega)).2
    rw [(hW i).2]
    have e : ((1 * 1 + 0 + i.val : ℕ) : ℤ) = ((1 + i.val : ℕ) : ℤ) := by push_cast; ring
    rw [e, this]
    constructor
    · intro h; exact Fin.ext (by simp; omega)
    · intro h; rw [h]; rfl
  have hrowsEq : ∀ i : Fin 3, i ∈ W.rows ↔ i = Fin.last 2 := by
    intro i
    have := (witD_words (1 + i.val) (by omega) (by have := i.isLt; omega)).1
    rw [(hW i).1]
    have e : ((1 * 1 + 0 + i.val : ℕ) : ℤ) = ((1 + i.val : ℕ) : ℤ) := by push_cast; ring
    rw [e, this]
    constructor
    · intro h; exact Fin.ext (by simp; omega)
    · intro h; rw [h]; rfl
  let c : W.cols := ⟨⟨1, by omega⟩, (hcolsEq _).mpr rfl⟩
  let r : W.rows := ⟨Fin.last 2, (hrowsEq _).mpr rfl⟩
  have hcu : ∀ c' : W.cols, c' = c := fun c' =>
    Subtype.ext ((hcolsEq c'.1).mp c'.2)
  have hne : W.inverse c r ≠ 0 := by
    intro hz
    have h := congrArg (fun M => M r r) W.raw_mul_inverse
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [Finset.sum_eq_single c (fun c' _ hn => (hn (hcu c')).elim) (by simp), hz, mul_zero] at h
    exact zero_ne_one h
  have hP : W.physicalInverse ⟨1, by omega⟩ (Fin.last 2) ≠ 0 := by
    have := gap_physInv_apply W c r
    change W.physicalInverse ⟨1, by omega⟩ (Fin.last 2) = _ at this
    rw [this]
    exact neg_ne_zero.mpr hne
  have hz : ∀ b : Fin 3, b.val < 1 → W.physicalInverse b (Fin.last 2) = 0 := by
    intro b hb
    have hb0 : b ∉ W.cols := fun h => by
      have := (hcolsEq b).mp h
      have := congrArg Fin.val this
      simp at this; omega
    exact W.output_absent hb0
  exact ⟨W, hW, hQ, r.2, hz, hP⟩

theorem witD_corner (gs : (PowerSeries CohField)ˣ)
    (hgs : ∀ k ≤ 2, witC.coefficients k = PowerSeries.coeff k (gs : PowerSeries CohField)) :
    headWin witD_top 1 2 1 ⟨1, by omega⟩ (Fin.last 2) ≠ 0 := by
  obtain ⟨W, -, hQ, -, hz, hP⟩ := witD_board gs hgs
  have hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hgs 0 (by omega), witC_zero]
  rw [hQ, norm_last_at_s gs hg0 W.physicalInverse ⟨1, by omega⟩ hz]
  exact hP

/-- **Non-vacuity of `terminal_kill_of_nodes`.**  The diagram `witD` is the two-row profile `(2, 3)`
with overlap `1` (span `4`).  For `p = 1`, `w = 2`, `L = 1`, `s = 1`, `r = 1`, `g_1 = 1`, with the mate
equal to the source and the node `X_1 = 0`, every hypothesis of `terminal_kill_of_nodes` is
discharged: free heads at the grid in the source and the mate, the strict cut at `g p + s`, the
nonzero corner of the source window at `(s, w)`, the ceiling, the energy identity and the gauge
agreement. -/
theorem terminal_kill_of_nodes_witness :
    ∀ j, 1 ≤ j → j ≤ 1 → TerminalKill 1 ((fun _ => (0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) CohField)) j) := by
  obtain ⟨gs, hgs⟩ := wit_gauge_series witC.coefficients witC_zero
  have hgs' : ∀ k ≤ 2, witC.coefficients k = PowerSeries.coeff k (gs : PowerSeries CohField) :=
    fun k _ => (hgs k).symm
  have hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgs 0, witC_zero]
  exact terminal_kill_of_nodes (F := witD) (H := witD) (n := 3) (p := 1) (w := 2) (L := 1) (s := 1)
    (r := 1) 0 (fun _ => 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    witD_conn witD_conn witD_top witD_top (fun _ _ => rfl) witD_creation_zero gs hg0 hgs' hgs'
    (fun _ => 0) rfl rfl (fun j _ _ => (sub_self _).symm) (by simp)
    (fun j _ _ => by omega) (fun j _ _ => le_rfl) (fun j _ _ => witD_free) (fun j _ _ => witD_free)
    (fun j _ _ b _ => rfl)
    (fun j _ _ => witD_cut _ (Or.inl (by omega)))
    (fun j _ _ => witD_corner gs hgs')
    (fun j _ _ k _ => ⟨rfl, rfl⟩)


/-- **Non-vacuity of `terminal_kill_of_run_equations`.**  The same instance, with the native read
whose zero table is the window board of the source at the grid, the zero node, and the zero
matrices for `K_d`, `K'_d`: the entering, exit, interior-edge and same-index equations, the corner
entries, the source window `= N.zeroModel` and the words of the source on the board all hold, and
the conclusion is the theorem's. -/
theorem terminal_kill_of_run_equations_witness :
    ∀ j, 1 ≤ j → j ≤ 1 →
      TerminalKill 1 ((fun _ => (0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) CohField)) j) := by
  obtain ⟨gs, hgs⟩ := wit_gauge_series witC.coefficients witC_zero
  have hgs' : ∀ k ≤ 2, witC.coefficients k = PowerSeries.coeff k (gs : PowerSeries CohField) :=
    fun k _ => (hgs k).symm
  have hg0 : PowerSeries.constantCoeff (gs : PowerSeries CohField) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgs 0, witC_zero]
  obtain ⟨W, hW, hQ, hlast, hz, hP⟩ := witD_board gs hgs'
  let N : H8NativeRead 2 := ⟨gs, 0, W, W⟩
  have hriccati : ∀ (K K' T : Matrix (Fin (2 + 1)) (Fin (2 + 1)) CohField),
      pairedRiccati K K' T 0 0 = 0 := by
    intro K K' T; unfold pairedRiccati; simp
  exact terminal_kill_of_run_equations (F := witD) (H := witD) (n := 3) (p := 1) (w := 2) (L := 1)
    (s := 1) (r := 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    witD_conn witD_conn witD_top witD_top (fun _ _ => rfl) witD_creation_zero N hlast
    (fun b hb => hz b hb) hP hg0 hgs' hgs'
    (fun _ => 0) rfl rfl (fun j _ _ => (sub_self _).symm)
    (fun d _ _ _ _ => by simp) (fun d _ _ _ _ => by simp)
    (fun d _ _ j h1 h2 => by omega) (fun d _ _ j _ => hriccati _ _ _)
    (fun j _ => rfl)
    (fun j _ _ => by omega) (fun j _ _ => le_rfl) (fun j _ _ => witD_free) (fun j _ _ => witD_free)
    (fun j _ _ => hQ) (fun j _ _ i => hW i)

end
end SkewRestorationBash
