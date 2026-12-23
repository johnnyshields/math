/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBadRuns
import SkewRestorationBash.Exit.CellsWindowRecognition
import SkewRestorationBash.Exit.CellsRunWords
import SkewRestorationBash.Exit.CellsRunEdges
import SkewRestorationBash.Exit.CellsCorners
import SkewRestorationBash.Exit.CellsFreeRegular
import SkewRestorationBash.Exit.CellsSourceConst

/-!
# The no-bad-grid statement from the maximal bad runs

`NoBadGrids` is the type of the field `CellsFrameNative.noBad`: at a grid free in the source, its
half-turn, the mate and its half-turn, the mate's head window is the source's.  A grid where this
fails is bad (`IsBadGrid`), and every bad grid lies in a maximal run of bad grids
(`exists_maximal_run`).  `noBad_of_maximal_runs` reduces the statement to the run theorem: no
maximal run of bad grids exists.

The run theorem splits by the two grids that bound a maximal run, neither of which is bad.

* Both bounding grids are free in the four reads (hence carry equal windows), at positions at least
  `1`, and the source windows are constant on the closed run (`bad_run_false_of_free_ends`, from
  `cells_run_eq`).  `noBadGrids_of_free_ends` closes the statement from this case and the
  hypothesis `hrest` for every other maximal run.
* Otherwise a bounding grid is an ending or a start of a high child, or the run touches the first
  or last grid.  The exterior values of the run are zero by definition (`RunDiff`), the bounding
  grids enter only through the entering and exit equations, and `RunIngredients` lists the five
  equations of the run.  `bad_run_false_of_ingredients` shows that no run satisfies them.
  `runIngredients_of_free_nodes` derives the interior adjacent equations, the same-index equations
  and the corners from freeness of the nodes and the first-grid and grid-`0` facts, leaving the
  entering and exit equations as the hypotheses `hent` and `hexit`
  (`bad_run_false_of_free_nodes`).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Reduction

variable {F H : Diagram} {n : ℕ}

/-- The four reads of the setting are free at the grid `g`. -/
def FourFreeAt (F H : Diagram) (p w g : ℕ) : Prop :=
  FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g

theorem isBadGrid_iff {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p w g : ℕ} :
    IsBadGrid hFT hHT p w g ↔
      FourFreeAt F H p w g ∧ headWin hHT p w g ≠ headWin hFT p w g :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩⟩

/-- A bad grid in the range `1 ≤ g < M` of the grids of the chart. -/
def BadRange (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w M g : ℕ) : Prop :=
  1 ≤ g ∧ g < M ∧ IsBadGrid hFT hHT p w g

/-- **A not-bad grid free in the four reads has equal windows.** -/
theorem headWin_eq_of_not_bad {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p w g : ℕ}
    (hfour : FourFreeAt F H p w g) (hnb : ¬ IsBadGrid hFT hHT p w g) :
    headWin hHT p w g = headWin hFT p w g := by
  by_contra hne
  exact hnb (isBadGrid_iff.mpr ⟨hfour, hne⟩)

/-- **The run theorem reduces the grid statement.**  If no maximal run of bad grids exists, the
mate's head window is the source's at every grid in `[1, M)` free in the four reads.  A maximal run
is the grids `b < g < e` (`2 ≤ e - b`), all bad, with `b` and `e` not bad in the range `[1, M)`;
`b = 0` and `e = M` are allowed. -/
theorem noBad_of_maximal_runs
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p w M : ℕ}
    (hrun : ∀ b e : ℕ, b + 2 ≤ e → e ≤ M →
      (∀ g, b < g → g < e → IsBadGrid hFT hHT p w g) →
      ¬ BadRange hFT hHT p w M b → ¬ BadRange hFT hHT p w M e → False)
    {g : ℕ} (hg1 : 1 ≤ g) (hgM : g < M) (hfour : FourFreeAt F H p w g) :
    headWin hHT p w g = headWin hFT p w g := by
  by_contra hne
  have hbad : BadRange hFT hHT p w M g := ⟨hg1, hgM, isBadGrid_iff.mpr ⟨hfour, hne⟩⟩
  obtain ⟨ℓ, r, hℓg, hgr, hall, hnbℓ, hnbr⟩ := exists_maximal_run (BadRange hFT hHT p w M)
    (fun g hg => hg.1) M (fun g hg => hg.2.1) hbad
  have hbℓ := hall ℓ le_rfl (hℓg.trans hgr)
  have hbr := hall r (hℓg.trans hgr) le_rfl
  refine hrun (ℓ - 1) (r + 1) (by have := hbℓ.1; omega) (by have := hbr.2.1; omega)
    (fun g' h1 h2 => (hall g' (by have := hbℓ.1; omega) (by omega)).2.2) hnbℓ hnbr

end Reduction

section FreeEnds

variable {F H : Diagram} {n : ℕ}

/-- **A maximal bad run whose bounding grids are free in the four reads does not exist.**  The run
is the grids `b < g < b + L`; the bounding grids `b ≥ 1` and `b + L` are free in the four reads
and not bad, the first grid is free in the four reads, and the source windows are constant on
`[b, b + L]`.
`cells_run_eq` then gives equal windows throughout, contradicting the badness of the grid
`b + 1`. -/
theorem bad_run_false_of_free_ends
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p w b L : ℕ}
    (hp : 0 < p) (hb : 1 ≤ b) (hL : 2 ≤ L)
    (hsz : (b + L) * p + 0 + (w + 1) ≤ n + 1)
    (hbad : ∀ g, b < g → g < b + L → IsBadGrid hFT hHT p w g)
    (h1free : FourFreeAt F H p w 1)
    (hfb : FourFreeAt F H p w b) (hfe : FourFreeAt F H p w (b + L))
    (hnb : ¬ IsBadGrid hFT hHT p w b) (hne : ¬ IsBadGrid hFT hHT p w (b + L))
    (hconstF : ∀ i ≤ L, headWin hFT p w (b + i) = headWin hFT p w b)
    (hconstFr : ∀ i ≤ L, headWin hFrT p w (b + i) = headWin hFrT p w b)
    (g : (PowerSeries CohField)ˣ)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (g : PowerSeries CohField)) : False := by
  have hfree : ∀ g', (g' = 1 ∨ (b ≤ g' ∧ g' ≤ b + L)) → FourFreeAt F H p w g' := by
    intro g' hg'
    rcases hg' with rfl | ⟨h1, h2⟩
    · exact h1free
    · by_cases hlo : g' = b
      · subst hlo; exact hfb
      · by_cases hhi : g' = b + L
        · subst hhi; exact hfe
        · exact (isBadGrid_iff.mp (hbad g' (by omega) (by omega))).1
  have hrun := cells_run_eq hF hH hwhole hFT hFrT hHT hHrT hp hb hsz hfree hconstF hconstFr
    (headWin_eq_of_not_bad hfb hnb) (headWin_eq_of_not_bad hfe hne) g gH gF 1 (by omega)
  exact (isBadGrid_iff.mp (hbad (b + 1) (by omega) (by omega))).2 hrun.1

end FreeEnds


section Frame

/-- The top of the half-turn of a connected diagram is that of the diagram. -/
theorem rotate_top {D : Diagram} {n : ℕ} (hD : IsConnectedSkew D)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    (cellProfile (rotate D)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
  have h1 : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hT
  have h2 := SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hD)
  rw [← h2, span_rotate]
  exact h1

/-- **Every grid of the chart carries a head window.**  A grid `g < span C` of the source
`η.compose C` of top `n + 1` has its window `g p + [0, w]` inside `[0, n]`. -/
theorem grid_fit {η : MarkedInner} (hη : η.IsLegal) {C : Diagram} (hC : IsConnectedSkew C) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∀ g', g' < span C → g' * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 := by
  have hF := hη.isConnectedSkew_compose hC
  have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hC hη
    rw [← hpc] at h
    exact_mod_cast h
  have hSn : span (η.compose C) = n + 1 := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hF).trans hFT
    exact_mod_cast this
  intro g' hg'
  have h1 : (g' + 1) * η.period.toNat ≤ span C * η.period.toNat :=
    Nat.mul_le_mul_right _ hg'
  have h2 : (g' + 1) * η.period.toNat = g' * η.period.toNat + η.period.toNat := by
    rw [Nat.succ_mul]
  omega

/-- **The statement of `CellsFrameNative.noBad`.**  At a grid free in the four reads, the mate's
head window is the source's. -/
def NoBadGrids (η : MarkedInner) (C H : Diagram) : Prop :=
  ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g

/-- The free-ended case of a maximal run `b < g < e`: the bounding grids are positive and in range,
the four reads are free at the first grid and at both bounding grids, and the source windows are
constant on `[b, e]` in both directions. -/
def FreeEndedRun {F H : Diagram} {n : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w M b e : ℕ) : Prop :=
  1 ≤ b ∧ e < M ∧ FourFreeAt F H p w 1 ∧ FourFreeAt F H p w b ∧ FourFreeAt F H p w e ∧
    (∀ i ≤ e - b, headWin hFT p w (b + i) = headWin hFT p w b) ∧
    (∀ i ≤ e - b, headWin hFrT p w (b + i) = headWin hFrT p w b)

/-- **The grid statement from the maximal runs, free-ended runs proved.**  A maximal bad run with
free-ended data (`FreeEndedRun`) does not exist (`bad_run_false_of_free_ends`); the hypothesis
`hrest` is the run theorem for every other maximal bad run, whose bounding grid is occupied by an
end or a start of a high child or lies at the first or last grid.  The whole gauges of the mate and
the source agree through the width with that of the native read `N`. -/
theorem noBadGrids_of_free_ends {η : MarkedInner} (hη : η.IsLegal)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (N : H8NativeRead η.width)
    (gaugeH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gaugeF : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hrest : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ), b + 2 ≤ e → e ≤ span C →
      (∀ g, b < g → g < e →
        IsBadGrid hFT hHT η.period.toNat η.width g) →
      ¬ BadRange hFT hHT η.period.toNat η.width (span C) b →
      ¬ BadRange hFT hHT η.period.toNat η.width (span C) e →
      ¬ FreeEndedRun (H := H) hFT (rotate_top (hη.isConnectedSkew_compose hC) hFT)
        η.period.toNat η.width (span C) b e → False) :
    NoBadGrids η C H := by
  classical
  intro n g hFT hHT hg1 hgC hfF hfFr hfH hfHr
  have hF := hη.isConnectedSkew_compose hC
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hfit := grid_fit hη hC hFT
  refine noBad_of_maximal_runs (p := η.period.toNat) (w := η.width) (M := span C) hFT hHT
    (fun b e hbe heM hbad hnb hne => ?_) hg1 hgC ⟨hfH, hfHr, hfF, hfFr⟩
  by_cases hcase : FreeEndedRun (H := H) hFT hFrT η.period.toNat η.width (span C) b e
  · obtain ⟨hb1, heM', h1free, hfb, hfe, hcF, hcFr⟩ := hcase
    obtain ⟨L, rfl⟩ : ∃ L, e = b + L := ⟨e - b, by omega⟩
    refine bad_run_false_of_free_ends hF hH hwhole hFT hFrT hHT hHrT hp0 hb1 (by omega)
      (hfit (b + L) heM') hbad h1free hfb hfe (fun h => hnb ⟨hb1, by omega, h⟩)
      (fun h => hne ⟨by omega, heM', h⟩) (fun i hi => hcF i (by omega))
      (fun i hi => hcFr i (by omega)) N.gauge (gaugeH hHT) (gaugeF hFT)
  · exact hrest hFT hHT b e hbe heM hbad hnb hne hcase

end Frame

section Ingredients

variable {w : ℕ}

/-- The nodes of the run `b < g ≤ b + R`, indexed from `1`, with the exterior values `0` and `R + 1`
set to zero: `X j` is the difference of the mate's and the source's head window at the grid `b + j`
for `1 ≤ j ≤ R`. -/
noncomputable def RunDiff {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w b R : ℕ) :
    ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  fun j => if 1 ≤ j ∧ j ≤ R then headWin hHT p w (b + j) - headWin hFT p w (b + j) else 0

/-- **The equations of a run.**  For the nodes `X 1, ..., X R` with zero exterior values: the full
matrix entering equation `X_1 K_d = 0` and exit equation `K'_d X_R = 0` (under the ceiling `d`), the
interior adjacent equations, the same-index equations, and the vanishing corners. -/
def RunIngredients (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (R : ℕ)
    (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) : Prop :=
  (∀ d < w, (∀ j ≤ R + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ R → X 1 * Kd d = 0) ∧
  (∀ d < w, (∀ j ≤ R + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ R → K'd d * X R = 0) ∧
  (∀ d < w, ∀ j, 1 ≤ j → j < R → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0) ∧
  (∀ d < w, ∀ j ≤ R, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0) ∧
  (∀ j ≤ R + 1, X j 0 (Fin.last w) = 0)

/-- **A maximal bad run with its equations does not exist.**  The run is the grids `b < g ≤ b + R`,
all bad.  The exterior values of `RunDiff` are zero by definition, so the bounding grids enter only
through the entering and exit equations of `RunIngredients`.  The equations give no entry on or
above the diagonal of any node (`run_upper_zero_of_ingredients`), so every node has the source's
window (`node_words_eq_of_upper`), contradicting badness. -/
theorem bad_run_false_of_ingredients {F H : Diagram} {n p b R : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hR : 1 ≤ R)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hbad : ∀ g, b < g → g ≤ b + R → IsBadGrid hFT hHT p w g)
    (gs : (PowerSeries CohField)ˣ)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (gs : PowerSeries CohField))
    (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hing : RunIngredients (RunDiff hFT hHT p w b R) R ρ Kd K'd) : False := by
  obtain ⟨hent, hexit, hint, hsame, hcorner⟩ := hing
  have h0 : RunDiff hFT hHT p w b R 0 = 0 := by simp [RunDiff]
  have hr : RunDiff hFT hHT p w b R (R + 1) = 0 := by simp [RunDiff]
  have hup := run_upper_zero_of_ingredients (RunDiff hFT hHT p w b R) R ρ Kd K'd h0 hr hent hexit
    hint hsame hcorner 1 (by omega)
  have hnode : RunDiff hFT hHT p w b R 1 =
      headWin hHT p w (b + 1) - headWin hFT p w (b + 1) := by simp [RunDiff]; omega
  obtain ⟨hfH, -, hfF, -⟩ := (isBadGrid_iff.mp (hbad (b + 1) (by omega) (by omega))).1
  obtain ⟨heq, -⟩ := node_words_eq_of_upper hF hH hFT hHT hp (by omega : 1 ≤ b + 1)
    (hfit (b + 1) (by omega) (by omega)) hfH hfF gs gH gF (fun x y hxy => by
      rw [← hnode]; exact hup x y (by exact_mod_cast hxy))
  exact (isBadGrid_iff.mp (hbad (b + 1) (by omega) (by omega))).2 heq

end Ingredients

section FreeNodes

variable {w : ℕ}

/-- The defect-row scalar of the shift `d`, zero beyond the range. -/
noncomputable def runRho (ρ : Fin (w + 1) → CohField) (d : ℕ) : CohField :=
  if hd : d < w + 1 then ρ ⟨d, hd⟩ else 0

/-- The entering matrix `K_d = T' D_0 + Ω` of the shift `d`, with `T' = T_d - ρ_d T_w`,
`D_0 = N.zeroModel - O.zeroModel` and `Ω = M_{D_0 t_d}`. -/
noncomputable def runK (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) (d : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if hd : d < w + 1 then
    (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
        (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)
  else 0

/-- The exit matrix `K'_d = D_0 T' - Ω` of the shift `d`. -/
noncomputable def runK' (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) (d : ℕ) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  if hd : d < w + 1 then
    (N.zeroModel - O.zeroModel) *
        (ordinaryStrideShift CohField (w + 1) d -
          ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
      connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)
  else 0

end FreeNodes

section FreeNodeEquations

variable {F H : Diagram} {n : ℕ} {w : ℕ}

theorem runDiff_apply {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p b R j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ R) :
    RunDiff hFT hHT p w b R j = headWin hHT p w (b + j) - headWin hFT p w (b + j) := by
  simp [RunDiff, h1, h2]

theorem runDiff_apply_zero {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p b R : ℕ} :
    RunDiff hFT hHT p w b R 0 = 0 := by
  simp [RunDiff]

theorem runDiff_apply_succ {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p b R : ℕ} :
    RunDiff hFT hHT p w b R (R + 1) = 0 := by
  simp [RunDiff]

/-- **The interior adjacent equations of a run of free nodes.**  Every node of the run
`b < g ≤ b + R` is free in the four reads, with the source windows the native zero models; the first
grid is free in the four reads, and the first-grid defect decays on every tangent. -/
theorem run_hint_of_free_nodes {p b R S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g) (h1free : FourFreeAt F H p w 1)
    (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hXK : ∀ g, b < g → g ≤ b + R → ∀ i j,
      (headWin hHT p w g - headWin hFT p w g) i j ∈ centralOtherRaws S)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel)
    (hcal : ∀ (d : ℕ) (hd : d < w + 1), ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ (d : ℕ) (hd : d < w + 1),
      ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1) :
    ∀ d < w, ∀ j, 1 ≤ j → j < R → pairedRiccati (runK N O ρ d) (runK' N O ρ d)
      (ordinaryStrideShift CohField (w + 1) d -
        runRho ρ d • ordinaryStrideShift CohField (w + 1) w)
      (RunDiff hFT hHT p w b R (j + 1)) (RunDiff hFT hHT p w b R j) = 0 := by
  intro d hdw j hj1 hjR
  have hd : d < w + 1 := by omega
  rw [runDiff_apply (by omega) (by omega), runDiff_apply hj1 hjR.le]
  simp only [runK, runK', runRho, hd, ↓reduceDIte]
  have hcuts : ∀ D : Diagram, FreeAt D p w 1 → FreeAt D p w (b + j) → FreeAt D p w (1 + (b + j)) →
      ∀ c ∈ ({1 * p, (b + j) * p, (1 + (b + j)) * p + w + 1} : Finset ℕ),
        HasPhysicalSquareCutBefore D c := by
    intro D h1 h2 h3
    refine freeAt_cutSet (s := 1) (t := b + j) le_rfl (by omega) fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have f1 := hnode (b + j) (by omega) (by omega)
  have f2 := hnode (b + (j + 1)) (by omega) (by omega)
  have e : 1 + (b + j) = b + (j + 1) := by omega
  rw [← e] at f2
  exact run_edge_riccati (ℓ := b) (S := S) hF hH hwhole hFT hFrT hHT hHrT hp
    (by simpa using hfit 1 le_rfl (by omega)) d hd N O ρ (hρK _) hD0K (hcal d hd) (hΔ d hd) j
    (hfit (b + j) (by omega) (by omega)) (by rw [← e]; exact hfit _ (by omega) (by omega))
    (hcuts H h1free.1 f1.1 f2.1) (hcuts (rotate H) h1free.2.1 f1.2.1 f2.2.1)
    (hcuts F h1free.2.2.1 f1.2.2.1 f2.2.2.1) (hcuts (rotate F) h1free.2.2.2 f1.2.2.2 f2.2.2.2)
    (by rw [← e]; exact hXK _ (by omega) (by omega)) (hXK _ (by omega) (by omega))
    (hzF _ (by omega) (by omega)) (hzFr _ (by omega) (by omega))
    (by rw [← e]; exact hzF _ (by omega) (by omega))
    (by rw [← e]; exact hzFr _ (by omega) (by omega))


/-- **The same-index equations of a run of free nodes.**  The windows at the grid `0` of the mate
agree with those of the source in both directions, and the source windows at the first node satisfy
the native contact identity. -/
theorem run_hsame_of_free_nodes {p b R : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hR : 1 ≤ R)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g)
    (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hnc : NativeContactAt hFT hFrT p w (b + 1)) :
    ∀ d < w, ∀ j ≤ R, pairedRiccati (runK N O ρ d) (runK' N O ρ d)
      (ordinaryStrideShift CohField (w + 1) d -
        runRho ρ d • ordinaryStrideShift CohField (w + 1) w)
      (RunDiff hFT hHT p w b R (j + 1)) (RunDiff hFT hHT p w b R (j + 1)) = 0 := by
  intro d hdw j hj
  have hd : d < w + 1 := by omega
  by_cases hjR : j = R
  · subst hjR
    rw [runDiff_apply_succ]
    simp [pairedRiccati]
  have hj' : j < R := lt_of_le_of_ne hj hjR
  rw [runDiff_apply (by omega) (by omega)]
  simp only [runK, runK', runRho, hd, ↓reduceDIte]
  have hmul : 1 ≤ (b + 1) * p := Nat.mul_pos (by omega) hp
  have hfit1 := hfit (b + 1) (by omega) (by omega)
  have hn : 0 < n := by omega
  have hs0 : 0 * p + 0 + (w + 1) ≤ n + 1 := by simp; omega
  have f := hnode (b + (j + 1)) (by omega) (by omega)
  have cuts : ∀ D : Diagram, FreeAt D p w (b + (j + 1)) →
      ∀ c ∈ ({(b + (j + 1)) * p, (b + (j + 1)) * p + 0 + w + 1} : Finset ℕ),
        HasPhysicalSquareCutBefore D c := by
    intro D hD c hc
    obtain ⟨c1, c2⟩ := freeAt_cuts (by omega) hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact c1
    · simpa only [Nat.add_zero] using c2
  exact run_same_riccati (s := b + 1) hn hF hH hwhole hFT hFrT hHT hHrT hs0
    (hfit _ (by omega) (by omega)) (cuts H f.1) (cuts (rotate H) f.2.1) (cuts F f.2.2.1)
    (cuts (rotate F) f.2.2.2) hL0 hR0 hnc d hd N O ρ (hzF _ (by omega) (by omega))
    (hzFr _ (by omega) (by omega)) (hzF _ (by omega) (by omega)) (hzFr _ (by omega) (by omega))

/-- **The corners of a run of free nodes vanish.**  The source windows are native zero models of
nonspanning native minors. -/
theorem run_hcorner_of_free_nodes {p b R : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : 0 < w)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g)
    (N O : H8NativeRead w)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last w ∉ O.zero.rows ∨ O.zero.HasZeroCut)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel) :
    ∀ j ≤ R + 1, RunDiff hFT hHT p w b R j 0 (Fin.last w) = 0 := by
  have cuts : ∀ D : Diagram, ∀ g, 1 ≤ g → FreeAt D p w g →
      HasPhysicalSquareCutBefore D (g * p + 0) ∧
        HasPhysicalSquareCutBefore D (g * p + 0 + (w + 1)) := by
    intro D g hg hD
    obtain ⟨c1, c2⟩ := freeAt_cuts hg hD
    exact ⟨by simpa only [Nat.add_zero] using c1,
      by simpa only [Nat.add_zero, Nat.add_assoc] using c2⟩
  refine run_corner_zero (ℓ := b) (r := R) hF hH hwhole hFT hFrT hHT hHrT hw N O hg0 hh0 hzN hzO
    (RunDiff hFT hHT p w b R) runDiff_apply_zero runDiff_apply_succ
    (fun j h1 h2 => runDiff_apply h1 h2) (fun j h1 h2 => hfit _ (by omega) (by omega))
    (fun j h1 h2 => hzF _ (by omega) (by omega)) (fun j h1 h2 => hzFr _ (by omega) (by omega))
    (fun j h1 h2 => (cuts H _ (by omega) (hnode _ (by omega) (by omega)).1).1)
    (fun j h1 h2 => (cuts H _ (by omega) (hnode _ (by omega) (by omega)).1).2)
    (fun j h1 h2 => (cuts (rotate H) _ (by omega) (hnode _ (by omega) (by omega)).2.1).1)
    (fun j h1 h2 => (cuts (rotate H) _ (by omega) (hnode _ (by omega) (by omega)).2.1).2)


/-- **The windows of a run of free nodes omit the selected raw.**  The entries of the node
differences and of `D_0 = N.zeroModel - O.zeroModel` lie in the field omitting the selected raw `S`,
when the whole gauges agree through the width with the native gauges, whose prefix coefficients
lie in that field. -/
theorem run_membership_of_free_nodes {p b R S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hR : 1 ≤ R)
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g)
    (N O : H8NativeRead w) (hwS : w < S)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hglowN : ∀ k ≤ w, PowerSeries.coeff k (N.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (hglowO : ∀ k ≤ w, PowerSeries.coeff k (O.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel) :
    (∀ g, b < g → g ≤ b + R → ∀ i j,
      (headWin hHT p w g - headWin hFT p w g) i j ∈ centralOtherRaws S) ∧
    ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S := by
  constructor
  · intro g h1 h2 i j
    have f := hnode g h1 h2
    rw [Matrix.sub_apply]
    exact (centralOtherRaws S).sub_mem
      (free_head_window_omits (by omega) hp hH hHT (hfit g (by omega) h2) hwS N.gauge gH hglowN
        f.1 i j)
      (free_head_window_omits (by omega) hp hF hFT (hfit g (by omega) h2) hwS N.gauge gF hglowN
        f.2.2.1 i j)
  · intro i j
    have f := hnode (b + 1) (by omega) (by omega)
    rw [Matrix.sub_apply]
    have h1 := free_head_window_omits (by omega) hp hF hFT (hfit (b + 1) (by omega) (by omega)) hwS
      N.gauge gF hglowN f.2.2.1 i j
    have h2 := free_head_window_omits (by omega) hp (isConnectedSkew_rotate hF) hFrT
      (hfit (b + 1) (by omega) (by omega)) hwS O.gauge gFr hglowO f.2.2.2 i j
    rw [hzF (b + 1) (by omega) (by omega)] at h1
    rw [hzFr (b + 1) (by omega) (by omega)] at h2
    exact (centralOtherRaws S).sub_mem h1 h2

/-- **The equations of a run of free nodes, from the first-grid and entering data.**  The interior
adjacent equations, the same-index equations and the corners are derived
(`run_hint_of_free_nodes`, `run_hsame_of_free_nodes`, `run_hcorner_of_free_nodes`); the entering
equation `X_1 K_d = 0` and the exit equation `K'_d X_R = 0` are the hypotheses `hent` and
`hexit`. -/
theorem runIngredients_of_free_nodes {p b R S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hw : 0 < w)
    (hR : 1 ≤ R) (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g) (h1free : FourFreeAt F H p w 1)
    (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last w ∉ O.zero.rows ∨ O.zero.HasZeroCut)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hXK : ∀ g, b < g → g ≤ b + R → ∀ i j,
      (headWin hHT p w g - headWin hFT p w g) i j ∈ centralOtherRaws S)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel)
    (hcal : ∀ (d : ℕ) (hd : d < w + 1), ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ (d : ℕ) (hd : d < w + 1),
      ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hnc : NativeContactAt hFT hFrT p w (b + 1))
    (hent : ∀ d < w,
      (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT p w b R j a c = 0) →
      1 ≤ R → RunDiff hFT hHT p w b R 1 * runK N O ρ d = 0)
    (hexit : ∀ d < w,
      (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT p w b R j a c = 0) →
      1 ≤ R → runK' N O ρ d * RunDiff hFT hHT p w b R R = 0) :
    RunIngredients (RunDiff hFT hHT p w b R) R (runRho ρ) (runK N O ρ) (runK' N O ρ) :=
  ⟨hent, hexit,
    run_hint_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp hfit hnode h1free N O ρ hρK hD0K hXK
      hzF hzFr hcal hΔ,
    run_hsame_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp hR hfit hnode N O ρ hzF hzFr hL0 hR0
      hnc,
    run_hcorner_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hw hfit hnode N O hg0 hh0 hzN hzO
      hzF hzFr⟩

/-- **A maximal bad run of free nodes with zero source windows does not exist**, given the
first-grid facts, the grid-`0` facts, and the entering and exit equations.  The nodes are the grids
`b < g ≤ b + R`, all bad. -/
theorem bad_run_false_of_free_nodes {p b R S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p) (hw : 0 < w)
    (hR : 1 ≤ R) (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * p + 0 + (w + 1) ≤ n + 1)
    (hbad : ∀ g, b < g → g ≤ b + R → IsBadGrid hFT hHT p w g) (h1free : FourFreeAt F H p w 1)
    (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) (hwS : w < S)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last w ∉ O.zero.rows ∨ O.zero.HasZeroCut)
    (gH : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gF : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile F).2 hFT).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).coefficients k =
      PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hglowN : ∀ k ≤ w, PowerSeries.coeff k (N.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (hglowO : ∀ k ≤ w, PowerSeries.coeff k (O.gauge : PowerSeries CohField) ∈ centralOtherRaws S)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hzF : ∀ g, b < g → g ≤ b + R → headWin hFT p w g = N.zeroModel)
    (hzFr : ∀ g, b < g → g ≤ b + R → headWin hFrT p w g = O.zeroModel)
    (hcal : ∀ (d : ℕ) (hd : d < w + 1), ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ (d : ℕ) (hd : d < w + 1),
      ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hL0 : headWin hHT p w 0 = headWin hFT p w 0)
    (hR0 : headWin hHrT p w 0 = headWin hFrT p w 0)
    (hnc : NativeContactAt hFT hFrT p w (b + 1))
    (hent : ∀ d < w,
      (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT p w b R j a c = 0) →
      1 ≤ R → RunDiff hFT hHT p w b R 1 * runK N O ρ d = 0)
    (hexit : ∀ d < w,
      (∀ j ≤ R + 1, ∀ a c : Fin (w + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT p w b R j a c = 0) →
      1 ≤ R → runK' N O ρ d * RunDiff hFT hHT p w b R R = 0) : False := by
  have hnode : ∀ g, b < g → g ≤ b + R → FourFreeAt F H p w g :=
    fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 h2)).1
  obtain ⟨hXK, hD0K⟩ := run_membership_of_free_nodes hF hH hFT hFrT hHT hp hR hfit hnode N O hwS gH
    gF gFr hglowN hglowO hzF hzFr
  exact bad_run_false_of_ingredients hF hH hFT hHT hp hR hfit hbad N.gauge gH gF _ (runK N O ρ)
    (runK' N O ρ)
    (runIngredients_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp hw hR hfit hnode h1free N O ρ
      hg0 hh0 hzN hzO hρK hD0K hXK hzF hzFr hcal hΔ hL0 hR0 hnc hent hexit)

end FreeNodeEquations

section SourceZero

/-- **The source windows at the zero/zero grids of a run are the native zero models.**  At a grid
free in the source and its half-turn where the coarse words `X_C`, `Y_C` of `C` and of its
half-turn vanish, the source head window is `N.zeroModel` and that of its half-turn is
`O.zeroModel` (`source_head_window_zero`). -/
theorem source_zero_nodes {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp2 : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) {n b R : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : ∀ g, 1 ≤ g → g ≤ b + R → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hgC : b + R ≤ span C) (N O : H8NativeRead η.width) (tN : NativeZeroTable η s t N)
    (tO : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (gF : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gFr : ∀ k ≤ η.width,
      (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k =
        PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hzz : ∀ g, b < g → g ≤ b + R → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
      Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0)
    (hfF : ∀ g, b < g → g ≤ b + R → FreeAt (η.compose C) η.period.toNat η.width g)
    (hfFr : ∀ g, b < g → g ≤ b + R → FreeAt (rotate (η.compose C)) η.period.toNat η.width g) :
    (∀ g, b < g → g ≤ b + R → headWin hFT η.period.toNat η.width g = N.zeroModel) ∧
    ∀ g, b < g → g ≤ b + R → headWin hFrT η.period.toNat η.width g = O.zeroModel := by
  constructor
  · intro g h1 h2
    exact source_head_window_zero hη hph hp2 hC rfl rfl hFT (by omega) (by omega)
      (hfit g (by omega) h2) N tN gF (hzz g h1 h2).1 (hzz g h1 h2).2.1 (hfF g h1 h2)
  · intro g h1 h2
    exact source_head_window_zero_rotate hη hph hp2 hC hFrT (by omega) (by omega)
      (hfit g (by omega) h2) O tO gFr (hzz g h1 h2).2.2.1 (hzz g h1 h2).2.2.2 (hfFr g h1 h2)

end SourceZero

section Final

/-- **The grid statement from the equations of the maximal runs.**  Every maximal bad run outside
the free-ended case has the equations of `RunIngredients` for some defect row `ρ` and some matrices
`K_d`, `K'_d` (the entering matrix `T D_0 + Ω` and its reflection).  The conclusion is the type of
`CellsFrameNative.noBad`. -/
theorem noBadGrids_of_run_ingredients {η : MarkedInner} (hη : η.IsLegal)
    {C H : Diagram} (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (N : H8NativeRead η.width)
    (gaugeH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gaugeF : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (hing : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ), b + 2 ≤ e → e ≤ span C →
      (∀ g, b < g → g < e →
        IsBadGrid hFT hHT η.period.toNat η.width g) →
      ¬ BadRange hFT hHT η.period.toNat η.width (span C) b →
      ¬ BadRange hFT hHT η.period.toNat η.width (span C) e →
      ¬ FreeEndedRun (H := H) hFT (rotate_top (hη.isConnectedSkew_compose hC) hFT)
        η.period.toNat η.width (span C) b e →
      ∃ (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField),
        RunIngredients (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1)) (e - b - 1)
          ρ Kd K'd) :
    NoBadGrids η C H := by
  have hF := hη.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  apply noBadGrids_of_free_ends hη hC hH hwhole N gaugeH gaugeF
  intro n hFT hHT b e hbe heM hbad hnb hne hnfree
  obtain ⟨ρ, Kd, K'd, hI⟩ := hing hFT hHT b e hbe heM hbad hnb hne hnfree
  exact bad_run_false_of_ingredients hF hH hFT hHT hp0 (R := e - b - 1) (by omega)
    (fun g _ h => grid_fit hη hC hFT g (by omega)) (fun g h1 h2 => hbad g h1 (by omega)) N.gauge
    (gaugeH hHT) (gaugeF hFT) ρ Kd K'd hI

end Final

end SkewRestorationBash
