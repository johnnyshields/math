/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBadRunAssembly
import SkewRestorationBash.Exit.CellsSourceBits

/-!
# The run argument for the zero-bit grids

The paper: ``At positive width the terminal high-block theorem removes every bad pair except a
double-free source zero/zero pair of nonspanning native minor.  For each maximal run of such actual
bad pairs, let \(X_j\) be the complete normalized lower difference from \(N_-(0)\), with the
opposite difference \(-X_j\), and adjoin zero exterior values for the run.  Every node of the run is
a source zero/zero pair, so its native reference in each direction is the bit-zero head
\(N_\sigma(0)\), and \(D_0\) below is the same at every node.  We prove no run survives.''

A grid is **zero-bad** when it is bad (`IsBadGrid`: free in the four reads with different head
windows) and the source bits of both reads vanish.  The maximal runs of zero-bad grids replace the
maximal runs of bad grids of `CellsBadRunAssembly`.

The exterior values enter the run argument only through the entering equation `X_1 K_d = 0` and the
exit equation `K'_d X_R = 0`.  The nodes `X_1, ..., X_R` of `RunDiff` are the mate-minus-source head
windows, the exterior values are zero by definition, and `run_upper_zero_of_ingredients` uses
nothing else of them.  A bounding grid of a zero-bad run is not zero-bad, so it is not free in the
four reads, or its source bits are not both zero, or its windows agree.  At a one-bit bounding
grid the mate's window may differ from the source's by a multiple of the common gap `δ e_0 ρ`, a
matrix that annihilates every tangent `t_d`; the entering equation, which is tested on the tangents
and completed by the terminal kill, does not see it.  So the run theorem for zero-bad runs is
`bad_run_false_of_ingredients` verbatim, and what differs from the strong form is the set of
hypotheses the entering and exit equations are derived from.

`noBadZeroGrids_of_zero_run_ingredients` takes the equations of `RunIngredients` for every maximal
zero-bad run that is not free-ended with equal windows at both bounding grids.
`noBadZeroGrids_of_entering_exit` derives all but the entering and exit equations from the nodes.
The conclusion carries the source bit of the half-turned read as a second hypothesis: the window of
the half-turned source at a node is the native zero model only when that bit vanishes as well.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section ZeroRuns

variable {F H : Diagram} {n : ℕ}

/-- **A zero-bad grid of the outer `C`.**  Free in the four reads with different head windows
(`IsBadGrid`), and the coarse source bits of `C` and of its half-turn at the grid are zero. -/
def IsZeroBadGrid (C : Diagram) (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w g : ℕ) : Prop :=
  IsBadGrid hFT hHT p w g ∧ Xw C (g : ℤ) = 0 ∧ Xw (rotate C) (g : ℤ) = 0

/-- A zero-bad grid in the range `1 ≤ g < M` of the grids of the chart. -/
def ZeroBadRange (C : Diagram) (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w M g : ℕ) : Prop :=
  1 ≤ g ∧ g < M ∧ IsZeroBadGrid C hFT hHT p w g

theorem IsZeroBadGrid.isBadGrid {C : Diagram} {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {p w g : ℕ}
    (h : IsZeroBadGrid C hFT hHT p w g) : IsBadGrid hFT hHT p w g := h.1

/-- **The free-ended case of a maximal zero-bad run.**  The free-ended data of `FreeEndedRun` and
equal windows at both bounding grids, which are free in the four reads; then `cells_run_eq` applies
verbatim. -/
def WeakFreeEndedRun (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w M b e : ℕ) : Prop :=
  FreeEndedRun (H := H) hFT hFrT p w M b e ∧ headWin hHT p w b = headWin hFT p w b ∧
    headWin hHT p w e = headWin hFT p w e

/-- **The statement of `CellsFrameNativeW.noBadZero`, with the source bits of both reads zero.**  At
a grid free in the four reads whose coarse source bits vanish in both directions, the mate's head
window is the source's. -/
def NoBadZeroGrids (η : MarkedInner) (C H : Diagram) : Prop :=
  ∀ {n g : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
    FreeAt (η.compose C) η.period.toNat η.width g →
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
    FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
    Xw C (g : ℤ) = 0 → Xw (rotate C) (g : ℤ) = 0 →
    headWin hHT η.period.toNat η.width g = headWin hFT η.period.toNat η.width g

/-- **The run theorem reduces the zero-bit grid statement.**  If no maximal run of zero-bad grids
exists, the mate's head window is the source's at every grid in `[1, M)` that is free in the four
reads with both source bits zero.  A maximal run is the grids `b < g < e` (`2 ≤ e - b`), all
zero-bad, with `b` and `e` not zero-bad in the range `[1, M)`; `b = 0` and `e = M` are allowed. -/
theorem noBadZero_of_maximal_runs {C : Diagram}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {p w M : ℕ}
    (hrun : ∀ b e : ℕ, b + 2 ≤ e → e ≤ M →
      (∀ g, b < g → g < e → IsZeroBadGrid C hFT hHT p w g) →
      ¬ ZeroBadRange C hFT hHT p w M b → ¬ ZeroBadRange C hFT hHT p w M e → False)
    {g : ℕ} (hg1 : 1 ≤ g) (hgM : g < M) (hfour : FourFreeAt F H p w g)
    (hx : Xw C (g : ℤ) = 0) (hxr : Xw (rotate C) (g : ℤ) = 0) :
    headWin hHT p w g = headWin hFT p w g := by
  by_contra hne
  have hbad : ZeroBadRange C hFT hHT p w M g :=
    ⟨hg1, hgM, isBadGrid_iff.mpr ⟨hfour, hne⟩, hx, hxr⟩
  obtain ⟨ℓ, r, hℓg, hgr, hall, hnbℓ, hnbr⟩ := exists_maximal_run (ZeroBadRange C hFT hHT p w M)
    (fun g hg => hg.1) M (fun g hg => hg.2.1) hbad
  have hbℓ := hall ℓ le_rfl (hℓg.trans hgr)
  have hbr := hall r (hℓg.trans hgr) le_rfl
  refine hrun (ℓ - 1) (r + 1) (by have := hbℓ.1; omega) (by have := hbr.2.1; omega)
    (fun g' h1 h2 => (hall g' (by have := hbℓ.1; omega) (by omega)).2.2) hnbℓ hnbr

end ZeroRuns

section Reduction

/-- **The zero-bit grid statement from the equations of the maximal zero-bad runs.**  Let `C` be the
outer, `H` the mate.  Every maximal run of zero-bad grids `b < g < e` that is not free-ended with
equal windows at both bounding grids (`WeakFreeEndedRun`) has the equations of `RunIngredients` for
some defect row `ρ` and some matrices `K_d`, `K'_d`, for the nodes `RunDiff` (the mate-minus-source
head windows at the grids of the run, zero exterior values): the entering equation `X_1 K_d = 0` and
the exit equation `K'_d X_R = 0` under the ceiling, the interior adjacent equations, the
same-index equations and the vanishing corners.  The conclusion is `NoBadZeroGrids`; a free-ended
run with equal windows is excluded by `bad_run_false_of_free_ends`, which uses constant source
windows on the run and window equality at the bounding grids.  The whole gauges of the mate and the
source agree through the width with that of the native read `N`. -/
theorem noBadZeroGrids_of_zero_run_ingredients {η : MarkedInner} (hη : η.IsLegal)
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
        IsZeroBadGrid C hFT hHT η.period.toNat η.width g) →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) b →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e →
      ¬ WeakFreeEndedRun (H := H) hFT (rotate_top (hη.isConnectedSkew_compose hC) hFT) hHT
        η.period.toNat η.width (span C) b e →
      ∃ (ρ : ℕ → CohField) (Kd K'd : ℕ → Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField),
        RunIngredients (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1)) (e - b - 1)
          ρ Kd K'd) :
    NoBadZeroGrids η C H := by
  classical
  intro n g hFT hHT hg1 hgC hfF hfFr hfH hfHr hx hxr
  have hF := hη.isConnectedSkew_compose hC
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hfit := grid_fit hη hC hFT
  refine noBadZero_of_maximal_runs (p := η.period.toNat) (w := η.width) (M := span C) hFT hHT
    (fun b e hbe heM hbad hnb hne => ?_) hg1 hgC ⟨hfH, hfHr, hfF, hfFr⟩ hx hxr
  by_cases hcase : WeakFreeEndedRun (H := H) hFT hFrT hHT η.period.toNat η.width (span C) b e
  · obtain ⟨⟨hb1, heM', h1free, hfb, hfe, hcF, hcFr⟩, heqb, heqe⟩ := hcase
    obtain ⟨L, rfl⟩ : ∃ L, e = b + L := ⟨e - b, by omega⟩
    exact bad_run_false_of_free_ends hF hH hwhole hFT hFrT hHT hHrT hp0 hb1 (by omega)
      (hfit (b + L) heM') (fun g' h1 h2 => (hbad g' h1 h2).1) h1free hfb hfe
      (fun h => (isBadGrid_iff.mp h).2 heqb) (fun h => (isBadGrid_iff.mp h).2 heqe)
      (fun i hi => hcF i (by omega)) (fun i hi => hcFr i (by omega)) N.gauge (gaugeH hHT)
      (gaugeF hFT)
  · obtain ⟨ρ, Kd, K'd, hI⟩ := hing hFT hHT b e hbe heM hbad hnb hne hcase
    exact bad_run_false_of_ingredients hF hH hFT hHT hp0 (R := e - b - 1) (by omega)
      (fun g' _ h => hfit g' (by omega)) (fun g' h1 h2 => (hbad g' h1 (by omega)).1) N.gauge
      (gaugeH hHT) (gaugeF hFT) ρ Kd K'd hI

end Reduction

section FromEnteringExit

/-- **The coarse source bits of the half-turned outer at a free grid are equal.** -/
theorem source_bit_of_free_rotate {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) {g : ℕ}
    (hg1 : 1 ≤ g) (hg : g < span C)
    (hf : FreeAt (rotate (η.compose C)) η.period.toNat η.width g) :
    Xw (rotate C) (g : ℤ) = Yw (rotate C) (g : ℤ) := by
  have hFe : rotate (η.compose C) = η.rotate.compose (rotate C) :=
    (MarkedInner.rotate_compose hC.2.1 η).symm
  have hF : IsConnectedSkew (η.rotate.compose (rotate C)) :=
    hη.rotate.1.isConnectedSkew_compose (isConnectedSkew_rotate hC)
  refine source_bit_of_free hη.rotate (hη.isPhases_rotate hph)
    (by simpa only [MarkedInner.period_rotate] using hq) (isConnectedSkew_rotate hC) hg1
    (by rw [span_rotate]; exact hg) hF ?_
  rw [← hFe]
  simpa only [MarkedInner.period_rotate, MarkedInner.width_rotate] using hf

/-- **The zero-bit grid statement from the entering and exit equations of the maximal zero-bad
runs.**  For every maximal run of zero-bad grids `b < g < e` that is not free-ended with equal
windows, the first grid is free in the four reads, the source windows at the first node have the
native contact identity, and the entering equation `X_1 K_d = 0` and the exit equation
`K'_d X_R = 0` (under the ceiling) hold, with `K_d = T' D_0 + Ω` and `K'_d = D_0 T' - Ω` of the
native zero models `D_0 = N.zeroModel - O.zeroModel` (`runK`, `runK'`).  Everything else the run
theorem consumes is derived: the interior adjacent equations, the same-index equations and the
corners (`runIngredients_of_free_nodes`), from the first-grid facts `hcal`, `hΔ`, the grid-`0`
facts `hL0`, `hR0`, and the source windows at the nodes, which are the native zero models because
the source bits of both reads vanish and are equal in the row and column of a free grid
(`source_zero_nodes`, `source_bit_of_free`, `source_bit_of_free_rotate`).  No hypothesis constrains
the grids bounding the run: they enter only through `hent` and `hexit`. -/
theorem noBadZeroGrids_of_entering_exit {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    (hw : 0 < η.width) (N O : H8NativeRead η.width) (tN : NativeZeroTable η s t N)
    (tO : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (ρ : Fin (η.width + 1) → CohField) (S : ℕ) (hwS : η.width < S)
    (hg0 : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.constantCoeff (O.gauge : PowerSeries CohField) = 1)
    (hzN : 0 ∉ N.zero.cols ∨ Fin.last η.width ∉ N.zero.rows ∨ N.zero.HasZeroCut)
    (hzO : 0 ∉ O.zero.cols ∨ Fin.last η.width ∉ O.zero.rows ∨ O.zero.HasZeroCut)
    (hglowN : ∀ k ≤ η.width, PowerSeries.coeff k (N.gauge : PowerSeries CohField) ∈
      centralOtherRaws S)
    (hglowO : ∀ k ≤ η.width, PowerSeries.coeff k (O.gauge : PowerSeries CohField) ∈
      centralOtherRaws S)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (gaugeH : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile H).2 hHT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gaugeF : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (η.compose C)).2 hFT).coefficients k =
        PowerSeries.coeff k (N.gauge : PowerSeries CohField))
    (gaugeFr : ∀ {n : ℕ} (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      ∀ k ≤ η.width,
        (wholePhysicalCoframeCap (cellProfile (rotate (η.compose C))).2 hFrT).coefficients k =
          PowerSeries.coeff k (O.gauge : PowerSeries CohField))
    (hcal : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (d : ℕ) (hd : d < η.width + 1),
      ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
        (headWin hFT η.period.toNat η.width 1 -
          headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width 1)) *ᵥ
            tdVec η.width d hd ρ) i) < 1)
    (hΔ : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (d : ℕ) (hd : d < η.width + 1),
      ∀ i, centralInfinity S (((headWin hHT η.period.toNat η.width 1 -
        headWin hFT η.period.toNat η.width 1) *ᵥ tdVec η.width d hd ρ) i) < 1)
    (hL0 : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      headWin hHT η.period.toNat η.width 0 = headWin hFT η.period.toNat η.width 0)
    (hR0 : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      headWin (rotate_top hH hHT) η.period.toNat η.width 0 =
        headWin (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat η.width 0)
    (hrun : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ), b + 2 ≤ e → e ≤ span C →
      (∀ g, b < g → g < e →
        IsZeroBadGrid C hFT hHT η.period.toNat η.width g) →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) b →
      ¬ ZeroBadRange C hFT hHT η.period.toNat η.width (span C) e →
      ¬ WeakFreeEndedRun (H := H) hFT (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) hHT
        η.period.toNat η.width (span C) b e →
      FourFreeAt (η.compose C) H η.period.toNat η.width 1 ∧
      NativeContactAt hFT (rotate_top (hη.1.isConnectedSkew_compose hC) hFT) η.period.toNat
        η.width (b + 1) ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 * runK N O ρ d = 0) ∧
      (∀ d < η.width,
        (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
          RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) →
        1 ≤ e - b - 1 →
        runK' N O ρ d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0)) :
    NoBadZeroGrids η C H := by
  classical
  have hF := hη.1.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  apply noBadZeroGrids_of_zero_run_ingredients hη.1 hC hH hwhole N gaugeH gaugeF
  intro n hFT hHT b e hbe heM hbad hnb hne hnfree
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  obtain ⟨h1free, hnc, hent, hexit⟩ := hrun hFT hHT b e hbe heM hbad hnb hne hnfree
  have hR : 1 ≤ e - b - 1 := by omega
  have hfit : ∀ g, 1 ≤ g → g ≤ b + (e - b - 1) → g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1 :=
    fun g _ h => grid_fit hη.1 hC hFT g (by omega)
  have hnode : ∀ g, b < g → g ≤ b + (e - b - 1) → FourFreeAt (η.compose C) H η.period.toNat
      η.width g := fun g h1 h2 => (isBadGrid_iff.mp (hbad g h1 (by omega)).1).1
  have hzz : ∀ g, b < g → g ≤ b + (e - b - 1) → Xw C (g : ℤ) = 0 ∧ Yw C (g : ℤ) = 0 ∧
      Xw (rotate C) (g : ℤ) = 0 ∧ Yw (rotate C) (g : ℤ) = 0 := by
    intro g h1 h2
    have hz := hbad g h1 (by omega)
    have hn := hnode g h1 h2
    have hgC : g < span C := by omega
    have e1 := source_bit_of_free hη hph hq hC (by omega) hgC hF hn.2.2.1
    have e2 := source_bit_of_free_rotate hη hph hq hC (by omega) hgC hn.2.2.2
    exact ⟨hz.2.1, by rw [← e1]; exact hz.2.1, hz.2.2, by rw [← e2]; exact hz.2.2⟩
  obtain ⟨hzF, hzFr⟩ := source_zero_nodes hη hph hq hC hFT hFrT hfit (by omega) N O tN tO
    (gaugeF hFT) (gaugeFr hFrT) hzz (fun g h1 h2 => (hnode g h1 h2).2.2.1)
    (fun g h1 h2 => (hnode g h1 h2).2.2.2)
  obtain ⟨hXK, hD0K⟩ := run_membership_of_free_nodes hF hH hFT hFrT hHT hp0 hR hfit hnode N O hwS
    (gaugeH hHT) (gaugeF hFT) (gaugeFr hFrT) hglowN hglowO hzF hzFr
  exact ⟨runRho ρ, runK N O ρ, runK' N O ρ,
    runIngredients_of_free_nodes hF hH hwhole hFT hFrT hHT hHrT hp0 hw hR hfit hnode h1free N O ρ
      hg0 hh0 hzN hzO hρK hD0K hXK hzF hzFr (hcal hFT) (hΔ hFT hHT) (hL0 hFT hHT)
      (hR0 hFT hHT) hnc hent hexit⟩

end FromEnteringExit

end SkewRestorationBash
