/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBadRunAssembly
import SkewRestorationBash.Exit.CellsWeightedRow
import SkewRestorationBash.Exit.CellsExitAlgebra
import SkewRestorationBash.Exit.TerminalAdmissionCore

/-!
# The first-grid defect and the edges of a run at the first and last grids

The paper: ``If a bad run starts at grid 1 there is no independent grid-zero raw.  Instead its
terminal difference \(X_1=u\rho\) makes this entire first edge zero algebraically, by
\cref{rs:weighted-first-row}'s native weighted row identity \(\rho(TD_0+\Omega)=0\).  For the exit
apply the same entrance assertion at the actual reflected run and carry by \(\psi\), which fixes
\(T,\Omega\) and sends \(D_0\) to \(-D_0\).''

`FirstGridDefect F H p w T` is the statement of `rs:terminal-first-defect` for a grid free in the
four reads: the mate-minus-source head window at the grid `1` is a column times the defect row
`ρ = gapRow w T` of the cell product.  It is a statement about the physical reads and is not proved
here; the algebra that consumes it is.

* `first_defect_runK`: a window difference `u ρ` annihilates `K_d = T' D_0 + Ω` from the left, for
  every shift (`first_defect_edge` with `T' = M_{t_d}`, `connMat_tdVec`).  So a run that starts at
  the grid `1` has its entering equation (`first_defect_entering`), without the ceiling.
* `last_defect_exit`: a run that ends at the last grid `M - 1` has the half-turn of its last node at
  the grid `1` of the half-turned reads (`head_window_turn`), where the defect statement gives
  `u' ρ`; `exit_of_reflected_entering` carries the entering equation back.
* `first_defect_rotate`: the defect of the half-turned reads at the grid `1` is the opposite of that
  of the reads, by the paired sum (`cells_head_pair_sum`), so the mirror statement follows from the
  statement.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Algebra

variable {w : ℕ}

/-- The multiplier of a standard vector is the stride shift. -/
theorem connMat_single_eq_strideShift (a : Fin (w + 1)) :
    connMat (Pi.single a 1 : Fin (w + 1) → CohField) =
      ordinaryStrideShift CohField (w + 1) a.val := by
  ext k c
  rw [connMat_apply']
  simp only [ordinaryStrideShift, Matrix.of_apply, Pi.single_apply, Fin.ext_iff]
  by_cases h : c.val ≤ k.val
  · simp only [h, dite_true]
    by_cases h2 : k.val = c.val + a.val
    · simp [h2]
    · simp [h2]; omega
  · simp only [h, dite_false]
    have : ¬ k.val = c.val + a.val := by omega
    simp [this]

/-- The multiplier of the tangent `t_d` is `T_d - ρ_d T_w`. -/
theorem connMat_tdVec {d : ℕ} (hd : d < w + 1) (ρ : Fin (w + 1) → CohField) :
    connMat (tdVec w d hd ρ) = ordinaryStrideShift CohField (w + 1) d -
      ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w := by
  unfold tdVec
  have h1 := (connMatLin w).map_sub (Pi.single ⟨d, hd⟩ 1)
    (ρ ⟨d, hd⟩ • (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField))
  have h2 := (connMatLin w).map_smul (ρ ⟨d, hd⟩)
    (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)
  change connMat _ = connMat _ - connMat _ at h1
  change connMat _ = _ • connMat _ at h2
  rw [h1, h2, connMat_single_eq_strideShift, connMat_single_eq_strideShift]
  rfl

/-- **A column times the defect row kills `K_d` from the left.**  `D_0` is sent to `-D_0` by the
frame turn of the two gauges, whose product is the cell product `T`. -/
theorem first_defect_td (g h : (PowerSeries CohField)ˣ) (T : PowerSeries CohField)
    (hT : (↑(h * g) : PowerSeries CohField) = T)
    (D0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hΨ : ordinaryCapFrameTurn g h D0 = -D0) (u : Fin (w + 1) → CohField) {d : ℕ}
    (hd : d < w + 1) :
    Matrix.vecMulVec u (gapRow w T) *
      ((ordinaryStrideShift CohField (w + 1) d -
          gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) * D0 +
        connMat (D0 *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
  rw [← connMat_tdVec hd (gapRow w T)]
  have := first_defect_edge g h D0 hΨ u (tdVec w d hd (gapRow w T))
  rw [hT] at this
  exact this

/-- **A column times the defect row kills the entering matrix `K_d` of the native zero models.** -/
theorem first_defect_runK (N O : H8NativeRead w) (g h : (PowerSeries CohField)ˣ)
    (T : PowerSeries CohField) (hT : (↑(h * g) : PowerSeries CohField) = T)
    (hΨ : ordinaryCapFrameTurn g h (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (u : Fin (w + 1) → CohField) (d : ℕ) :
    Matrix.vecMulVec u (gapRow w T) * runK N O (gapRow w T) d = 0 := by
  unfold runK
  by_cases hd : d < w + 1
  · simp only [hd, ↓reduceDIte]
    exact first_defect_td g h T hT _ hΨ u hd
  · simp only [hd, ↓reduceDIte, Matrix.mul_zero]

/-- **A column times the defect row kills the matrix of the exit equation of the half-turned
reads**, from the left on the opposite native difference `-D_0`. -/
theorem first_defect_runK' (N O : H8NativeRead w) (g h : (PowerSeries CohField)ˣ)
    (T : PowerSeries CohField) (hT : (↑(h * g) : PowerSeries CohField) = T)
    (hΨ : ordinaryCapFrameTurn g h (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (u : Fin (w + 1) → CohField) {d : ℕ} (hd : d < w + 1) :
    Matrix.vecMulVec u (gapRow w T) *
      ((ordinaryStrideShift CohField (w + 1) d -
          gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (-(N.zeroModel - O.zeroModel)) +
        connMat ((-(N.zeroModel - O.zeroModel)) *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
  have h := first_defect_td g h T hT _ hΨ u hd
  have e : connMat ((-(N.zeroModel - O.zeroModel)) *ᵥ tdVec w d hd (gapRow w T)) =
      -connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd (gapRow w T)) := by
    rw [Matrix.neg_mulVec]
    exact (connMatLin w).map_neg _
  rw [e, Matrix.mul_neg]
  rw [← neg_add, Matrix.mul_neg, h, neg_zero]

end Algebra

section Defect

/-- **The first-grid defect** (`rs:terminal-first-defect`).  For reads `F` (source) and `H` (mate)
free in the four reads at the grid `1`, the mate-minus-source head window at the grid `1` is a
column times the defect row `ρ = gapRow w T` of the cell product `T`.  This is the paper's ``any
nonnative first pair has opposite rank-one terminal differences `X_1^± = ± u ρ` ''; a native pair
has the difference `0`, or a multiple of the native gap `δ e_0 ρ` when a source bit is one. -/
def FirstGridDefect (F H : Diagram) (p w : ℕ) (T : PowerSeries CohField) : Prop :=
  ∀ {n : ℕ} (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    FourFreeAt F H p w 1 →
    ∃ u : Fin (w + 1) → CohField,
      headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T)

variable {F H : Diagram} {n p w : ℕ}

/-- **The entering equation of a run that starts at the grid `1`.**  The first node is the window
difference `u ρ` at the grid `1`, which annihilates `K_d` for every shift; no ceiling and no
grid-zero predecessor is used. -/
theorem first_defect_entering {R : ℕ} (hR : 1 ≤ R)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (N O : H8NativeRead w)
    (g h : (PowerSeries CohField)ˣ) (T : PowerSeries CohField)
    (hT : (↑(h * g) : PowerSeries CohField) = T)
    (hΨ : ordinaryCapFrameTurn g h (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (hdef : ∃ u : Fin (w + 1) → CohField,
      headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T)) (d : ℕ) :
    RunDiff hFT hHT p w 0 R 1 * runK N O (gapRow w T) d = 0 := by
  obtain ⟨u, hu⟩ := hdef
  have h1 : RunDiff hFT hHT p w 0 R 1 = headWin hHT p w 1 - headWin hFT p w 1 := by
    have := runDiff_apply (hFT := hFT) (hHT := hHT) (p := p) (w := w) (b := 0) (R := R) (j := 1)
      le_rfl hR
    simpa using this
  rw [h1, hu]
  exact first_defect_runK N O g h T hT hΨ u d

/-- **The exit equation of a run that ends at the last grid `M - 1`.**  The half-turn of the last
node is the node of the half-turned reads at the grid `1` (`head_window_turn`), where the defect
statement gives a column times the defect row; `exit_of_reflected_entering` carries the entering
equation of the half-turned reads back with `D_0 ↦ -D_0`.  The cuts at the last grid of the four
reads and at the grid `1` of their half-turns are the inputs of `head_window_turn`. -/
theorem last_defect_exit {M b R : ℕ} (hR : 1 ≤ R)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hSpan : n + 1 = M * p + w) (hp : 0 < p)
    (hbR : b + R + 1 = M)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (cHa : HasPhysicalSquareCutBefore H ((b + R) * p))
    (cHb : HasPhysicalSquareCutBefore H ((b + R) * p + (w + 1)))
    (cHa' : HasPhysicalSquareCutBefore (rotate H) ((M - (b + R)) * p))
    (cHb' : HasPhysicalSquareCutBefore (rotate H) ((M - (b + R)) * p + (w + 1)))
    (cFa : HasPhysicalSquareCutBefore F ((b + R) * p))
    (cFb : HasPhysicalSquareCutBefore F ((b + R) * p + (w + 1)))
    (cFa' : HasPhysicalSquareCutBefore (rotate F) ((M - (b + R)) * p))
    (cFb' : HasPhysicalSquareCutBefore (rotate F) ((M - (b + R)) * p + (w + 1)))
    (g g' : (PowerSeries CohField)ˣ)
    (hgH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2 hHT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (hgF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2 hFT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2.rotate
      ((profile_rotate_top (cellProfile F).2).trans hFT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (N O : H8NativeRead w) (T : PowerSeries CohField)
    (hT : (↑(g * g') : PowerSeries CohField) = T)
    (hΨ : ordinaryCapFrameTurn g' g (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (hdef : ∃ u : Fin (w + 1) → CohField,
      headWin hHrT p w 1 - headWin hFrT p w 1 = Matrix.vecMulVec u (gapRow w T)) (d : ℕ) :
    runK' N O (gapRow w T) d * RunDiff hFT hHT p w b R R = 0 := by
  obtain ⟨u, hu⟩ := hdef
  have hr1 : 1 ≤ b + R := by omega
  have hrM : b + R < M := by omega
  have hMr : M - (b + R) = 1 := by omega
  have tH := head_window_turn hH hSpan hp hr1 hrM hHT hHrT cHa cHb cHa' cHb' g g' hgH hhH
  have tF := head_window_turn hF hSpan hp hr1 hrM hFT hFrT cFa cFb cFa' cFb' g g' hgF hhF
  rw [hMr] at tH tF
  have hXY : ordinaryCapFrameTurn g' g (headWin hHT p w (b + R) - headWin hFT p w (b + R)) =
      headWin hHrT p w 1 - headWin hFrT p w 1 := by
    rw [ordinaryCapFrameTurn_sub, tH, tF]
  have hnode : RunDiff hFT hHT p w b R R = headWin hHT p w (b + R) - headWin hFT p w (b + R) :=
    runDiff_apply hR le_rfl
  rw [hnode]
  unfold runK'
  by_cases hd : d < w + 1
  · simp only [hd, ↓reduceDIte]
    have hent : (headWin hHrT p w 1 - headWin hFrT p w 1) *
        ((ordinaryStrideShift CohField (w + 1) d -
            gapRow w T ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
            (-(N.zeroModel - O.zeroModel)) +
          connMat ((-(N.zeroModel - O.zeroModel)) *ᵥ tdVec w d hd (gapRow w T))) = 0 := by
      rw [hu]
      exact first_defect_runK' N O g' g T hT hΨ u hd
    exact exit_of_reflected_entering g' g (N.zeroModel - O.zeroModel)
      (-(N.zeroModel - O.zeroModel)) _ _ _ (tdVec w d hd (gapRow w T)) hΨ rfl
      (frame_turn_strideDiff g' g d _) hXY hent
  · simp only [hd, ↓reduceDIte, Matrix.zero_mul]

/-- **The defect of the half-turned reads at the grid `1` is the opposite of the defect of the
reads**: the paired sum at the grid `1` equals that of the source.  The mirror of the statement
`FirstGridDefect` is therefore the statement itself. -/
theorem first_defect_rotate
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : 1 * p + 0 + (w + 1) ≤ n + 1) (T : PowerSeries CohField)
    (hdef : ∃ u : Fin (w + 1) → CohField,
      headWin hHT p w 1 - headWin hFT p w 1 = Matrix.vecMulVec u (gapRow w T)) :
    ∃ u : Fin (w + 1) → CohField,
      headWin hHrT p w 1 - headWin hFrT p w 1 = Matrix.vecMulVec u (gapRow w T) := by
  obtain ⟨u, hu⟩ := hdef
  have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hfit
  refine ⟨-u, ?_⟩
  have e : headWin hHrT p w 1 - headWin hFrT p w 1 = -(headWin hHT p w 1 - headWin hFT p w 1) := by
    have : headWin hHrT p w 1 = headWin hFT p w 1 + headWin hFrT p w 1 - headWin hHT p w 1 :=
      eq_sub_of_add_eq' hsum
    rw [this]; abel
  rw [e, hu]
  ext i j
  simp [Matrix.vecMulVec_apply]

end Defect

end SkewRestorationBash
