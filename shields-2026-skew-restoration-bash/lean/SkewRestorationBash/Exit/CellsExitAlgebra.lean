/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterFull
import SkewRestorationBash.Exit.CellsRiccatiTd
import SkewRestorationBash.Exit.StraightHeadGaugeTrace
import SkewRestorationBash.Exit.OneTailFrameOffset
import SkewRestorationBash.Exit.CellsWindowTurn

/-!
# The exit equation from the reflected entering equation

The frame turn `ψ = ordinaryCapFrameTurn g h` is an anti-automorphism of the matrix algebra that fixes
every lower Toeplitz matrix, in particular the stride shifts `T_d` and the multiplier `Ω = connMat u`
of every vector.  With `ψ D_0 = -D_0` it sends `K_d = T' D_0 + Ω` to `-K'_d`, where
`K'_d = D_0 T' - Ω` is the matrix of the exit equation.  The entering equation of the half-turned chart,
whose native reads are those of the chart with the roles exchanged, is the frame turn of the exit
equation of the chart.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section ExitAlgebra

variable {w : ℕ}

theorem cap_turn_mul_anti (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapTurn (A * B) = ordinaryCapTurn B * ordinaryCapTurn A := by
  simp only [ordinaryCapTurn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

theorem cap_turn_powerSeriesToeplitz (p : PowerSeries CohField) :
    ordinaryCapTurn (powerSeriesToeplitz w p) = powerSeriesToeplitz w p :=
  frame_turn_toeplitz p

/-- The frame turn reverses products. -/
theorem frame_turn_anti (g h : (PowerSeries CohField)ˣ) (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h (A * B) = ordinaryCapFrameTurn g h B * ordinaryCapFrameTurn g h A := by
  have h1 : powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) *
      powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  unfold ordinaryCapFrameTurn
  rw [cap_turn_mul_anti]
  calc _ = powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) * ordinaryCapTurn B *
        (powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField) *
          powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField)) * ordinaryCapTurn A *
        powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField) := by
        rw [show powerSeriesToeplitz w (↑(h * g) : PowerSeries CohField) *
          powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) = 1 by
            rw [← map_mul, Units.mul_inv, map_one]]
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The frame turn fixes the matrix of every power series. -/
theorem frame_turn_powerSeriesToeplitz (g h : (PowerSeries CohField)ˣ) (p : PowerSeries CohField) :
    ordinaryCapFrameTurn g h (powerSeriesToeplitz w p) = powerSeriesToeplitz w p := by
  unfold ordinaryCapFrameTurn
  rw [cap_turn_powerSeriesToeplitz, ← map_mul, ← map_mul, mul_right_comm, Units.inv_mul, one_mul]

/-- The matrix `T' = T_d - ρ_d T_w` of the stride shifts is fixed by the frame turn. -/
theorem frame_turn_strideDiff (g h : (PowerSeries CohField)ˣ) (d : ℕ) (c : CohField) :
    ordinaryCapFrameTurn g h (ordinaryStrideShift CohField (w + 1) d -
        c • ordinaryStrideShift CohField (w + 1) w) =
      ordinaryStrideShift CohField (w + 1) d - c • ordinaryStrideShift CohField (w + 1) w := by
  rw [ordinaryCapFrameTurn_sub, frame_turn_smul, strideShift_eq_toeplitz, strideShift_eq_toeplitz,
    frame_turn_powerSeriesToeplitz, frame_turn_powerSeriesToeplitz]

theorem connMat_eq_toeplitz (v : Fin (w + 1) → CohField) :
    connMat v = powerSeriesToeplitz w (PowerSeries.mk (columnCoefficients v)) := by
  ext i j
  simp only [connMat, powerSeriesToeplitz, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]

/-- **The exit equation from the entering equation of the half-turned chart.**  If the entering matrix
equation of the half-turned chart holds, with the exchanged native difference `D_0' = -D_0` and the
entering node `Y` the frame turn of the node `X`, then `(D_0 T' - Ω) X = 0`. -/
theorem exit_of_reflected_entering (g h : (PowerSeries CohField)ˣ)
    (D0 D0' X Y T' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (t : Fin (w + 1) → CohField)
    (hΨ : ordinaryCapFrameTurn g h D0 = -D0) (hD0' : D0' = -D0)
    (hT' : ordinaryCapFrameTurn g h T' = T')
    (hXY : ordinaryCapFrameTurn g h X = Y)
    (hent : Y * (T' * D0' + connMat (D0' *ᵥ t)) = 0) :
    (D0 * T' - connMat (D0 *ᵥ t)) * X = 0 := by
  subst hD0'
  have hΩ : ordinaryCapFrameTurn g h (connMat (D0 *ᵥ t)) = connMat (D0 *ᵥ t) := by
    rw [connMat_eq_toeplitz]; exact frame_turn_powerSeriesToeplitz g h _
  have hY : ordinaryCapFrameTurn g h Y = X := by rw [← hXY, frame_turn_frame_turn]
  have h1 : Y * (T' * D0 + connMat (D0 *ᵥ t)) = 0 := by
    have : T' * -D0 + connMat (-D0 *ᵥ t) = -(T' * D0 + connMat (D0 *ᵥ t)) := by
      have e : connMat (-D0 *ᵥ t) = -connMat (D0 *ᵥ t) := by
        rw [Matrix.neg_mulVec]; exact (connMatLin w).map_neg _
      rw [e, Matrix.mul_neg]; abel
    rw [this, Matrix.mul_neg] at hent
    exact neg_eq_zero.mp hent
  have h2 := congrArg (ordinaryCapFrameTurn g h) h1
  have hz : ordinaryCapFrameTurn g h (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 0 := by
    have := frame_turn_smul g h (0 : CohField) (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    simpa using this
  rw [hz, frame_turn_anti, frame_turn_add, frame_turn_anti, hΨ, hT', hΩ, hY] at h2
  have e : D0 * T' - connMat (D0 *ᵥ t) = -((-D0) * T' + connMat (D0 *ᵥ t)) := by rw [Matrix.neg_mul]; abel
  rw [e, Matrix.neg_mul, h2, neg_zero]

end ExitAlgebra

/-- **The exit equation of a run, from the entering equation of the half-turned chart.**  `F'`, `H'`
are the half-turns of the source and the mate, entered at the grid `1 + t'` with predecessor `t'`; the
node of the run at grid `r = M - (1 + t')` is the frame turn of the entering node, by the window
duality at the four ends of the windows of each read (`head_window_turn`), and the native difference
of the half-turned chart is the negative of that of the chart.  Hypotheses `cH'` to `hΔ'` are the
entering hypotheses at the half-turned chart; no exit statement is assumed.

**Range.**  The duality is used at the one node `r` and nowhere else, with `1 ≤ r` and `r < M`
(here `r ≤ M - 3`, since `1 + t + r = M` and `2 ≤ t`), which is the range where both windows end at
or before `n`.  The grid `r + 1` after the run's last node is the predecessor `t` of the half-turned
chart and enters only through `hFt`, `hFrt` and `hpredN`, `hpredO`, the predecessor statements of the
entering equation there, which hold on the tangents only: the predecessor need not equal the native
zero model as a matrix, so it may be occupied or a cell start.  No cut at the grid `r + 1` of any original read is used, so `FreeAt` is
not needed at it.  The cuts `cHa` to `cFb'` are needed at `r` only, for all four reads.

**Every node of a run is free.**  A node of a run is a bad pair, and the paper's definition makes it
double free in the actual read and in the source: ``Suppose the current target at grid `j` is bad,
hence double free in both actual and source.''  All four reads are therefore free at each node
including the last, and `freeAt_cuts` supplies the four cuts at `r`.  Only the grid before the run
and the grid after it can be occupied or a cell start; they enter through the predecessor inputs of
the entering equation, never through `head_window_turn`. -/
theorem cells_exit_matrix {F H F' H' : Diagram} {n p w t c₀ M r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hF'e : F' = rotate F) (hH'e : H' = rotate H)
    (hwhole' : cellSchur F' = cellSchur H')
    (hSpan : n + 1 = M * p + w) (hr : 1 ≤ r) (hrt : 1 + t + r = M)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT' : (cellProfile F').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT' : (cellProfile (rotate F')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT' : (cellProfile H').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT' : (cellProfile (rotate H')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hF₁ : IsConnectedSkew F') (hH₁ : IsConnectedSkew H')
    (hp : 0 < p) (ht : 2 ≤ t) (hc₀ : c₀ < t * p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (htw : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile H').2 hHT').normalized)
    (cHr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate H')).2 hHrT').normalized)
    (cF : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile F').2 hFT').normalized)
    (cFr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate F')).2 hFrT').normalized)
    (ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (κH κHr κF κFr : CohField)
    (rH : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile H').2 hHT').normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κH * ρ l)
    (rHr : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate H')).2 hHrT').normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κHr * ρ l)
    (rF : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile F').2 hFT').normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κF * ρ l)
    (rFr : ∀ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate F')).2 hFrT').normalized ⟨c₀, by omega⟩
        (strideWindow htw l) = κFr * ρ l)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT' p w t *ᵥ tdVec w d' hd' ρ = headWin hFT' p w t *ᵥ tdVec w d' hd' ρ)
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT' p w t *ᵥ tdVec w d' hd' ρ = headWin hFrT' p w t *ᵥ tdVec w d' hd' ρ)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O N' O' : H8NativeRead w)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT' p w (1 + t) - headWin hFT' p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N'.zeroModel - O'.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT' p w t *ᵥ tdVec w d' hd' ρ = N'.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT' p w t *ᵥ tdVec w d' hd' ρ = O'.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFm : headWin hFT' p w (1 + t) = N'.zeroModel)
    (hFrm : headWin hFrT' p w (1 + t) = O'.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N'.zeroModel - O'.zeroModel) -
      (headWin hFT' p w 1 - headWin hFrT' p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT' p w 1 - headWin hFT' p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hlast : (headWin hHT' p w (1 + t) - headWin hFT' p w (1 + t)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N'.zeroModel - O'.zeroModel) + connMat ((N'.zeroModel - O'.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0)
    -- the duality of the nodes
    (cHa : HasPhysicalSquareCutBefore H (r * p)) (cHb : HasPhysicalSquareCutBefore H (r * p + (w + 1)))
    (cHa' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p))
    (cHb' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p + (w + 1)))
    (cFa : HasPhysicalSquareCutBefore F (r * p)) (cFb : HasPhysicalSquareCutBefore F (r * p + (w + 1)))
    (cFa' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p))
    (cFb' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p + (w + 1)))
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
    (hΨ : ordinaryCapFrameTurn g' g (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (hD0' : N'.zeroModel - O'.zeroModel = -(N.zeroModel - O.zeroModel)) :
    ((N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *
      (headWin hHT p w r - headWin hFT p w r) = 0 := by
  subst hF'e hH'e
  have hent := cells_entering_matrix hF₁ hH₁ hwhole' hFT' hFrT' hHT' hHrT' hp ht hc₀ hs htw hm cH cHr
    cF cFr ρ hρw κH κHr κF κFr rH rHr rF rFr hpredN hpredO d hd S N' O' hρK hXK hD0K hFt hFrt hFm hFrm
    hcal hΔ hlast
  have hMr : M - r = 1 + t := by omega
  have hrM : r < M := by omega
  have tH := head_window_turn hH hSpan hp hr hrM hHT hHrT cHa cHb cHa' cHb' g g' hgH hhH
  have tF := head_window_turn hF hSpan hp hr hrM hFT hFrT cFa cFb cFa' cFb' g g' hgF hhF
  rw [hMr] at tH tF
  have hXY : ordinaryCapFrameTurn g' g (headWin hHT p w r - headWin hFT p w r) =
      headWin hHrT p w (1 + t) - headWin hFrT p w (1 + t) := by
    rw [ordinaryCapFrameTurn_sub, tH, tF]
  exact exit_of_reflected_entering g' g (N.zeroModel - O.zeroModel) (N'.zeroModel - O'.zeroModel) _ _ _
    (tdVec w d hd ρ) hΨ hD0' (frame_turn_strideDiff g' g d _) hXY hent

end SkewRestorationBash
