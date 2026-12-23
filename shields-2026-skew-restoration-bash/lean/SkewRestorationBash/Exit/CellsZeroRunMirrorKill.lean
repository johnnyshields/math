/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunExit

/-!
# The terminal kill of the half-turned run, from the reflection of the run

`noBadZeroGrids_of_frame_runs_all'` is `noBadZeroGrids_of_frame_runs_all` with the binder `hkillM`
(the terminal kill of the first node of the half-turned run) derived, and
`noBadZeroGrids_of_frame_zero_runs_all'` is `noBadZeroGrids_of_frame_zero_runs_all` with the field
`killMirror` of `ZeroRunTailKill` dropped (`ZeroRunTailFirst`).

The paper reads the terminal kill in the native direction `N` with the wider terminal component
`[w - L, w]` and takes the other edge of the run by reflection:

> The full inverse differences in that direction now kill every input supported on \([w-L,w]\) by
> the terminal block square cuts; conjugation preserves this final-column ideal, and the opposite
> difference is the negative. ... Reflection determines the other full edge.

* **The reflected run is a run of the same reads in the same direction.**  The frame turn
  `Ψ = ordinaryCapFrameTurn` is an anti-automorphism that fixes every lower Toeplitz matrix and
  sends `D_0 = N.zeroModel - O.zeroModel` to `-D_0`, so it sends the entering matrix `K_d` to
  `-K'_d` and the exit matrix `K'_d` to `-K_d` (`frame_turn_runK`, `frame_turn_runK'`) and turns
  the paired Riccati form of a node pair into that of the reversed pair
  (`pairedRiccati_frame_turn`).  The node of `rotate F`, `rotate H` at the reflected grid `M - g` is
  the frame turn of the node at `g` (`head_window_turn`), and the pair sum makes the difference of
  the windows of `H` and `F` at `M - g` minus that turn.  The reversed sequence
  `Z j = -Ψ (X (r + 1 - j))` is therefore `RunDiff` at `b' = M - e`, with the source window the
  native zero model of `N` at every node.
* **Its equations at the shifts `d ≥ L` are the turns of those of the run.**  The entering
  equation of `Z` is the turn of the exit equation of `X` and conversely; the interior and
  same-index equations are exchanged, the corners are fixed, and the ceiling is preserved
  (`reflected_run_ingredients`, `frame_turn_ceiling`, `frame_turn_corner`).  The shifts `d ≥ L`
  need no kill at either edge, so `terminal_kill_of_run_equations` applies to the reflected run in
  the direction `N`, and the pair sum turns its first node into that of the half-turned reads.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity (IsNorm)
open SkewCoframeRigidity.Coframe

section ReflectedRunAlgebra

variable {w : ℕ}

theorem frame_turn_neg_eq (g h : (PowerSeries CohField)ˣ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h (-A) = -ordinaryCapFrameTurn g h A := by
  have := frame_turn_smul g h (-1 : CohField) A
  simpa only [neg_smul, one_smul] using this

theorem frame_turn_two_nsmul (g h : (PowerSeries CohField)ˣ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h (2 • A) = 2 • ordinaryCapFrameTurn g h A := by
  rw [two_nsmul, two_nsmul, frame_turn_add]

theorem toeplitz_conj_ceiling (s u : PowerSeries CohField)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (d : ℕ)
    (hZ : ∀ a b : Fin (w + 1), a.val + d < b.val → Z a b = 0) :
    ∀ a b : Fin (w + 1), a.val + d < b.val →
      (powerSeriesToeplitz w s * Z * powerSeriesToeplitz w u) a b = 0 := by
  have hSZ : ∀ a k : Fin (w + 1), a.val + d < k.val →
      (powerSeriesToeplitz w s * Z) a k = 0 := by
    intro a k hk
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m.val ≤ a.val
    · rw [hZ m k (by omega), mul_zero]
    · simp [power_series_toeplitz_apply, hm]
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkb : b.val ≤ k.val
  · rw [hSZ a k (by omega), zero_mul]
  · simp [power_series_toeplitz_apply, hkb]

/-- The frame turn keeps every vanishing above an offset. -/
theorem frame_turn_ceiling (g h : (PowerSeries CohField)ˣ)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (d : ℕ)
    (hA : ∀ a b : Fin (w + 1), a.val + d < b.val → A a b = 0) :
    ∀ a b : Fin (w + 1), a.val + d < b.val → ordinaryCapFrameTurn g h A a b = 0 := by
  have hT : ∀ a' b' : Fin (w + 1), a'.val + d < b'.val → ordinaryCapTurn A a' b' = 0 := by
    intro a' b' hb'
    change A b'.rev a'.rev = 0
    apply hA
    simp only [Fin.val_rev]
    have := a'.isLt
    have := b'.isLt
    omega
  unfold ordinaryCapFrameTurn
  exact toeplitz_conj_ceiling _ _ _ d hT

/-- The frame turn fixes the top corner. -/
theorem frame_turn_corner (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    ordinaryCapFrameTurn g h A 0 (Fin.last w) = A 0 (Fin.last w) := by
  have := frame_turn_offset_entry g h hg0 hh0 A (ordinaryCapFrameTurn g h A) rfl w
    (fun a b hab => by have := b.isLt; omega) 0 (Fin.last w) (by simp)
  simpa using this.symm


theorem frame_turn_zero_eq (g h : (PowerSeries CohField)ˣ) :
    ordinaryCapFrameTurn g h (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 0 := by
  have := frame_turn_smul g h (0 : CohField) (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
  simpa using this

/-- The entering matrix of a shift is sent to minus the exit matrix by the frame turn. -/
theorem frame_turn_runK (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) {d : ℕ}
    (hd : d < w + 1) (g h : (PowerSeries CohField)ˣ)
    (hΨ : ordinaryCapFrameTurn g h (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel)) :
    ordinaryCapFrameTurn g h (runK N O ρ d) = -runK' N O ρ d := by
  have hΩ : ordinaryCapFrameTurn g h (connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) =
      connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ) := by
    rw [connMat_eq_toeplitz]; exact frame_turn_powerSeriesToeplitz g h _
  rw [runK_of_lt N O ρ hd, runK'_of_lt N O ρ hd, frame_turn_add, frame_turn_anti,
    frame_turn_strideDiff, hΨ, hΩ, Matrix.neg_mul]
  abel

/-- The exit matrix of a shift is sent to minus the entering matrix by the frame turn. -/
theorem frame_turn_runK' (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField) {d : ℕ}
    (hd : d < w + 1) (g h : (PowerSeries CohField)ˣ)
    (hΨ : ordinaryCapFrameTurn g h (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel)) :
    ordinaryCapFrameTurn g h (runK' N O ρ d) = -runK N O ρ d := by
  have hΩ : ordinaryCapFrameTurn g h (connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) =
      connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ) := by
    rw [connMat_eq_toeplitz]; exact frame_turn_powerSeriesToeplitz g h _
  rw [runK_of_lt N O ρ hd, runK'_of_lt N O ρ hd, ordinaryCapFrameTurn_sub, frame_turn_anti,
    frame_turn_strideDiff, hΨ, hΩ, Matrix.mul_neg]
  abel

/-- **The paired Riccati form under the frame turn.** -/
theorem pairedRiccati_frame_turn (g h : (PowerSeries CohField)ˣ)
    (K K' T A B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hK : ordinaryCapFrameTurn g h K = -K') (hK' : ordinaryCapFrameTurn g h K' = -K)
    (hT : ordinaryCapFrameTurn g h T = T) :
    pairedRiccati K K' T (-ordinaryCapFrameTurn g h B) (-ordinaryCapFrameTurn g h A) =
      ordinaryCapFrameTurn g h (pairedRiccati K K' T A B) := by
  unfold pairedRiccati
  rw [frame_turn_add, frame_turn_add, frame_turn_two_nsmul, frame_turn_anti, frame_turn_anti,
    frame_turn_anti, frame_turn_anti, hK, hK', hT]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nsmul_eq_mul, Matrix.mul_assoc]
  abel


/-- **The equations of the reflected run.**  If `Z j = -Ψ (X (r + 1 - j))` is the reflection of the
nodes `X`, the equations of `X` at the shifts `d ≥ L` give those of `Z` at the same shifts: the
entering equation of `Z` is the turn of the exit equation of `X` and conversely, the interior and
same-index Riccati equations are exchanged, and the corner entries are those of `X`. -/
theorem reflected_run_ingredients {L r : ℕ} (g h : (PowerSeries CohField)ˣ)
    (hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) = 1)
    (hh0 : PowerSeries.coeff 0 (h : PowerSeries CohField) = 1)
    (X Z : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (ρ : ℕ → CohField)
    (Kd K'd : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hZ : ∀ i, Z i = -ordinaryCapFrameTurn g h (X (r + 1 - i))) (hX0 : X 0 = 0)
    (hXr : X (r + 1) = 0)
    (hK : ∀ d, d < w → ordinaryCapFrameTurn g h (Kd d) = -K'd d)
    (hK' : ∀ d, d < w → ordinaryCapFrameTurn g h (K'd d) = -Kd d)
    (hent : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → X 1 * Kd d = 0)
    (hexit : ∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0) →
      1 ≤ r → K'd d * X r = 0)
    (hint : ∀ d, L ≤ d → d < w → ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X j) = 0)
    (hsame : ∀ d, L ≤ d → d < w → ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (X (j + 1)) (X (j + 1)) = 0)
    (hcorner : ∀ j ≤ r + 1, X j 0 (Fin.last w) = 0) :
    Z 0 = 0 ∧ Z (r + 1) = 0 ∧
    (∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → Z j a b = 0) →
      1 ≤ r → Z 1 * Kd d = 0) ∧
    (∀ d, L ≤ d → d < w →
      (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → Z j a b = 0) →
      1 ≤ r → K'd d * Z r = 0) ∧
    (∀ d, L ≤ d → d < w → ∀ j, 1 ≤ j → j < r → pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (Z (j + 1)) (Z j) = 0) ∧
    (∀ d, L ≤ d → d < w → ∀ j ≤ r, pairedRiccati (Kd d) (K'd d)
      (ordinaryStrideShift CohField (w + 1) d - ρ d • ordinaryStrideShift CohField (w + 1) w)
      (Z (j + 1)) (Z (j + 1)) = 0) ∧
    (∀ j ≤ r + 1, Z j 0 (Fin.last w) = 0) := by
  have hXinv : ∀ j ≤ r + 1, X j = -ordinaryCapFrameTurn g h (Z (r + 1 - j)) := by
    intro j hj
    rw [hZ, show r + 1 - (r + 1 - j) = j by omega, frame_turn_neg_eq, frame_turn_frame_turn,
      neg_neg]
  have hceil : ∀ d, (∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → Z j a b = 0) →
      ∀ j ≤ r + 1, ∀ a b : Fin (w + 1), a.val + (d + 1) ≤ b.val → X j a b = 0 := by
    intro d hz j hj a b hab
    rw [hXinv j hj, Matrix.neg_apply]
    have := frame_turn_ceiling g h (Z (r + 1 - j)) d
      (fun a b hab => hz _ (by omega) a b (by omega)) a b (by omega)
    rw [this, neg_zero]
  have hZ0 : Z 0 = 0 := by
    rw [hZ, show r + 1 - 0 = r + 1 by omega, hXr, frame_turn_zero_eq, neg_zero]
  have hZr : Z (r + 1) = 0 := by
    rw [hZ, show r + 1 - (r + 1) = 0 by omega, hX0, frame_turn_zero_eq, neg_zero]
  refine ⟨hZ0, hZr, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hLd hdw hz hr1
    have hx := hexit d hLd hdw (hceil d hz) hr1
    have h2 := congrArg (ordinaryCapFrameTurn g h) hx
    rw [frame_turn_anti, hK' d hdw, frame_turn_zero_eq] at h2
    rw [Matrix.mul_neg, neg_eq_zero] at h2
    rw [hZ 1, show r + 1 - 1 = r by omega, Matrix.neg_mul, h2, neg_zero]
  · intro d hLd hdw hz hr1
    have hx := hent d hLd hdw (hceil d hz) hr1
    have h2 := congrArg (ordinaryCapFrameTurn g h) hx
    rw [frame_turn_anti, hK d hdw, frame_turn_zero_eq, Matrix.neg_mul, neg_eq_zero] at h2
    rw [hZ r, show r + 1 - r = 1 by omega, Matrix.mul_neg, h2, neg_zero]
  · intro d hLd hdw i hi1 hir
    have hI := hint d hLd hdw (r - i) (by omega) (by omega)
    rw [hZ (i + 1), hZ i, show r + 1 - (i + 1) = r - i by omega,
      show r + 1 - i = r - i + 1 by omega,
      pairedRiccati_frame_turn g h _ _ _ _ _ (hK d hdw) (hK' d hdw)
        (frame_turn_strideDiff g h d (ρ d)), hI, frame_turn_zero_eq]
  · intro d hLd hdw j hj
    rw [hZ (j + 1), show r + 1 - (j + 1) = r - j by omega]
    by_cases hjr : j = r
    · subst hjr
      rw [Nat.sub_self, hX0, frame_turn_zero_eq, neg_zero]
      simp [pairedRiccati]
    · have hI := hsame d hLd hdw (r - j - 1) (by omega)
      rw [show r - j - 1 + 1 = r - j by omega] at hI
      rw [pairedRiccati_frame_turn g h _ _ _ _ _ (hK d hdw) (hK' d hdw)
        (frame_turn_strideDiff g h d (ρ d)), hI, frame_turn_zero_eq]
  · intro j hj
    rw [hZ j, Matrix.neg_apply, frame_turn_corner g h hg0 hh0, hcorner _ (by omega), neg_zero]

end ReflectedRunAlgebra

set_option maxHeartbeats 6400000 in
-- The run theorem's own body plus the reflected-run kill, elaborated as one declaration.
/-- **`noBadZeroGrids_of_frame_runs_all` with the terminal kill of the half-turned run derived.**
The binder `hkillM` of the run theorem is the terminal kill, at the first node of the half-turned
run, of the window difference of the half-turned reads.  It follows from the equations of the run at
the shifts `d ≥ L` read at the reflected nodes in the direction `N`, which need no kill. -/
theorem noBadZeroGrids_of_frame_runs_all' {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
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
    {L : ℕ} (hboards : ZeroRunBoardFacts D.N D.O L) :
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
  -- the exit equation of a run with `e + 2 ≤ M`, from the last-column input of the turned node
  have hexitFar : e + 2 ≤ span C → ∀ d (hd : d < η.width + 1),
      (headWin hHrT η.period.toNat η.width (1 + (span C - e)) -
          headWin hFrT η.period.toNat η.width (1 + (span C - e))) *ᵥ
        (((ordinaryStrideShift CohField (η.width + 1) d - ρ0 ⟨d, hd⟩ •
            ordinaryStrideShift CohField (η.width + 1) η.width) *
            (D.O.zeroModel - D.N.zeroModel) +
          connMat ((D.O.zeroModel - D.N.zeroModel) *ᵥ tdVec η.width d hd ρ0)) *ᵥ
          (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField)) = 0 →
      runK' D.N D.O ρ0 d * RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1) = 0 :=
        by
    intro hel2 d hd hl
    have hr1 : 1 ≤ e - 1 := by omega
    have hRD : b + (e - b - 1) = e - 1 := by omega
    rw [runDiff_last hFT hHT hR, hRD, runK'_of_lt _ _ _ hd]
    exact exit_far_of_facts hη hph hq hC hC2 hdisc hintne hH hwhole hC2' hdisc' hintne' hwhole'
      D Dm hOne hOneM (t := span C - e) (r := e - 1) hr1 (by omega) (by omega) hFT hFrT hHT hHrT h1f
      (hnode (e - 1) (by omega) (by omega))
      (notBad_reflected hη hph hq hC hH hwhole D (by omega) (by omega) hFT hFrT hHT hHrT hne)
      hdef (hzF (e - 1) (by omega) (by omega)) (hzFr (e - 1) (by omega) (by omega))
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
    · exact hexitFar (by omega) d (by omega) (by
        have := hlastX d (by omega) hLd
        rw [this, Matrix.mulVec_zero])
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
  -- the entering equation of the run at the shifts `d ≥ L`, which needs no kill
  have hentGe : ∀ d, L ≤ d → d < η.width →
      (∀ j ≤ (e - b - 1) + 1, ∀ a c : Fin (η.width + 1), a.val + (d + 1) ≤ c.val →
        RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) j a c = 0) → 1 ≤ e - b - 1 →
      RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) 1 * runK D.N D.O ρ0 d = 0 := by
    intro d hLd hdw _ hR'
    by_cases hb0 : b = 0
    · subst hb0
      exact first_defect_entering hR' hFT hHT D.N D.O D.O.gauge D.N.gauge _ hgT hD0.2.2 hdef d
    · refine hentG (by omega) d (by omega) ?_
      rw [hlastE d (by omega) hLd, Matrix.mulVec_zero]
  -- the terminal kill at the first node of the reflected run
  have hkillZ : e < span C → 0 < L →
      TerminalKill L (RunDiff hFT hHT η.period.toNat η.width (span C - e) (e - b - 1) 1) := by
    intro hel hL0'
    obtain hL | ⟨s, hsw, hs1, hlr, hz, hne, hLs⟩ := hboards.cases'
    · omega
    · have hSpanC := frame_span_eq hη.1 hC hFT
      have hFr' : IsConnectedSkew (rotate (η.compose C)) := isConnectedSkew_rotate hF
      have hHr' : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
      have hwn2 : η.width ≤ n := by omega
      have hFrrT : (cellProfile (rotate (rotate (η.compose C)))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
        rw [SkewGluing.rotate_rotate]; exact hFT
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
      have hgH := padded_gauge_of_whole hHT hwn2 D.N.gauge (D.readH.gauge hHT).1
      have hhH := padded_gauge_rotate hH hHT hHrT hwn2 D.O.gauge (D.readHr.gauge hHrT).1
      have hgF := padded_gauge_of_whole hFT hwn2 D.N.gauge (D.readF.gauge hFT).1
      have hhF := padded_gauge_rotate hF hFT hFrT hwn2 D.O.gauge (D.readFr.gauge hFrT).1
      have hFrcoef : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile (rotate (rotate
          (η.compose C)))).2 hFrrT).coefficients k =
          PowerSeries.coeff k (D.N.gauge : PowerSeries CohField) := by
        intro k hk
        rw [congrFun (wholeCap_coeff_congr SkewGluing.rotate_rotate hFrrT hFT) k]
        exact (D.readF.gauge hFT).1 k hk
      have hgFr := padded_gauge_of_whole hFrT hwn2 D.O.gauge (D.readFr.gauge hFrT).1
      have hhFr := padded_gauge_rotate hFr' hFrT hFrrT hwn2 D.N.gauge hFrcoef
      -- the half-turn of the windows at a node, and the source window at the reflected grid
      have hturn : ∀ g, b < g → g ≤ b + (e - b - 1) →
          ordinaryCapFrameTurn D.O.gauge D.N.gauge (headWin hHT η.period.toNat η.width g) =
            headWin hHrT η.period.toNat η.width (span C - g) ∧
          ordinaryCapFrameTurn D.O.gauge D.N.gauge (headWin hFT η.period.toNat η.width g) =
            headWin hFrT η.period.toNat η.width (span C - g) ∧
          headWin hFT η.period.toNat η.width (span C - g) = D.N.zeroModel := by
        intro g hg1 hg2
        obtain ⟨fH, fHr, fF, fFr⟩ := hnode g hg1 hg2
        have hgM : g < span C := by omega
        have hrp : 0 < g * η.period.toNat := Nat.mul_pos (by omega) hp0
        have mir : ∀ X : Diagram, IsConnectedSkew X →
            span X = span C * η.period.toNat + η.width →
            FreeAt X η.period.toNat η.width g →
            HasPhysicalSquareCutBefore (rotate X) ((span C - g) * η.period.toNat) ∧
              HasPhysicalSquareCutBefore (rotate X)
                ((span C - g) * η.period.toNat + (η.width + 1)) := by
          intro X hX hsX hfX
          obtain ⟨c1, c2⟩ := freeAt_cuts (by omega : 1 ≤ g) hfX
          obtain ⟨m1, m2⟩ := cut_rotate_mirror hX hsX hgM.le hrp
          exact ⟨m1 c2, m2 c1⟩
        have cutsOf : ∀ X : Diagram, FreeAt X η.period.toNat η.width g →
            HasPhysicalSquareCutBefore X (g * η.period.toNat) ∧
              HasPhysicalSquareCutBefore X (g * η.period.toNat + (η.width + 1)) :=
          fun X h => freeAt_cuts (by omega) h
        have tH := head_window_turn hH hSpanC hp0 (by omega) hgM hHT hHrT (cutsOf H fH).1
          (cutsOf H fH).2 (mir H hH sH fH).1 (mir H hH sH fH).2 D.N.gauge D.O.gauge hgH hhH
        have tF := head_window_turn hF hSpanC hp0 (by omega) hgM hFT hFrT (cutsOf _ fF).1
          (cutsOf _ fF).2 (mir _ hF sF fF).1 (mir _ hF sF fF).2 D.N.gauge D.O.gauge hgF hhF
        have tFr := head_window_turn hFr' (n := n) (M := span C) (w := η.width) hSpanC hp0
          (by omega) hgM hFrT hFrrT (cutsOf _ fFr).1 (cutsOf _ fFr).2 (mir _ hFr' sFr fFr).1
          (mir _ hFr' sFr fFr).2 D.O.gauge D.N.gauge hgFr hhFr
        refine ⟨tH, tF, ?_⟩
        have e1 : headWin hFrrT η.period.toNat η.width (span C - g) = D.N.zeroModel := by
          rw [← tFr, hzFr g hg1 hg2]; exact frame_turn_zeroModel_swap D.N D.O D.pd.hturnZ
        exact (headWin_congr SkewGluing.rotate_rotate hFrrT hFT _ _ _).symm.trans e1
      -- the difference of the windows at the reflected grid is minus the turn of that at the node
      have hnodeRefl : ∀ g, b < g → g ≤ b + (e - b - 1) →
          headWin hHT η.period.toNat η.width (span C - g) -
              headWin hFT η.period.toNat η.width (span C - g) =
            -ordinaryCapFrameTurn D.O.gauge D.N.gauge (headWin hHT η.period.toNat η.width g -
              headWin hFT η.period.toNat η.width g) := by
        intro g hg1 hg2
        have hgM : g < span C := by omega
        have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT
          (grid_fit hη.1 hC hFT (span C - g) (by omega))
        rw [ordinaryCapFrameTurn_sub, (hturn g hg1 hg2).1, (hturn g hg1 hg2).2.1]
        rw [← sub_eq_zero] at hsum ⊢
        rw [← hsum]
        abel
      -- the reflected run
      have hZ : ∀ i, RunDiff hFT hHT η.period.toNat η.width (span C - e) (e - b - 1) i =
          -ordinaryCapFrameTurn D.O.gauge D.N.gauge
            (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1) (e - b - 1 + 1 - i)) := by
        intro i
        by_cases hi : 1 ≤ i ∧ i ≤ e - b - 1
        · rw [runDiff_apply hi.1 hi.2, runDiff_apply (by omega) (by omega)]
          rw [show b + (e - b - 1 + 1 - i) = e - i by omega]
          have := hnodeRefl (e - i) (by omega) (by omega)
          rw [show span C - e + i = span C - (e - i) by omega]
          exact this
        · have h1 : ¬ (1 ≤ e - b - 1 + 1 - i ∧ e - b - 1 + 1 - i ≤ e - b - 1) := by omega
          simp only [RunDiff, hi, h1, ↓reduceIte, frame_turn_zero_eq, neg_zero]
      have hp2 : PowerSeries.coeff 0 (D.O.gauge : PowerSeries CohField) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact D.pdR.hg0
      have hp1 : PowerSeries.coeff 0 (D.N.gauge : PowerSeries CohField) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact D.pd.hg0
      obtain ⟨hZ0, hZr, hentZ, hexitZ, hintZ, hsameZ, hcornerZ⟩ :=
        reflected_run_ingredients (L := L) (r := e - b - 1) D.O.gauge D.N.gauge hp2 hp1
          (RunDiff hFT hHT η.period.toNat η.width b (e - b - 1))
          (RunDiff hFT hHT η.period.toNat η.width (span C - e) (e - b - 1)) (runRho ρ0)
          (runK D.N D.O ρ0) (runK' D.N D.O ρ0) hZ (by simp [RunDiff]) (by simp [RunDiff])
          (fun d hd => frame_turn_runK D.N D.O ρ0 (by omega) _ _ hD0.2.2)
          (fun d hd => frame_turn_runK' D.N D.O ρ0 (by omega) _ _ hD0.2.2)
          (fun d hLd hdw hceil hR' => hentGe d hLd hdw hceil hR')
          (fun d hLd hdw hceil hR' => hexitGe hel d hLd hdw hceil hR')
          (fun d hLd hdw j h1 h2 => hrint d hdw j h1 h2)
          (fun d hLd hdw j h1 => hrsame d hdw j h1) hrcorner
      have hk := terminal_kill_of_run_equations (F := η.compose C) (H := H) (n := n)
        (p := η.period.toNat) (w := η.width) (L := L) (s := s) (r := e - b - 1)
        (fun j => (span C - e) + j) (runRho ρ0) (runK D.N D.O ρ0) (runK' D.N D.O ρ0)
        (by omega) hL0' (by omega) hs1 hp0 hH hF hHT hFT
        (fun k hk => by
          rw [← congrFun (whole_cap_coefficients_eq hHT) k,
            ← congrFun (whole_cap_coefficients_eq hFT) k, (D.readH.gauge hHT).1 k (by omega),
            (D.readF.gauge hFT).1 k (by omega)])
        (by
          rw [← congrFun (whole_cap_coefficients_eq hHT) 0, (D.readH.gauge hHT).1 0 (Nat.zero_le _),
            PowerSeries.coeff_zero_eq_constantCoeff_apply, D.pd.hg0])
        D.N hlr hz hne D.pd.hg0 (D.readH.gauge hHT).1 (D.readF.gauge hFT).1
        (RunDiff hFT hHT η.period.toNat η.width (span C - e) (e - b - 1))
        hZ0 hZr
        (fun j h1 h2 => by simp [RunDiff, h1, h2])
        hentZ hexitZ hintZ hsameZ hcornerZ
        (fun j h1 h2 => grid_fit hη.1 hC hFT _ (by omega))
        (fun j h1 h2 => by omega)
        (fun j h1 h2 => by
          have hh := (hnode (e - j) (by omega) (by omega)).2.1
          have := freeAt_rotate hHr' sHr hp0 (by omega : 1 ≤ e - j)
            (by omega : e - j + 2 ≤ span C) hh
          rw [SkewGluing.rotate_rotate, show span C - (e - j) = (span C - e) + j by omega] at this
          exact this)
        (fun j h1 h2 => by
          have hh := (hnode (e - j) (by omega) (by omega)).2.2.2
          have := freeAt_rotate hFr' sFr hp0 (by omega : 1 ≤ e - j)
            (by omega : e - j + 2 ≤ span C) hh
          rw [SkewGluing.rotate_rotate, show span C - (e - j) = (span C - e) + j by omega] at this
          exact this)
        (fun j h1 h2 => by
          have := (hturn (e - j) (by omega) (by omega)).2.2
          rwa [show span C - (e - j) = (span C - e) + j by omega] at this)
        (fun j h1 h2 i => by
          have hg := hzz (e - j) (by omega) (by omega)
          have hMg : (span C - e) + j = span C - (e - j) := by omega
          rw [hMg]
          have hcast : (((span C - (e - j) : ℕ)) : ℤ) = (span C : ℤ) - ((e - j : ℕ) : ℤ) := by
            have : e - j ≤ span C := by omega
            push_cast [Nat.cast_sub this]; ring
          have bX : Xw C (((span C - (e - j) : ℕ)) : ℤ) = 0 := by
            rw [hcast, ← Yw_rotate_eq hC (k := ((e - j : ℕ) : ℤ)) (by positivity)
              (by exact_mod_cast (by omega : e - j ≤ span C))]
            exact hg.2.2.2
          have bY : Yw C (((span C - (e - j) : ℕ)) : ℤ) = 0 := by
            rw [hcast, ← Xw_rotate_eq hC (k := ((e - j : ℕ) : ℤ)) (by positivity)
              (by exact_mod_cast (by omega : e - j ≤ span C))]
            exact hg.2.2.1
          exact source_zero_words hη hph hq hC (by omega) (by omega) D.N D.tableZ bX bY i)
      exact hk 1 le_rfl hR
  -- the terminal kill of the first node of the half-turned run
  have hkM : e < span C → 0 < L →
      TerminalKill L
        (headWin hHrT η.period.toNat η.width (1 + (span C - e)) -
          headWin hFrT η.period.toNat η.width (1 + (span C - e))) := by
    intro hel hL0'
    have hk := hkillZ hel hL0'
    rw [runDiff_one hFT hHT (by omega : 1 ≤ e - b - 1)] at hk
    have hsum := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT
      (grid_fit hη.1 hC hFT (1 + (span C - e)) (by omega))
    have hneg : headWin hHrT η.period.toNat η.width (1 + (span C - e)) -
        headWin hFrT η.period.toNat η.width (1 + (span C - e)) =
        -(headWin hHT η.period.toNat η.width (1 + (span C - e)) -
          headWin hFT η.period.toNat η.width (1 + (span C - e))) := by
      rw [← sub_eq_zero] at hsum ⊢
      rw [← hsum]
      abel
    intro u hu
    rw [hneg, Matrix.neg_mulVec, hk u hu, neg_zero]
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
        · have hkM' := hkM hel (by omega)
          rw [show span C - e = 1 by omega] at hkM'
          exact kill_Kd_last_col _ _ hkM' h0w' hsupp' ρ0 d hd
      · refine hexitFar (by omega) d (by omega) ?_
        by_cases hLd : L ≤ d
        · rw [hlastX d (by omega) hLd, Matrix.mulVec_zero]
        · exact kill_Kd_last_col _ _ (hkM hel (by omega)) h0w' hsupp' ρ0 d (by omega)
    · exact hexitLast (by omega)
  exact ⟨runRho ρ0, runK D.N D.O ρ0, runK' D.N D.O ρ0, hent', hexit', hrint, hrsame, hrcorner⟩


/-- **The inputs of the zero-run theorem that are not derived from the frame, for the native
direction `N` of width `L`.**  `ZeroRunTailKill` without its `killMirror` field, which
`noBadZeroGrids_of_frame_runs_all'` derives. -/
structure ZeroRunTailFirst {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ} {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameData η s t C H) (L : ℕ) :
    Prop where
  firstHead : ∀ {n : ℕ} (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
    FourFreeAt (η.compose C) H η.period.toNat η.width 1 → 1 < span C →
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat
  firstFree : ∀ {n : ℕ} (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (b e : ℕ),
    IsMaximalZeroRun (hη.1.isConnectedSkew_compose hC) hFT hHT b e → 1 ≤ b →
    FourFreeAt (η.compose C) H η.period.toNat η.width 1

/-- **The zero-bit grid statement of a frame, with the terminal data of the native zero boards, the
exit equations and the terminal kill of the half-turned run derived.**
`noBadZeroGrids_of_frame_zero_runs_all` with `ZeroRunTailKill` replaced by `ZeroRunTailFirst`. -/
theorem noBadZeroGrids_of_frame_zero_runs_all' {η : MarkedInner} (hη : η.IsLegalNonempty)
    {s t : ℤ} (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (hw : 0 < η.width)
    (D : CellsFrameData η s t C H) (hC2 : 2 ≤ C.card) (hdisc : HasDiscreteInterior C)
    (hintne : (SkewRibbonPeriod.interior C).Nonempty)
    (hC2' : 2 ≤ (rotate C).card) (hdisc' : HasDiscreteInterior (rotate C))
    (hintne' : (SkewRibbonPeriod.interior (rotate C)).Nonempty)
    (hwhole' : cellSchur (η.rotate.compose (rotate C)) = cellSchur (rotate H))
    (Dm : CellsFrameData η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hOne : NoBadOneAt' η s t C H)
    (hOneM : NoBadOneAt' η.rotate (η.widthZ - t) (η.widthZ - s) (rotate C) (rotate H))
    (hspan : SpanningZeroWindows D)
    (T : ∀ {L : ℕ}, ZeroRunBoardFacts D.N D.O L → ZeroRunTailFirst hη hC hH D L)
    (Tm : ∀ {L : ℕ}, ZeroRunBoardFacts Dm.N Dm.O L →
      ZeroRunTailFirst hη.rotate (isConnectedSkew_rotate hC) (isConnectedSkew_rotate hH) Dm L) :
    NoBadZeroGrids η C H := by
  by_cases hc : D.N.zero.physicalInverse 0 (Fin.last η.width) = 0
  swap
  · exact hspan hc
  have hc' : D.O.zero.physicalInverse 0 (Fin.last η.width) = 0 := by
    rw [← zero_corner_eq_of_frame D]; exact hc
  rcases zeroRunBoardFacts_dichotomy D.N D.O hc hc' with ⟨L, hL⟩ | ⟨L, hL⟩
  · have tl := T hL
    exact noBadZeroGrids_of_frame_runs_all' hη hph hq hC hH hwhole hw D hC2 hdisc hintne hC2' hdisc'
      hintne' hwhole' Dm hOne hOneM tl.firstHead tl.firstFree hL
  · have hLm := ZeroRunBoardFacts.mirror D Dm hL
    have tl := Tm hLm
    have e1 : η.rotate.widthZ - (η.widthZ - s) = s := by rw [MarkedInner.widthZ_rotate]; ring
    have e2 : η.rotate.widthZ - (η.widthZ - t) = t := by rw [MarkedInner.widthZ_rotate]; ring
    have hwhole'' : cellSchur (η.rotate.rotate.compose (rotate (rotate C))) =
        cellSchur (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hwhole
    have hOne'' : NoBadOneAt' η.rotate.rotate (η.rotate.widthZ - (η.widthZ - s))
        (η.rotate.widthZ - (η.widthZ - t)) (rotate (rotate C)) (rotate (rotate H)) := by
      rw [MarkedInner.rotate_rotate, e1, e2, SkewGluing.rotate_rotate, SkewGluing.rotate_rotate]
      exact hOne
    have key : NoBadZeroGrids η.rotate (rotate C) (rotate H) :=
      @noBadZeroGrids_of_frame_runs_all' η.rotate hη.rotate _ _ (hη.isPhases_rotate hph)
      (by rwa [MarkedInner.period_rotate]) _ _ (isConnectedSkew_rotate hC)
      (isConnectedSkew_rotate hH)
      hwhole' (by rwa [MarkedInner.width_rotate]) Dm hC2' hdisc' hintne'
      (by rw [SkewGluing.rotate_rotate]; exact hC2)
      (by rw [SkewGluing.rotate_rotate]; exact hdisc)
      (by rw [SkewGluing.rotate_rotate]; exact hintne) hwhole'' D.mirrorMirror hOneM hOne''
      tl.firstHead tl.firstFree _ hLm
    exact noBadZeroGrids_of_rotate hη hC hH hwhole key

end SkewRestorationBash
