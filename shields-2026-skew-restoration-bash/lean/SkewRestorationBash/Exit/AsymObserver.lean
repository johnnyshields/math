/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymEndpointPhysical
import SkewRestorationBash.Exit.AsymEndpointPair

/-!
# The observer identity of the two actual caps

For every physical high input `h_(M p + q)`, `0 ≤ q < w`, the sum over the two readings of the
terminal-by-first path edge `B_M T_q B_0 + B_M 𝒲_q - 𝒲_q B_0` of the mate equals that of the
source.  Here `B_0` is the first block of width `w + 1`, `B_M` the terminal block of width `w`,
`T_q` the `w × (w + 1)` shift and `𝒲_q` the rectangular Toeplitz block of the driver column.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The terminal-by-first path edge of one reading. -/
noncomputable def observerEdge {n : ℕ} (D : NoTailRead n) (ell w q : ℕ)
    (ha : 0 + (w + 1) ≤ n + 1) (hb : 0 + ell + w ≤ n + 1) (u : Fin (n + 1)) :
    Matrix (Fin w) (Fin (w + 1)) CohField :=
  D.Q.submatrix (strideWindow hb) (strideWindow hb) * rectShift CohField w (w + 1) q *
      D.Q.submatrix (strideWindow ha) (strideWindow ha) +
    D.Q.submatrix (strideWindow hb) (strideWindow hb) *
      rectConn (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (ell + r)) w (w + 1) -
    rectConn (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (ell + r)) w (w + 1) *
      D.Q.submatrix (strideWindow ha) (strideWindow ha)

/-- **The observer identity of the two actual caps.** -/
theorem observer_identity {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hM : 0 < M) (hwp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (q : ℕ) (hq : q < w)
    (ha : 0 + (w + 1) ≤ N + 1) (hb : 0 + M * p + w ≤ N + 1)
    (u : Fin (N + 1)) (hu : u.val = M * p + q) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    observerEdge (h false) (M * p) w q ha hb u + observerEdge (h true) (M * p) w q ha hb u =
      observerEdge (f false) (M * p) w q ha hb u + observerEdge (f true) (M * p) w q ha hb u := by
  intro f h
  have hp0 : 0 < p := by omega
  have hMp : 0 < M * p := Nat.mul_pos hM hp0
  have hpair := endpoint_differentiated_pair hF hH hs hNF hNH hN hw hM hwp (M * p + q)
  -- the index maps of the pair identity are the stride windows
  have hr : (fun i : Fin w => (⟨M * p + i.val, by have := i.isLt; omega⟩ : Fin (N + 1))) =
      strideWindow hb := by
    funext i; apply Fin.ext; change M * p + i.val = 0 + M * p + i.val; omega
  have hl : (fun j : Fin (w + 1) => (⟨j.val, by
        have := j.isLt
        have h1 : p ≤ M * p := by nlinarith
        omega⟩ : Fin (N + 1))) = strideWindow ha := by
    funext j; apply Fin.ext; change j.val = 0 + j.val; omega
  simp only [hr, hl] at hpair
  have proj : ∀ D : NoTailRead N, HasPhysicalSquareCutBefore D.diagram (M * p) →
      (matrixDerivative (rawLetterDerivation (M * p + q)) D.Q).submatrix
        (strideWindow hb) (strideWindow ha) = observerEdge D (M * p) w q ha hb u := by
    intro D hc
    have := endpoint_project_physical D.diagram D.top (a := 0) (da := w + 1) (db := w)
      (ell := M * p) (q := q) (by omega) ha hb (by omega) (by omega) (by omega)
      (fun i => ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩) hc
    have hu' : (⟨M * p + q, by omega⟩ : Fin (N + 1)) = u := Fin.ext hu.symm
    rw [hu'] at this
    exact this
  rw [← proj (h false) (ch.1 M hM le_rfl), ← proj (h true) (chr.1 M hM le_rfl),
    ← proj (f false) (cf.1 M hM le_rfl), ← proj (f true) (cfr.1 M hM le_rfl)]
  exact hpair

/-- The first block of a reading is its `oneTailBand` at the stride `j = 0`. -/
theorem first_block_eq_oneTailBand {n : ℕ} (D : NoTailRead n) (p w : ℕ)
    (ha : 0 + (w + 1) ≤ n + 1) :
    D.Q.submatrix (strideWindow ha) (strideWindow ha) = oneTailBand D p w 0 := by
  unfold oneTailBand noTailWindow
  rw [dite_eq_left (by simpa using ha)]
  ext i j
  simp only [Matrix.submatrix_apply]
  congr 1 <;> apply Fin.ext <;> simp [strideWindow]

/-- **The observer identity with the first block as the band at `j = 0`.** -/
theorem observer_identity_band {F H : Diagram} {N M p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hw : 0 < w)
    (hM : 0 < M) (hwp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (q : ℕ) (hq : q < w)
    (ha : 0 + (w + 1) ≤ N + 1) (hb : 0 + M * p + w ≤ N + 1)
    (u : Fin (N + 1)) (hu : u.val = M * p + q) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let E (D : NoTailRead N) : Matrix (Fin w) (Fin (w + 1)) CohField :=
      D.Q.submatrix (strideWindow hb) (strideWindow hb) * rectShift CohField w (w + 1) q *
          oneTailBand D p w 0 +
        D.Q.submatrix (strideWindow hb) (strideWindow hb) *
          rectConn (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (M * p + r)) w (w + 1) -
        rectConn (fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (M * p + r)) w (w + 1) *
          oneTailBand D p w 0
    E (h false) + E (h true) = E (f false) + E (f true) := by
  intro f h E
  have := observer_identity hF hH hs hNF hNH hN hw hM hwp cf cfr ch chr q hq ha hb u hu
  simp only [observerEdge, first_block_eq_oneTailBand _ p w ha] at this
  exact this

end SkewRestorationBash
