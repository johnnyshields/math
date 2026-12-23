/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedETO

/-!
# The turned defect is the negative of the forward defect

At an all-east one-tail entrance with `M ≥ 2`, the first-row-removed difference of the first band
and the cap window of the turned reading is the negative of that of the forward reading.  The
source windows differ from the cap window only in the first row, and the paired window sums of the
mate and of the source agree.

The paper (`rs:interior-cap-separation`): "Decomposing \(A_\sigma=e_0(e_0^{\mathsf T}A_\sigma)
+E_\sigma\) gives \(E_+=-E_-\) by the exact paired sum."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The turned defect is minus the forward defect.** -/
theorem all_east_turned_defect_neg {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D) :
    dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) =
      -dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨c, hcR, hc0, hcw, hfalse, -, htrue, h6, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have hpos : 0 < p := by omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have h3p : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM3
  have fit : ∀ k, k ≤ 1 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    omega
  have conv : ∀ (σ : Bool) (k : ℕ), k * p + (w + 1) ≤ N + 1 →
      oneTailBand (f σ) p w k =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ) (k * p) w := by
    intro σ k hk
    cases σ
    · exact (padWin_eq_band_false hF hNF hFTop hk).symm
    · exact (padWin_eq_band_true hF hNF hFTop hk).symm
  have sf1 : oneTailBand (f false) p w 1 = oneTailBand (f false) p w 0 := by
    rw [conv false 1 (fit 1 (by omega)), conv false 0 (fit 0 (by omega))]
    exact hfalse 1 one_pos (by omega)
  have st0 : ∀ a b : Fin (w + 1), a ≠ 0 →
      oneTailBand (f true) p w 1 a b = oneTailBand (f true) p w 0 a b := by
    intro a b hab
    rw [conv true 1 (fit 1 (by omega)), conv true 0 (fit 0 (by omega))]
    exact (h6 a b hab).symm
  have hwsum : ∀ j, j * p + (w + 1) ≤ N + 1 →
      oneTailBand (h false) p w j + oneTailBand (h true) p w j =
        oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hB1 := hwsum 1 (fit 1 (by omega))
  have hB0 := hwsum 0 (fit 0 (by omega))
  ext i j
  by_cases hi : i = 0
  · simp [dropFirstRow, hi, Matrix.of_apply]
  · have h1 := congrFun (congrFun hB1 i) j
    have h0 := congrFun (congrFun hB0 i) j
    simp only [Matrix.add_apply] at h1 h0
    have e1 : oneTailBand (f false) p w 1 i j = oneTailBand (f false) p w 0 i j := by rw [sf1]
    have e2 := st0 i j hi
    simp only [dropFirstRow, Matrix.of_apply, hi, ↓reduceIte, Matrix.neg_apply, Matrix.sub_apply]
    linear_combination h1 - h0 + e1 + e2

end SkewRestorationBash
