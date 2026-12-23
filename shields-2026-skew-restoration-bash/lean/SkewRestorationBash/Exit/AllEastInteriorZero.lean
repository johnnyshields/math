/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CommutantOfETO
import SkewRestorationBash.Exit.FlagReconstructionNoTail
import SkewRestorationBash.Exit.MateRowZero

/-!
# The all-east interior defect vanishes from upper-triangle stationarity

At an all-east one-tail entrance with `M ≥ 3`, the interior marked bands of each reading are equal
at the first two grids as soon as they agree on and above the diagonal (flag reconstruction), and
the row `0` of `D = Z_f - Z_t` has no entry above the terminal span
(`mate_band_difference_row_zero`).
With these two derived, `all_east_interior_E_zero` has only the upper-triangle stationarity and the
two pivots of the short commutant test as inputs.

The paper (`rs:interior-cap-separation`): "Use the already literal actual stationary \(Z_\sigma\) on
all internal marked windows ... By \cref{subsec:private-suffix-e30} the actual row-zero of \(D\)
has highest nonzero input \(d\)".

**Conditional on** `hup`, the upper-triangle stationarity of each reading at the grids `1` and `2`
(the paper's stationarity of the changes on and above the diagonal), and on the pivots
`D_{0,d} ≠ 0`, `D_{c,w} ≠ 0`, which this module does not derive.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The all-east interior defect vanishes.**  For the terminal start `c` of the source, if the two
pivots hold and `c ≤ w - c`, the first-row-removed difference of the first band and the cap window
of the forward reading is zero. -/
theorem all_east_interior_E_zero_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) (hM3 : 3 ≤ span χ.D)
    (hup : ∀ (σ : Bool) (x y : Fin (χ.ω.width + 1)), x ≤ y →
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 x y =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2 x y) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0
          ⟨χ.ω.width - c.val, by omega⟩ ≠ 0 →
        (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
          ⟨c.val, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0 →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  classical
  obtain ⟨c, -, hc0, hcw, hrow⟩ := mate_band_difference_row_zero hχ hW hHH hI hph hshort hF hNF
    hFTop
    hH hs hNH hHTop hAE
  refine ⟨c, hc0, hcw, fun hcd hD0d hDcw => ?_⟩
  have hdd : ∀ b : Fin (χ.ω.width + 1), χ.ω.width - c.val < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0 :=
    fun b hb => hrow 1 (by omega) (by omega) b hb
  have hcc : c.val + (χ.ω.width - c.val) = χ.ω.width := by omega
  clear hrow
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h3p : 3 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM3
  have h1 : 1 * p + (w + 1) ≤ N + 1 := by omega
  have h2 : 2 * p + (w + 1) ≤ N + 1 := by omega
  have hcuts : ∀ σ : Bool,
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH σ).diagram (1 * p) ∧
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH σ).diagram (1 * p + (w + 1)) ∧
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH σ).diagram (2 * p) ∧
      HasPhysicalSquareCutBefore (oneTailOriginalRead H hH hNH σ).diagram (2 * p + (w + 1)) := by
    intro σ
    have g : OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH σ).diagram (span χ.D) p w := by
      cases σ
      · exact cH
      · exact cHr
    exact ⟨g.1 1 (by omega) (by omega),
      by simpa [Nat.add_assoc] using g.2 1 (by omega),
      g.1 2 (by omega) (by omega),
      by simpa [Nat.add_assoc] using g.2 2 (by omega)⟩
  have hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) p w 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) p w 2 := by
    intro σ
    obtain ⟨a1, a2, a3, a4⟩ := hcuts σ
    have := oneTailBand_eq_of_upper (oneTailOriginalRead H hH hNH σ) (p := p) (w := w)
      (j₁ := 1) (j₂ := 2) h1 h2 a1 a2 a3 a4 (fun i j hij => hup σ i j hij)
    exact this
  have hd : (⟨w - c.val, by omega⟩ : Fin (w + 1)).val = w - c.val := rfl
  exact all_east_interior_E_zero hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hZ
    (c := c.val) (d := w - c.val) hcd hcc hD0d hdd hDcw

end SkewRestorationBash
