/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastInteriorZero
import SkewRestorationBash.Exit.AllEastPivots
import SkewRestorationBash.Exit.MarkedStationary

/-!
# The all-east interior defect vanishes from stationarity alone

The two pivots of the short commutant test are the corner entries of the two readings of the mate
(`mate_corner_pivots`).  With them supplied by the placed-prime residues, the interior step
`all_east_interior_E_zero` has only two inputs: the stationarity of the interior bands on and above
the diagonal (`hup`), and the vanishing of the change from the cap window to the first band at the
terminal corner `(c, w)` (`hceil`), which is the paper's "vanishing of the changes at and above
\(d\)" for the non-first rows (`rs:interior-cap-separation`, `subsec:private-suffix-e31`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The all-east interior defect vanishes.**  Conditional on `hup` and `hceil` only. -/
theorem all_east_interior_E_zero_of_stationary {χ : Chart} {H : Diagram} {N : ℕ}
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
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2 x y)
    (hceil : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      ∀ σ : Bool,
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 c
            (Fin.last χ.ω.width) =
          noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) c
            (Fin.last χ.ω.width)) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  classical
  obtain ⟨c, hcR, hc0, hcw, hD0d, hcap, -⟩ := mate_corner_pivots hχ hW hHH hI hph hshort hF hNF
    hFTop hH hs hNH hHTop hAE
  obtain ⟨c₂, hcR₂, -, -, hrow⟩ := mate_band_difference_row_zero hχ hW hHH hI hph hshort hF hNF
    hFTop hH hs hNH hHTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c₂ = c := BlockCorner.ReaderStart.unique (hcR₂ hcutF) (hcR hcutF)
  subst hcc
  refine ⟨c₂, hc0, hcw, fun hcd => ?_⟩
  have hdd : ∀ b : Fin (χ.ω.width + 1), χ.ω.width - c₂.val < b.val →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 b = 0 :=
    fun b hb => hrow 1 (by omega) (by omega) b hb
  have hcc' : c₂.val + (χ.ω.width - c₂.val) = χ.ω.width := by omega
  have hDcw : (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1)
        ⟨c₂.val, by omega⟩ ⟨χ.ω.width, by omega⟩ ≠ 0 := by
    have e1 := hceil c₂ hcR false
    have e2 := hceil c₂ hcR true
    rw [Matrix.sub_apply]
    change oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 c₂
        (Fin.last χ.ω.width) -
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 c₂
        (Fin.last χ.ω.width) ≠ 0
    rw [e1, e2]
    have := hcap
    rwa [Matrix.sub_apply] at this
  clear hrow
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  have h3p : 3 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM3
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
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
    exact oneTailBand_eq_of_upper (oneTailOriginalRead H hH hNH σ) (p := p) (w := w)
      (j₁ := 1) (j₂ := 2) h1 h2 a1 a2 a3 a4 (fun i j hij => hup σ i j hij)
  exact all_east_interior_E_zero hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hZ
    (c := c₂.val) (d := w - c₂.val) hcd hcc' hD0d hdd hDcw

/-- **The all-east interior defect vanishes from the marked gradient.**  For an all-east entrance
with `M ≥ 3`, conditional on `AllEastMarkedGradient` (the outer-stride bias and the exclusion at its
greatest index, which gives `hup` by `allEastMarkedStationary_of_gradient`) and on `hceil`. -/
theorem all_east_interior_E_zero_of_gradient (hG : AllEastMarkedGradient) {H : Diagram} {χ : Chart}
    {s₀ : ℤ} {N : ℕ} (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hceil : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      ∀ σ : Bool,
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 c
            (Fin.last χ.ω.width) =
          noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) c
            (Fin.last χ.ω.width)) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hms := allEastMarkedStationary_of_gradient hG H χ s₀ N
    hE hH hNH
  exact all_east_interior_E_zero_of_stationary hχ hW hHH hI hph hshort hF hNF
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top hH hEq hNH
    (oneTailOriginalRead H hH hNH false).top hae hM3
    (fun σ x y hxy => hms σ 1 2 (by omega) (by omega) (by omega) (by omega) x y hxy) hceil

end SkewRestorationBash
