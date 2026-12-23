/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedStationary
import SkewRestorationBash.Exit.AllEastLink

/-!
# The private stationarity from the outer-stride bias at the active index alone

`ordinary_private_stationary_of_bias` asks for the outer-stride bias `c_1 + c_{M-1} = 2·grad` at
every `q ≤ w`.  The greatest-offset argument needs the value of the bias only at the greatest nonzero
index `d` of the gradient and above it:

* a change at an offset `v > d` is excluded by the energy identity at `v`, where the bias is zero;
* a change at an offset `v < d` is excluded by the crossed identity at `q = d`, which makes
  `tr(T_v (A_{M-1} - A_0))` vanish whatever the bias at `v` is, and then the energy at `v` vanishes;
* a change at the offset `d` itself is the exclusion `BalancedGradientExcluded`.

So the bias of the unknown lower indices is taken to be its own value `(c_1 + c_{M-1})/2`; only the
single index `d` and the vanishing above it are premises.  This shrinks the open statement to the
paper's e30/e31 first-row scalars: "the actual moving scalar first row has no \(q>d\) entries and has
exact minus-minus-plus value \(1/\chi_T\) at \(q=d\)" (`subsec:private-suffix-e31`).

**On the bound `v ≤ d`.**  It is not read from `mate_stationary_above_terminal_span`, which concerns
the marked windows `[jp, jp + w]`, not the private windows.  It follows inside the argument from the
vanishing of the bias above `d`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The private stationarity from the bias at the active index and its vanishing above.** -/
theorem ordinary_private_stationary_of_single_bias {ω : MarkedInner} {D H : Diagram} {s t : ℤ}
    {N : ℕ} (hω : ω.IsLegalNonempty) (hp : 2 ≤ ω.period) (hph : ω.IsPhases s t)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅) (hM : 2 ≤ span D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (G : Fin (ω.width + 1) → CohField) {d₀ : ℕ} (hd₀ : d₀ ≤ ω.width)
    (hG : G ⟨d₀, Nat.lt_succ_of_le hd₀⟩ ≠ 0)
    (hGa : ∀ q (hq : q < ω.width + 1), d₀ < q → G ⟨q, hq⟩ = 0)
    (hbiasd : (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) d₀ 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) d₀ 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span D - 1) * ω.period.toNat) d₀ 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span D - 1) * ω.period.toNat) d₀ 0) = 2 * G ⟨d₀, Nat.lt_succ_of_le hd₀⟩)
    (hbiasa : ∀ q, d₀ < q → q ≤ ω.width →
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * ω.period.toNat) q 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span D - 1) * ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span D - 1) * ω.period.toNat) q 0) = 0)
    (hex : BalancedGradientExcluded ω D H hH hNH G) :
    OrdinaryPrivateStationary H ω.period.toNat ω.width := by
  classical
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hwp : ω.width < ω.period.toNat := by
    have h' := hω.width_lt_period
    change (ω.width : ℤ) < ω.period at h'
    omega
  obtain ⟨hg, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hg hwp cf cfr
  let h := oneTailOriginalRead H hH hNH
  let bias : ℕ → CohField := fun q =>
    (noTailConnection (h false) (1 * ω.period.toNat) q 0 -
        noTailConnection (h true) (1 * ω.period.toNat) q 0) +
      (noTailConnection (h false) ((span D - 1) * ω.period.toNat) q 0 -
        noTailConnection (h true) ((span D - 1) * ω.period.toNat) q 0)
  let grad : ℕ → CohField := fun q => bias q / 2
  have hbw : ∀ q, ω.width < q → bias q = 0 := by
    intro q hw
    have c1 : HasPhysicalSquareCutBefore H (1 * ω.period.toNat + ω.width + 1) := ch.2 1 (by omega)
    have c1r : HasPhysicalSquareCutBefore (rotate H) (1 * ω.period.toNat + ω.width + 1) :=
      chr.2 1 (by omega)
    have c2 : HasPhysicalSquareCutBefore H ((span D - 1) * ω.period.toNat + ω.width + 1) :=
      ch.2 (span D - 1) (by omega)
    have c2r : HasPhysicalSquareCutBefore (rotate H)
        ((span D - 1) * ω.period.toNat + ω.width + 1) := chr.2 (span D - 1) (by omega)
    simp only [bias, h]
    rw [noTailConnection_zero_of_cut _ hw c1, noTailConnection_zero_of_cut _ hw c1r,
      noTailConnection_zero_of_cut _ hw c2, noTailConnection_zero_of_cut _ hw c2r]
    ring
  have hBias : ∀ q, bias q = 2 * grad q := fun q => by
    simp only [grad]
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : CohField) ≠ 0)]
  have hgd : grad d₀ = G ⟨d₀, Nat.lt_succ_of_le hd₀⟩ := by
    simp only [grad]
    have := hbiasd
    change bias d₀ = _ at this
    rw [this]
    exact mul_div_cancel_left₀ _ (two_ne_zero : (2 : CohField) ≠ 0)
  have hga : ∀ q, d₀ < q → grad q = 0 := by
    intro q hq
    simp only [grad]
    by_cases hqw : q ≤ ω.width
    · have := hbiasa q hq hqw
      change bias q = 0 at this
      rw [this, zero_div]
    · rw [hbw q (by omega), zero_div]
  have obs := ordinary_balanced_private_traces_of_compiler hω hp hph hD hI hM hH hwhole hNF hNH
  refine ordinary_private_stationary_of_difference_zero hω hp hph hD hI hM hH hwhole hNF hNH ?_
  refine balanced_difference_zero_of_gradient hM _ _ grad obs hBias (fun q hq => ?_) ?_
  · simp only [grad]; rw [hbw q hq, zero_div]
  · intro B hB hgB hgabove
    have hBd : B = d₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hgabove d₀ hlt
        rw [hgd] at this
        exact hG this
      · exact hgB (hga B hgt)
    rw [hBd]
    exact hex d₀ hd₀ hG (fun q hq hlt => hGa q (Nat.lt_succ_of_le hq) hlt)

/-- **The outer-stride bias of the all-east mate at the active index.**  At every all-east entrance
the cap log-gradient of the two actual caps has a greatest nonzero index `d ≤ w`, the sum of the
connection differences at the two outer strides is twice the gradient at `d` and zero above `d`. -/
def AllEastSingleLink : Prop :=
  ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
    ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
      (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
      (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
    ∃ (d : ℕ) (hd : d ≤ χ.ω.width),
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
          ⟨d, Nat.lt_succ_of_le hd⟩ ≠ 0 ∧
      (∀ q (hq : q < χ.ω.width + 1), d < q →
        capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard ⟨q, hq⟩ = 0) ∧
      (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span χ.D - 1) * χ.ω.period.toNat) d 0) =
        2 * capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
          ⟨d, Nat.lt_succ_of_le hd⟩ ∧
      ∀ q, d < q → q ≤ χ.ω.width →
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1) * χ.ω.period.toNat) q 0) = 0

/-- **Item 1 of the all-east exit from the bias at the active index and the exclusion.**  Weaker than
`allEastPrivateInput_of_bias`: only the greatest nonzero index `d` of the gradient and the vanishing
above it are premises. -/
theorem allEastPrivateInput_of_single_link (hS : AllEastSingleLink)
    (hExcl : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ), AllEastEntrance H χ s₀ N →
      ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
      BalancedGradientExcluded χ.ω χ.D H hH hNH
        (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
          (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q)) :
    AllEastPrivateInput := by
  intro H χ s₀ N hE
  have hE' := hE
  obtain ⟨hχ, hH, hEq, hI, hW, hHH, hph, hshort, hNF, hNH, hna, hae⟩ := hE'
  obtain ⟨hM, hw0, hpw, -, hSH, cF, cFr, cH, cHr⟩ := ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 (by omega)
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 (by omega)
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  obtain ⟨d, hd, hG, hGa, hbd, hba⟩ := hS H χ s₀ N hE hH hNH hd₀ hd₁
  exact ordinary_private_stationary_of_single_bias hω hp hph hχ.1.1 hI hM hH hEq hNF hNH
    (fun q => capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q) hd hG hGa hbd hba
    (hExcl H χ s₀ N hE hH hNH hd₀ hd₁)

end SkewRestorationBash
