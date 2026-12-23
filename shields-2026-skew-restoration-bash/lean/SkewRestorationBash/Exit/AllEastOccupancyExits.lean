/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.AllEastCeilingExits
import SkewRestorationBash.Exit.AllEastCapEdgeHcc

/-!
# The all-east exits from the exact counts and the first-row coefficient

`all_east_cap_edge_pole` supplies the pole premise `hpole` of the ceiling, from the exact cap counts
(`mate_exact_of_oriented`) and the regularity `hcc` of the first-row coefficient away from the
terminal prime (`all_east_cap_edge_hcc`).  The `_of_exact` theorems have no premise beyond the
entrance hypotheses (and `AllEastMarkedGradient` for `M ≥ 3`); the `_of_occupancy` theorems take
`hcc` as a premise.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The symmetric pivot at an all-east entrance, from `hcc`.** -/
theorem all_east_symmetric_E_zero_of_occupancy {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hcc : ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU → ∀ (σ : Bool)
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1)) = 0) :=
  all_east_symmetric_E_zero_of_regular hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    (all_east_cap_edge_pole hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE hcc)

/-- **The all-east interior defect, from `AllEastMarkedGradient` and `hcc`.** -/
theorem all_east_interior_E_zero_of_occupancy (hG : AllEastMarkedGradient) {H : Diagram}
    {χ : Chart} {s₀ : ℤ} {N : ℕ} (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hcc : ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U)
      (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1),
      FirstRowSpec hF hNF hH hNH (oneTailOriginalRead H hH hNH false).top c U hU → ∀ (σ : Bool)
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  exact all_east_interior_E_zero_of_regular hG hE hM3 hH hNH
    (all_east_cap_edge_pole hχ hW hHH hI hph hshort hF hNF
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top hH hEq hNH
      (oneTailOriginalRead H hH hNH false).top hae (fun c U hU => hcc c U hU hF hNF))

/-- **The symmetric pivot at an all-east entrance, from the entrance alone.** -/
theorem all_east_symmetric_E_zero_of_exact {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1)) = 0) :=
  all_east_symmetric_E_zero_of_occupancy hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    (all_east_cap_edge_hcc hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE)

/-- **The all-east interior defect, from `AllEastMarkedGradient` alone.** -/
theorem all_east_interior_E_zero_of_exact (hG : AllEastMarkedGradient) {H : Diagram}
    {χ : Chart} {s₀ : ℤ} {N : ℕ} (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  exact all_east_interior_E_zero_of_occupancy hG hE hM3 hH hNH
    (fun c U hU hF' hNF' => all_east_cap_edge_hcc hχ hW hHH hI hph hshort hF' hNF'
      (oneTailOriginalRead (χ.ω.compose χ.D) hF' hNF' false).top hH hEq hNH
      (oneTailOriginalRead H hH hNH false).top hae c U hU)

/-- **The symmetric pivot at an all-east entrance, unconditional** (`M ≥ 2`, terminal start
`c ≤ d = w - c`): the entrance hypotheses are the only premises. -/
theorem all_east_symmetric_E_zero_unconditional {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1)) = 0) :=
  all_east_symmetric_E_zero_of_exact hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE

/-- **The all-east interior defect** (`M ≥ 3`, `c ≤ d`): `AllEastMarkedGradient` and the entrance
hypotheses are the only premises. -/
theorem all_east_interior_E_zero_of_gradient' (hG : AllEastMarkedGradient) {H : Diagram}
    {χ : Chart} {s₀ : ℤ} {N : ℕ} (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) :=
  all_east_interior_E_zero_of_exact hG hE hM3 hH hNH

end SkewRestorationBash
