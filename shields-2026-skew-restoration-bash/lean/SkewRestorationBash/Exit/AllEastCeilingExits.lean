/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeCeiling
import SkewRestorationBash.Exit.SymmetricExit
import SkewRestorationBash.Exit.AllEastInteriorExit

/-!
# The all-east exits with the ceiling derived

`all_east_cap_edge_ceiling` supplies the ceiling `hceil` that `all_east_symmetric_E_zero` (all
`M ≥ 2`) and `all_east_interior_E_zero_of_gradient` (`M ≥ 3`, the corner `(c, w)`) took as a
hypothesis.  What remains of those exits is the pole premises `hpole` of the ceiling
(and `AllEastMarkedGradient` for the `M ≥ 3` chain).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **The symmetric pivot at an all-east entrance, ceiling derived.**  Conditional on `hpole` of
`all_east_cap_edge_ceiling`. -/
theorem all_east_symmetric_E_zero_of_regular {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hpole : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      0 < c.val → c.val < χ.ω.width → ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH false) 0 (χ.ω.width + 1)) = 0) :=
  all_east_symmetric_E_zero hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    (all_east_cap_edge_ceiling hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE hpole)

/-- **The all-east interior defect, ceiling derived.**  Conditional on `AllEastMarkedGradient` and
the pole premises `hpole`. -/
theorem all_east_interior_E_zero_of_regular (hG : AllEastMarkedGradient) {H : Diagram}
    {χ : Chart} {s₀ : ℤ} {N : ℕ} (hE : AllEastEntrance H χ s₀ N) (hM3 : 3 ≤ span χ.D)
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hpole : ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      0 < c.val → c.val < χ.ω.width → ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k) :
    ∃ c : Fin (χ.ω.width + 1), 0 < c.val ∧ c.val < χ.ω.width ∧
      (c.val ≤ χ.ω.width - c.val →
        dropFirstRow
          (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
            oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) =
          0) := by
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  refine all_east_interior_E_zero_of_gradient hG hE hM3 hH hNH ?_
  intro c hcR σ
  obtain ⟨c₁, hcR₁, hc0, hcw, -⟩ := mate_band_stationary_above hχ hW hHH hI hph hshort hF hNF
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top hH hEq hNH
    (oneTailOriginalRead H hH hNH false).top hae
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc : c₁ = c := BlockCorner.ReaderStart.unique (hcR₁ hcutF) (hcR hcutF)
  subst hcc
  have h := all_east_cap_edge_ceiling hχ hW hHH hI hph hshort hF hNF
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top hH hEq hNH
    (oneTailOriginalRead H hH hNH false).top hae hpole c₁ hcR σ c₁ (Fin.last χ.ω.width)
    hc0 (by simp [Fin.last]; omega)
  rw [Matrix.sub_apply, sub_eq_zero] at h
  simpa [oneTailBand] using h

end SkewRestorationBash
