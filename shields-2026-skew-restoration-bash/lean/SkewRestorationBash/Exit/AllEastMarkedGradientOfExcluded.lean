/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastMarkedGradientData

/-!
# The marked gradient of the all-east mate, from the exclusion at the terminal span

`AllEastMarkedGradient` asks for a gradient `grad`, zero above the width, with the outer-stride bias
`c_1 + c_{M-2} = 2 grad` and the exclusion of a change of the marked windows at the greatest nonzero
index of `grad`.  Taking `grad` to be half the sum of the two outer-stride first-row connection
differences makes the bias hold by definition, at every `q`.  It vanishes above the terminal span
`d = w - c` (rows vanish above `d`, and beyond the window by the square cut) and is nonzero at `d`
(the residues of the two differences at the terminal prime are equal and nonzero,
`all_east_marked_connection_data`).  So its greatest nonzero index is `d`, and the exclusion
required is exactly the exclusion of a change of the marked windows at the offset `d`.

**Conditional on that exclusion, and not a delivered closer.**  The premise `hMarkedExcluded` is
`BalancedOffsetExcluded` for the marked windows at the offset `d = w - c`: if no adjacent marked
change has an entry above the offset `d`, then none has an entry at the offset `d`.  This is the
conclusion of the paper's energy argument in `subsec:private-suffix-e31` ("This exact calculation
eliminates all changes at \(d\)"), and the bias is not a step toward it.  Nothing else is assumed:
the cap log-gradient, the equality of cap multiplicities at the other primes of span at least `d`,
and the identification `c_1 = capLogGradient` are not used.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **`AllEastMarkedGradient`, conditional on the exclusion at the terminal span.** -/
theorem all_east_marked_gradient_of_excluded
    (hMarkedExcluded : ∀ (H : Diagram) (χ : Chart) (s₀ : ℤ) (N : ℕ),
      AllEastEntrance H χ s₀ N → ∀ (hH : IsConnectedSkew H) (hNH : span H = N + 1)
        (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
        (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)), 3 ≤ span χ.D →
        ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
          FirstRowSpec hF hNF hH hNH hHTop c U hU →
          BalancedOffsetExcluded
            (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
              (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
            (span χ.D - 1) (χ.ω.width - c.val)) :
    AllEastMarkedGradient := by
  classical
  intro H χ s₀ N hE hH hNH
  have hE' := hE
  obtain ⟨hχ, -, hEq, hI, hW, hHH, hph, hshort, hNF, -, -, hae⟩ := hE'
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hHTop := (oneTailOriginalRead H hH hNH false).top
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hEq
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hGrid : ∀ τ : Bool,
      OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram M p w := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * p) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * p) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false) ((M - 1 - 1) * p) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) ((M - 1 - 1) * p) q 0)) / 2,
    ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + w + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    simp only
    rw [hz (1 * p) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((M - 1 - 1) * p) (fun τ => (hGrid τ).2 (M - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    by_cases hM2 : M = 2
    · intro _ j hj
      omega
    · have hM3 : 3 ≤ M := by omega
      obtain ⟨c, U, hU, hspec, hzero, hnz⟩ := all_east_marked_connection_data hχ hW hHH hI hph
        hshort hF hNF hFTop hH hEq hNH hHTop hae hM3
      have hBd : B = w - c.val := by
        by_contra hBd
        rcases lt_or_gt_of_ne hBd with hlt | hgt
        · apply hnz
          have h0 := habove (w - c.val) hlt
          simp only at h0
          have := h0
          field_simp at this
          linear_combination this
        · apply hne
          have h1 := hzero 1 le_rfl (by omega) B hgt
          have h2 := hzero (M - 1 - 1) (by omega) (by omega) B hgt
          simp only
          rw [h1, h2]
          simp
      subst hBd
      exact hMarkedExcluded H χ s₀ N hE hH hNH hF hNF hHTop hM3 c U hU hspec

end SkewRestorationBash
