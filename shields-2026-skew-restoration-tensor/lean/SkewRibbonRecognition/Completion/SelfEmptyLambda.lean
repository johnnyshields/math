-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyLambda.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyLambda.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyLambda.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyChartIndep
import SkewRibbonRecognition.Cofaces.ChartLettersOrd

/-!
# The empty-finer coordinates over `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-coordinates`): the letters `h_1, …, h_N` of `Λ` are algebraically independent in
its fraction field (`lambdaLetters_independent`), so, given the chart `H P = Q` to degree `N`, the
coordinates `g, q, φ_1, …, φ_L` are algebraically independent over `ℚ`
(`lambdaChart_independent`), and the `g, q` over `ℚ[φ]` (`lambdaChart_gq_independent`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The letters `h_1, …, h_N` of `Λ` are algebraically independent in `Frac Λ`. -/
theorem lambdaLetters_independent (N : ℕ) :
    AlgebraicIndependent ℚ (fun k : Fin N => hΛK ((k : ℕ) + 1 : ℕ)) := by
  have h := letters_algebraicIndependent (AlgHom.id ℚ (FractionRing Lambda))
    Function.injective_id (AlgHom.id ℚ (FractionRing Lambda))
    (fun n : ℕ+ => hΛK (n : ℕ)) (N + 1) (fun n hn => by
      simp only [AlgHom.id_apply, hΛK])
  have := h.comp (fun k : Fin N => (⟨⟨(k : ℕ) + 1, Nat.succ_pos _⟩, by simp [k.2]⟩ :
    {n : ℕ+ // (n : ℕ) < N + 1})) (fun a b hab => by
      have := congrArg (fun x : {n : ℕ+ // (n : ℕ) < N + 1} => (x.1 : ℕ)) hab
      exact Fin.ext (by simpa using this))
  exact this

/-- **The coordinates of the empty finer over `Λ` are algebraically independent.** -/
theorem lambdaChart_independent {r L : ℕ} {C D : Finset ℕ} (hr : 0 < r) (hC : ∀ c ∈ C, 0 < c)
    (hcd : C.card + D.card + 1 = r) {φ : ℕ → FractionRing Lambda}
    {g q : ℕ → ℕ → FractionRing Lambda}
    (hrec : ChartRecurrence r L C D (fun n => hΛK n) φ g q) :
    AlgebraicIndependent ℚ (chartCoords L C D φ g q) :=
  chart_algebraicIndependent hr hC hcd hrec (by simp [hΛK, hh]) (lambdaLetters_independent _)

end SkewRibbonRecognition
