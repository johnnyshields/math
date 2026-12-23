-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGradeStatement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGradeStatement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGradeStatement.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Defs
import SkewCoframeRigidity.Coframe.Defs

/-!
# The statement of the first grade of the complete coarse array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:endpoints`' neighbor `app:physical`, `ph:first-grade`).

The coherent letters are `R_0 = ρ` and `R_ℓ = ε x_ℓ` for `ℓ > 0`, in the polynomial ring in `ε` over
`ℚ[ρ, x_1, x_2, …]`.  `absAdj P j k` is the entry of the adjugate of the full Jacobi-Trudi matrix of
the profile `P` in these letters, at the row flag `j` and the column flag `k` (zero at an absent
flag), and `gradeAdj μ P j k` its coefficient of `ε^μ`.  `FirstGradeStatement V V'` is the conclusion of
the lemma for two profiles of span `M`: at the first nonzero grade `μ` of the difference of the two
adjugates, there are `d = M - a ≥ ⌈M / 2⌉` with `1 ≤ a ≤ M - 2` such that the boundary differences
at distance `d` are opposite and nonzero, all boundary differences at larger distance vanish, and the
prefix sums `C_{b, D}` of the diagonals satisfy `C_{1,d} = C_{M-d,d} ≠ 0` and `C_{b,d} = 0` for
`b > M - d`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

/-- The coordinate ring `ℚ[ρ, x_1, x_2, …]`: `none` is `ρ`, `some ℓ` is `x_ℓ`. -/
abbrev CoordRing : Type := MvPolynomial (Option ℕ+) ℚ

/-- The ring of polynomials in the grading variable `ε` over the coordinate ring. -/
abbrev GradedRing : Type := CoordRing[X]

/-- The coherent letters `R_0 = ρ`, `R_ℓ = ε x_ℓ`. -/
noncomputable def coherentLetter (ℓ : ℤ) : GradedRing :=
  if hneg : ℓ < 0 then 0
  else if h : ℓ = 0 then C (MvPolynomial.X none)
  else X * C (MvPolynomial.X (some ⟨ℓ.toNat, by omega⟩))

/-- The full Jacobi-Trudi matrix of a profile in the coherent letters. -/
noncomputable def coherentMatrix {n : ℕ} (P : Profile n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) GradedRing :=
  Matrix.of fun i j => coherentLetter (P.xi i - P.zeta j)

/-- The absolute adjugate entry at the row flag `j` and the column flag `k`, zero at an absent
flag. -/
noncomputable def absAdj {n : ℕ} (P : Profile n) (j k : ℤ) : GradedRing := by
  classical
  exact if hx : ∃ i, P.xi i = j then
    if hy : ∃ l, P.zeta l = k then Matrix.adjugate (coherentMatrix P) hy.choose hx.choose else 0
  else 0

/-- The coefficient of `ε^μ` of the adjugate entry, a polynomial in `ρ, x_1, x_2, …`. -/
noncomputable def gradeAdj {n : ℕ} (μ : ℕ) (P : Profile n) (j k : ℤ) : CoordRing :=
  (absAdj P j k).coeff μ

/-- The coefficient of `ε^μ` of the difference of the two adjugates. -/
noncomputable def gradeDiff {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') (j k : ℤ) :
    CoordRing :=
  gradeAdj μ V j k - gradeAdj μ V' j k

/-- The prefix sum `C_{b,D} = -∑_{j - k = D, k ≥ b} ΔA^{[μ]}(j, k)` over the flags up to `M`. -/
noncomputable def prefixSum {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') (M b D : ℤ) :
    CoordRing :=
  -∑ k ∈ Finset.Icc b (M - D), gradeDiff μ V V' (k + D) k

/-- The conclusion of `ph:first-grade` for two profiles of the same span `M` at the first nonzero
grade `μ` of the difference of their adjugates. -/
def FirstGradeConclusion {n n' : ℕ} (μ : ℕ) (V : Profile n) (V' : Profile n') : Prop :=
  let M : ℤ := V.xi 0
  ∃ d : ℤ, (M + 1) / 2 ≤ d ∧ d ≤ M - 1 ∧ 1 ≤ M - d ∧ M - d ≤ M - 2 ∧
    gradeDiff μ V V' d 0 ≠ 0 ∧ gradeDiff μ V V' d 0 = - gradeDiff μ V V' M (M - d) ∧
    (∀ D : ℤ, d < D → D ≤ M → gradeDiff μ V V' D 0 = 0 ∧ gradeDiff μ V V' M (M - D) = 0) ∧
    prefixSum μ V V' M 1 d = prefixSum μ V V' M (M - d) d ∧ prefixSum μ V V' M 1 d ≠ 0 ∧
    ∀ b : ℤ, M - d < b → prefixSum μ V V' M b d = 0

/-- **`ph:first-grade`.**  For two distinct connected profiles of the same Schur function and span
`M ≥ 3`, at the first nonzero grade `μ` of the difference of the absolute adjugates the conclusion
holds. -/
def FirstGradeStatement : Prop :=
  ∀ {n n' : ℕ} (V : Profile n) (V' : Profile n'), V.xi 0 = V'.xi 0 → 3 ≤ V.xi 0 →
    V.schur = V'.schur → (∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells) →
    ∀ μ : ℕ, (∃ j k, gradeDiff μ V V' j k ≠ 0) → (∀ g < μ, ∀ j k, gradeDiff g V V' j k = 0) →
      FirstGradeConclusion μ V V'

end SkewRibbonRecognition.Endpoints
