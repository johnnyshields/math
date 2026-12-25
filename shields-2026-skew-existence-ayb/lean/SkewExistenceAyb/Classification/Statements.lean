/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.CommonFactorGraph

/-!
# The connected classification: definitions and statements

The connected Schur class, presentations by legal marks, irreducible factorizations, and the
statements `thm:first-mark` and `thm:connected`.

Diagrams are read up to translation.  The half-turn `F*` is `SkewGluing.rotate F`, the skew Schur
function is `SkewGluing.cellSchur`, and the composition `D ∘_ω E` is `ω.compose D`.
-/

namespace SkewExistenceAyb.Classification

open SkewGluing

/-! ### The connected class -/

/-- `G` is a translate of `F`. -/
def IsTranslate (F G : Diagram) : Prop := ∃ t : ℤ × ℤ, G = translate t F

/-- `E = E*` up to translation. -/
def IsSelfTurned (E : Diagram) : Prop := IsTranslate E (rotate E)

/-- The connected Schur class `𝒞(F)` of `sec:intro`, one southwest-normalized representative for
each diagram up to translation. -/
def normalizedSchurClass (F : Diagram) : Set Diagram :=
  {G | IsConnectedSkew G ∧ cellSchur G = cellSchur F ∧ sw G = 0}

/-! ### Presentations -/

/-- A presentation `(⋯((E₁ ∘_{ω₂} E₂) ∘_{ω₃} E₃)⋯) ∘_{ω_t} E_t`: the first factor and the
marked inners `(E_i, ω_i)`, `2 ≤ i ≤ t`. -/
structure Presentation where
  /-- The first factor `E₁`. -/
  first : Diagram
  /-- The marked inners `(E_i, ω_i)`, in the order of composition. -/
  marks : List MarkedInner

/-- The left-associated product of a first factor and a list of marked inners. -/
def product (D : Diagram) (l : List MarkedInner) : Diagram :=
  l.foldl (fun C ω => ω.compose C) D

namespace Presentation

/-- The diagram given by a presentation. -/
def diagram (P : Presentation) : Diagram := product P.first P.marks

/-- The first factor is connected and every mark is legal. -/
def IsLegal (P : Presentation) : Prop :=
  IsConnectedSkew P.first ∧ ∀ ω ∈ P.marks, ω.IsLegal

/-- `P` presents `F`, up to translation. -/
def Presents (P : Presentation) (F : Diagram) : Prop := IsTranslate P.diagram F

/-- The relation between the two presentations of `thm:connected`(i): equal length,
`E'₁ ∈ {E₁, E₁*}`, and `(E'_i, ω'_i) ∈ {(E_i, ω_i), (E_i*, ω_i*)}` independently for each `i`. -/
def Related (P Q : Presentation) : Prop :=
  (Q.first = P.first ∨ Q.first = rotate P.first) ∧
    List.Forall₂ (fun ω ω' => ω' = ω ∨ ω' = ω.rotate) P.marks Q.marks

/-- The factors `E₁, …, E_t`. -/
def factors (P : Presentation) : List Diagram := P.first :: P.marks.map (·.E)

open scoped Classical in
/-- The number `r` of factors with `E_i ≠ E_i*`. -/
noncomputable def asymmetryCount (P : Presentation) : ℕ :=
  P.factors.countP (fun E => ¬ IsSelfTurned E)

end Presentation

/-! ### Charts, minimal and irreducible factorizations -/

/-- The score `(w, N_E)` of a chart: the overlap span, then the inner span, lexicographically. -/
def chartScore (χ : Chart) : ℕ ×ₗ ℕ := toLex (χ.ω.width, span χ.ω.E)

/-- A minimal factorization of `F` (`sec:intro`): a proper legal chart of `F` of least score
among the proper legal charts of `F`. -/
def IsSourceMinimal (χ : Chart) (F : Diagram) : Prop :=
  χ.IsProperLegal ∧ χ.IsChartOf F ∧
    ∀ χ' : Chart, χ'.IsProperLegal → χ'.IsChartOf F → chartScore χ ≤ chartScore χ'

/-- The trivial factorizations of `sec:intro`: singleton outer, singleton inner with empty
overlap, and the empty outer. -/
def IsTrivialFactorization (χ : Chart) : Prop :=
  χ.D.card = 1 ∨ (χ.ω.E.card = 1 ∧ χ.ω.W = ∅) ∨ χ.D = ∅

/-- `F` admits only trivial factorizations by a connected (or empty) outer and a legal mark. -/
def AdmitsOnlyTrivial (F : Diagram) : Prop :=
  ∀ χ : Chart, (χ.D = ∅ ∨ IsConnectedSkew χ.D) → χ.ω.IsLegal → χ.IsChartOf F →
    IsTrivialFactorization χ

/-- An irreducible factorization (`sec:intro`): the first factor is connected and has no proper
chart (`AdmitsOnlyTrivial`, see `admitsOnlyTrivial_iff`), and each subsequent factor is taken from
a minimal factorization of the product it completes. -/
inductive IsIrreducibleFactorization (E₁ : Diagram) : List MarkedInner → Prop
  | first : IsConnectedSkew E₁ → ¬ HasProperChart E₁ → IsIrreducibleFactorization E₁ []
  | step (l : List MarkedInner) (ω : MarkedInner) : IsIrreducibleFactorization E₁ l →
      IsSourceMinimal ⟨product E₁ l, ω⟩ (ω.compose (product E₁ l)) →
      IsIrreducibleFactorization E₁ (l ++ [ω])

/-! ### The statements -/

/-- `thm:first-mark`: if `𝒞(F) ⊄ {F, F*}`, then `F` admits a proper chart. -/
def FirstMarkStatement : Prop :=
  ∀ F : Diagram, IsConnectedSkew F →
    (∃ G : Diagram, IsConnectedSkew G ∧ cellSchur G = cellSchur F ∧ ¬ IsTranslate F G ∧
      ¬ IsTranslate (rotate F) G) → HasProperChart F

/-- `thm:connected`(i). -/
def ConnectedPresentationStatement : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G →
    (cellSchur F = cellSchur G ↔
      ∃ P Q : Presentation, P.IsLegal ∧ P.Related Q ∧ P.Presents F ∧ Q.Presents G)

/-- `thm:connected`(ii): `|𝒞(F)| = 2^r` for every irreducible factorization of `F`. -/
def ConnectedCountStatement : Prop :=
  ∀ (F : Diagram) (P : Presentation), IsIrreducibleFactorization P.first P.marks →
    P.Presents F → (normalizedSchurClass F).ncard = 2 ^ P.asymmetryCount

/-- `thm:connected`, both parts. -/
def ConnectedStatement : Prop := ConnectedPresentationStatement ∧ ConnectedCountStatement

/-! ### Cited results of the companion papers

The three statements below are used as hypotheses.  Each is, word for word, the statement of a
theorem of a companion formalization over the same diagram vocabulary. -/

/-- A proper legal chart of pitch `p`. -/
def IsProperLegalOfPitch (χ : Chart) (p : ℕ) : Prop :=
  χ.IsProperLegal ∧ χ.period = p

/-- The fiber `𝓕(ω, Q)`, read up to translation. -/
def markedFiber (ω : MarkedInner) (Q : Lambda) : Set Diagram :=
  {F | ∃ B : Diagram, IsConnectedSkew B ∧ 2 ≤ B.card ∧ cellSchur B = Q ∧
    ((∃ t, F = translate t (ω.compose B)) ∨ ∃ t, F = translate t (ω.rotate.compose B))}

/-- `B` has a proper chart of pitch `g`. -/
def HasProperPitch (B : Diagram) (g : ℕ) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g

/-- The prescribed marked fiber theorem (`skew-restoration-clock`, `ThmFiberNew`, proved there
as `thm_fiber`). -/
def PrescribedFiberStatement : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → IsSourceMinimal χ F →
    {H | connectedClass (cellSchur F) H} = markedFiber χ.ω (cellSchur χ.D) ∧
    (∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ χ' : Chart, IsProperLegalOfPitch χ' p → χ'.IsChartOf H →
        ∃ t : ℤ × ℤ, χ'.ω.E = translate t χ.ω.E ∨ χ'.ω.E = translate t (rotate χ.ω.E)) ∧
    (2 ≤ χ.D.card ∧ χ.D.card < F.card ∧ 2 ≤ χ.ω.E.card ∧ χ.ω.E.card < F.card)

/-- The inner of a source-minimal chart of pitch `p` has no proper pitch properly dividing `p`
(`skew-restoration-tensor`, `free_of_sourceMinimal`). -/
def MinimalChartDivisorFreeStatement : Prop :=
  ∀ (χ : Chart) (F : Diagram) (p : ℕ), IsSourceMinimal χ F → χ.period = p →
    ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g

open scoped Classical in
/-- The tensor corollary, cardinality clause (`skew-restoration-tensor`, `cor:fiber`, proved
there as `fiber_ncard_proved`). -/
def FiberCountStatement : Prop :=
  ∀ (χ : Chart) (p : ℕ), χ.IsProperLegal → χ.period = p →
    (∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g) →
    (normalizedSchurClass χ.parent).ncard =
      if (∃ t, rotate χ.ω.E = translate t χ.ω.E)
      then (normalizedSchurClass χ.D).ncard else 2 * (normalizedSchurClass χ.D).ncard

end SkewExistenceAyb.Classification
