-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/Defs.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewRibbonRecognition.Comparison.Currents

/-!
# The landing data and the objects of the finite comparisons

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:landing`, `ph:current`, `ph:UM`).

`LandingData` is `ph:landing`: two actual compositions `E = V ∘_μ J` and `U = V' ∘_μ J` through the
same full marked inner `μ`, whose first factors have equal span `M ≥ 3` and equal skew Schur
function and are not translates of one another, with the displayed chart of `E` source-minimal and
the original upper width `w` satisfying `0 ≤ w < r`, `w ≠ v`.  Here `r` is the period and `v` the
width of `μ`; `N_J = r + v`, `S = N_E = N_U = M r + v`, `Q = S - w`, `δ = v - w`.

`twoCopy` is the two-copy diagram `Row₂ ∘_ω E`.  `keyedAdj` is the keyed adjugate of a profile,
indexed by the beta values of its rows and columns and zero at absent flags.  `Mates` is the
pair of open mate implications `ph:UM`, and `CurrentEq` is the equality `ph:current`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix

/-- The row of two cells. -/
def row2 : Diagram := {(0, 0), (0, 1)}

/-- The two-copy diagram `Row₂ ∘_ω E` of a marked inner. -/
def twoCopy (ω : MarkedInner) : Diagram := ω.compose row2

/-- The data of `ph:landing`. -/
structure LandingData where
  /-- The full marked inner of the finer `J`: `μ.E = J`. -/
  μ : MarkedInner
  /-- The first factor of `E = V ∘_μ J`. -/
  V : Diagram
  /-- The first factor of `U = V' ∘_μ J`. -/
  V' : Diagram
  /-- The original upper width. -/
  w : ℕ
  legal : μ.IsLegal
  connV : IsConnectedSkew V
  connV' : IsConnectedSkew V'
  span_ge : 3 ≤ span V
  span_eq : span V = span V'
  schur_eq : cellSchur V = cellSchur V'
  ne : ∀ t : ℤ × ℤ, V' ≠ translate t V
  minimal : (⟨V, μ⟩ : Chart).IsSourceMinimal (μ.compose V)
  w_lt : (w : ℤ) < μ.period
  w_ne : w ≠ μ.width

namespace LandingData

/-- The source `E = V ∘_μ J`. -/
def E (L : LandingData) : Diagram := L.μ.compose L.V

/-- The source `U = V' ∘_μ J`. -/
def U (L : LandingData) : Diagram := L.μ.compose L.V'

/-- The common span `M` of the coarse factors. -/
def M (L : LandingData) : ℕ := span L.V

/-- The span `S = N_E` of the source. -/
def S (L : LandingData) : ℤ := (span L.E : ℤ)

/-- The raising weight `Q = S - w`. -/
def Q (L : LandingData) : ℤ := L.S - L.w

/-- The offset `δ = v - w` of the finer width from the original upper width. -/
def δ (L : LandingData) : ℤ := (L.μ.width : ℤ) - L.w

/-- The upper width differs from the finer width at a landing. -/
theorem delta_ne_zero (L : LandingData) : L.δ ≠ 0 := by
  have := L.w_ne
  unfold δ
  omega

end LandingData

/-- The original upper mark of a landing: a legal mark `ω` on the source `E = V ∘_μ J` of the
original width `w`.  The two-copy diagram of the source is `twoCopy ω`. -/
structure OriginalMark (L : LandingData) where
  ω : MarkedInner
  legal : ω.IsLegal
  inner : ω.E = L.E
  width_eq : ω.width = L.w

/-- The row beta values `X_D` of a connected diagram. -/
noncomputable def betaX (D : Diagram) : Finset ℤ :=
  Finset.univ.image (cellProfile D).2.xi

/-- The column beta values `Y_D` of a connected diagram. -/
noncomputable def betaY (D : Diagram) : Finset ℤ :=
  Finset.univ.image (cellProfile D).2.zeta

/-- The open mate implications `ph:UM` of a source `D` with upper width `w`. -/
def Mates (D : Diagram) (w Q : ℤ) : Prop :=
  (∀ x ∈ betaX D, 0 < x → x < w → Q + x ∈ betaX D) ∧
    ∀ y ∈ betaY D, Q < y → y < (span D : ℤ) → y - Q ∈ betaY D

/-- The keyed adjugate of a profile: the adjugate entry of the column with beta value `y` and the
row with beta value `x`, and zero at an absent flag. -/
noncomputable def keyedAdj {n : ℕ} (P : Profile n) (x y : ℤ) : Lambda := by
  classical
  exact if hx : ∃ i, P.xi i = x then
    if hy : ∃ j, P.zeta j = y then adjugate (jtMatrix P 0) hy.choose hx.choose else 0
  else 0

/-- The keyed coarse adjugate `𝒜_D(x, y)` of a connected diagram. -/
noncomputable def diagramAdj (D : Diagram) (x y : ℤ) : Lambda :=
  keyedAdj (cellProfile D).2 x y

/-- The raised trace `T_Q` of a connected diagram. -/
noncomputable def diagramRaisedTrace (D : Diagram) (Q : ℤ) : Lambda :=
  raisedTrace (cellProfile D).2 Q

/-- `ph:current`: the raised currents of `E` and `U` agree. -/
def CurrentEq (L : LandingData) : Prop :=
  diagramRaisedTrace L.E L.Q = diagramRaisedTrace L.U L.Q

/-- The assertion of `ph:activation`: the current equality and the mate implications on both
sources. -/
def ActivationStatement (L : LandingData) : Prop :=
  CurrentEq L ∧ Mates L.E L.w L.Q ∧ Mates L.U L.w L.Q

end SkewRibbonRecognition.Comparison
