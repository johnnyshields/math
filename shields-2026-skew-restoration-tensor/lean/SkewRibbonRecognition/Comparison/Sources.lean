-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/Sources.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/Sources.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/Sources.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.Defs

/-!
# The finer source, the actual upper, windows and the mark cofactor gauge

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:mixed-flags`) and the objects
named in the heading of `ph:pinches` and `ph:mixed-upper-sign` (`app:endpoints`).

* `FinerKind`, `finerKind`: ordinary `(a)`, `(b)`, mixed `(c)`, `(d)`, or empty, read off the
  marked inner `μ` of the finer `J = μ.E`.
* `Finer`: a legal marked inner with its central contacts `s`, `t` (the middle phases) when its
  width is positive.
* `Upper`: an actual positive upper `η` of width `0 < w < v` on a finer, with `δ = v - w` and the
  upper's own contacts `t_Ω`, `s_Ω` (the middle phases of `η`; `t_Ω < s_Ω` in the mixed types).
* `heightAt`, `indX`, `indY`: the height at content `k` of the southwest normalization, and the
  indicators of the row and column beta values of a connected diagram.
* `markCofactor W i j`: the signed cofactor `A_{i,j}(W)`, the adjugate entry of the Jacobi--Trudi
  matrix of `W` at the row with beta value `i` and the column with beta value `j`, zero at an
  absent flag.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-- The kind of a finer source. -/
inductive FinerKind
  | ordA | ordB | mixedC | mixedD | empty
  deriving DecidableEq

/-- The kind of the marked inner `μ`: empty at width zero, else by its attachment case. -/
def finerKind (μ : MarkedInner) : FinerKind :=
  if μ.width = 0 then .empty else
    match μ.case with
    | .a => .ordA
    | .b => .ordB
    | .c => .mixedC
    | .d => .mixedD

/-- A finer source: a legal marked inner whose width is positive, with its central contacts
`s`, `t`. -/
structure Finer where
  μ : MarkedInner
  legal : μ.IsLegal
  /-- The central contact `s` of the lower tail. -/
  s : ℤ
  /-- The central contact `t` of the upper tail. -/
  t : ℤ
  phases : μ.width = 0 ∨ μ.IsPhases s t

/-- An actual positive upper of width `0 < w < v` on a finer. -/
structure Upper (F : Finer) where
  η : MarkedInner
  legal : η.IsLegal
  /-- The upper's contact `t_Ω`. -/
  tΩ : ℤ
  /-- The upper's contact `s_Ω`. -/
  sΩ : ℤ
  phases : η.IsPhases sΩ tΩ
  width_pos : 0 < η.width
  width_lt : η.width < F.μ.width
  mixed_contacts : η.case.IsMixed → tΩ < sΩ

namespace Upper

variable {F : Finer}

/-- The upper width `w`. -/
def w (U : Upper F) : ℤ := (U.η.width : ℤ)

/-- The offset `δ = v - w` of the finer width from the upper width. -/
def δ (U : Upper F) : ℤ := (F.μ.width : ℤ) - U.w

end Upper

/-- The height at content `k` of the southwest normalization of `D`. -/
def heightAt (D : Diagram) (k : ℤ) : ℤ := height (normalize D) k

/-- The indicator that `x` is a row beta value of `D`. -/
noncomputable def indX (D : Diagram) (x : ℤ) : ℤ := by
  classical
  exact if x ∈ betaX D then 1 else 0

/-- The indicator that `y` is a column beta value of `D`. -/
noncomputable def indY (D : Diagram) (y : ℤ) : ℤ := by
  classical
  exact if y ∈ betaY D then 1 else 0

/-- The signed mark cofactor `A_{i,j}(W)`. -/
noncomputable def markCofactor (W : Diagram) (i j : ℤ) : Lambda :=
  diagramAdj W i j

end SkewRibbonRecognition.Comparison
