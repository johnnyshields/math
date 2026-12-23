-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/Defs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/Defs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/Defs.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Defs
import SkewRibbonPeriod.Response.ShiftedGradient
import SkewRibbonPeriod.Geometry.Propagation

/-!
# Statements of the one-coincident exit

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`; `lem:one-coincident-entry`, `lem:coincident-reader`, `prop:one-coincident`,
`eq:all-coincident-clocks`, `eq:two-coincident-counts`).

* `ClockEquation S B g r` is `eq:all-coincident-clocks` for the source `S` (`Q_S = ± s_S`): one of
  `𝔇_{Bg}(rg) s_S = 0`, `𝔇_{Bg}(-rg) s_S = 0`, `δ_{Bg} s_S = 0`.
* `bandComponents S g u i` are the edge components of the interior `S^-` lying in the marked window
  of band `i`; `SingleMarkedClass` is the common Schur class of the internal marked components.
* `HasPHeights S D v` is the property `𝒫(D, v)` of `sec:geometry`: periodic height and the
  singleton diagonals.
* `ReaderData` collects the hypotheses of `lem:coincident-reader` on a coincident source in its
  ordinary-(a) row frame, and `CoincidentReaderStatement` is the lemma.
* `CoincidentEntryStatement` is `lem:one-coincident-entry` together with the clock supplied by the
  original counterpart chart, in the frame of the reader.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- `eq:all-coincident-clocks`: the three whole equations an original counterpart chart supplies
on the source `S`, with the clock `r g`. -/
def ClockEquation (S : Diagram) (B g r : ℕ) : Prop :=
  Response.clockDer (B * g) ((r * g : ℕ) : ℚ) (cellSchur S) = 0 ∨
  Response.clockDer (B * g) (-((r * g : ℕ) : ℚ)) (cellSchur S) = 0 ∨
  Response.hallDer (B * g) (cellSchur S) = 0

/-- The edge components of the interior of `S` lying in the marked window of band `i`:
the contents `[c₀ + i g, c₀ + i g + u - 1]`, `c₀` the least content of `S`. -/
noncomputable def bandComponents (S : Diagram) (g u i : ℕ) : Finset Diagram :=
  open Classical in
  (edgeComponents (interior S)).filter fun C =>
    C.Nonempty ∧ ∀ x ∈ C, minContent S + ((i * g : ℕ) : ℤ) ≤ content x ∧
      content x ≤ minContent S + ((i * g : ℕ) : ℤ) + u - 1

/-- Every internal band `1 ≤ i < L` carries marked components, all of one Schur class. -/
def SingleMarkedClass (S : Diagram) (g u L : ℕ) : Prop :=
  ∃ φ : Lambda, ∀ i, 1 ≤ i → i < L →
    (bandComponents S g u i).Nonempty ∧ ∀ C ∈ bandComponents S g u i, cellSchur C = φ

/-- Every component of the corner `S^-` has span below `g`. -/
def LowCorner (S : Diagram) (g : ℕ) : Prop :=
  ∀ C ∈ edgeComponents (interior S), span C < g

/-- The property `𝒫(D, v)`: a connected diagram of span `L D + v` whose height is `D`-periodic on
the open middle `v < k < L D` and whose diagonals `v + j D` and `(j + 1) D - 1` are singletons. -/
def HasPHeights (S : Diagram) (D v : ℕ) : Prop :=
  IsConnectedSkew S ∧ v < D ∧ span S = (span S / D) * D + v ∧
    (∀ k : ℕ, v < k → k + D < (span S / D) * D →
      height S (minContent S + ((k + D : ℕ) : ℤ)) = height S (minContent S + k)) ∧
    ∀ j : ℕ, j < span S / D →
      IsSingletonAt S ((v + j * D : ℕ) : ℤ) ∧ IsSingletonAt S ((((j + 1) * D - 1 : ℕ)) : ℤ)

/-- The hypotheses of `lem:coincident-reader` on a coincident source `S` in its permitted
ordinary-(a) row frame: a source-minimal chart `χ` of `S` with case-(a) mark of period `A g`, width
`u` and coincident phase `0 < τ < u`, on a row outer of `m ≥ 2` cells; the other original period
is `B g`, `gcd (A, B) = 1`, `A, B ≥ 2`, and `L = m A`; either the primitive two-coincident
regime `L = A B`, `m = B`, or the one-coincident regime `L = j B + k` with `m, j ≥ 2`, `k ≥ 1`;
the comparison range is `r = L - B`.  The supplied data: whole `𝒫(g, u)` heights, whole low
corner, one marked-component class, and the `A g`-periodic words of the original row chart on the
interior `u < k < L g`. -/
structure ReaderData (S : Diagram) (χ : Chart) (A B g u m j k L r : ℕ) : Prop where
  minimal : χ.IsSourceMinimal S
  case_a : χ.ω.case = .a
  outer_row : IsRowDiagram χ.D
  outer_span : span χ.D = m
  outer_two : 2 ≤ m
  period : χ.ω.period = ((A * g : ℕ) : ℤ)
  width : χ.ω.width = u
  width_two : 2 ≤ u
  width_lt : u < g
  coincident : phaseS χ.ω = phaseT χ.ω ∧ 0 < phaseS χ.ω ∧ phaseS χ.ω < u
  A_two : 2 ≤ A
  B_two : 2 ≤ B
  coprime : Nat.Coprime A B
  L_eq : L = m * A
  regime : (L = A * B ∧ m = B) ∨ (2 ≤ m ∧ 2 ≤ j ∧ 1 ≤ k ∧ L = j * B + k)
  range_eq : r = L - B
  span_eq : span S = L * g + u
  heights : HasPHeights S g u
  corner : LowCorner S g
  marked_class : SingleMarkedClass S g u L
  perA : ∀ k, u < k → k + A * g < L * g →
    wordA S ((k + A * g : ℕ) : ℤ) = wordA S (k : ℤ)
  perB : ∀ k, u < k → k + A * g < L * g →
    wordB S ((k + A * g : ℕ) : ℤ) = wordB S (k : ℤ)

/-- **`lem:coincident-reader`.**  Under the supplied data the original counterpart cannot supply
any of the three clock equations on the coincident source. -/
def CoincidentReaderStatement : Prop :=
  ∀ (S : Diagram) (χ : Chart) (A B g u m j k L r : ℕ),
    ReaderData S χ A B g u m j k L r → ClockEquation S B g r → False

/-- The whole-identity synchronization of `lem:coincident-reader`: under the supplied data, any of
the clock equations makes the boundary words of the source invariant under the shift by `B g` on
the interior (the literal marked slots `B_0 = ⋯ = B_L` and the private records of period `B`).
This is the residue calculation of the proof, from the marked floor to the contact rigidity. -/
def ClockSynchronization : Prop :=
  ∀ (S : Diagram) (χ : Chart) (A B g u m j k L r : ℕ),
    ReaderData S χ A B g u m j k L r → ClockEquation S B g r →
      (∀ k, u < k → k + B * g < L * g →
        wordA S ((k + B * g : ℕ) : ℤ) = wordA S (k : ℤ)) ∧
      (∀ k, u < k → k + B * g < L * g →
        wordB S ((k + B * g : ℕ) : ℤ) = wordB S (k : ℤ))

/-- **`lem:one-coincident-entry`, with the clock.**  An original nondividing comparison with
exactly one positive coincident mark has its coincident source in the frame of the reader, with all
the supplied data, and the original counterpart supplies a clock equation on it
(`prop:clocks`). -/
def CoincidentEntryStatement : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω ≠ .empty → markKind χ'.ω ≠ .empty →
    (markKind χ.ω = .coincident ∨ markKind χ'.ω = .coincident) →
    ¬ (markKind χ.ω = .coincident ∧ markKind χ'.ω = .coincident) →
    ∃ (S : Diagram) (χS : Chart) (A B g u m j k L r : ℕ),
      ReaderData S χS A B g u m j k L r ∧ ClockEquation S B g r

end SkewRibbonPeriod
