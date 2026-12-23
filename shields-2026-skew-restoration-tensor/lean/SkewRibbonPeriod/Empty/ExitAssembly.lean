-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ExitAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ExitAssembly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ExitAssembly.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.ExitOne
import SkewRibbonPeriod.Empty.ExitRows

/-!
# Assembly of the empty exit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`), from the chart geometry of `lem:empty-seams`.

`EmptySeamsFactors` is that geometry, one Prop in the paper's two branches, every datum tied to the
comparison.  For an original comparison with two empty marks and nondividing periods:

* `μ ≥ 2`: the outer factors of `eq:empty-outer-factors`, `D = T ∘_∅ V_B` and `C = T' ∘_∅ V_A`
  for proper ribbons `T`, `T'` and lines `V_B`, `V_A` of `B` and `A` cells, `B p = A q`
  (`OuterLineSplit`; `outerLineSplit_of_rows` supplies it from the row lengths);
* `μ = 1`: window data of the fine parent `H` (or of its antitranspose), with the reconstruction
  "equal windows give `B_1 = ⋯ = B_B`", i.e. a factor `U = B_0 ∘_∅ V_B` of the competing native.

`emptyExit_of_factors` closes both branches: the `μ ≥ 2` reassociation, weighted peeling,
`lem:oim` and lower key invariance (`empty_exit_of_splits`, the equal cell counts `|T| = |T'|` from
the span law); for `μ = 1` contact rigidity of the windows (`empty_exit_windows_of_rows`) and the
improved chart `(V_A ∘_∅ V_B) ∘_∅ B_0` against the minimality of `χ'`
(`empty_exit_of_native_factor`).  The geometry itself is `emptySeamsFactors`
(`SkewRibbonPeriod.Empty.SeamExit`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset SkewGluing Contacts

/-- The data of the `μ = 1` branch: the profile of the fine parent, the two row presentations and
the restored sets of the two windows. -/
structure EmptyWindowData where
  n : ℕ
  P : Profile n
  E : Diagram
  U : Diagram
  A : ℕ
  B : ℕ
  g : ℕ
  X : Finset ℤ
  Y : Finset ℤ
  ZE : Finset ℤ
  ZF : Finset ℤ
  hE : IsConnectedSkew E
  hU : IsConnectedSkew U
  hAB : Nat.Coprime A B
  hBA : B < A
  hB : 2 ≤ B
  hg : 1 ≤ g
  hpE : span E = A * g
  hqU : span U = B * g
  hF : cellSchur ((emptyMarkH E).compose (rowCells 0 (B : ℤ))) = P.schur
  hH : cellSchur ((emptyMarkH U).compose (rowCells 0 (A : ℤ))) = P.schur
  hN : P.xi 0 = ((A * B * g : ℕ) : ℤ)
  S : StandingF X Y ZE ZF (((B - 1) * g : ℕ) : ℤ) (((B - 1) * g : ℕ) : ℤ) 0
  hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, 0 < z ∧ z < (((B - 1) * g : ℕ) : ℤ)
  hEr : X ∪ ZE = rowsE (univ.image P.xi) (((B - 1) * g : ℕ) : ℤ)
  hEc : Y ∪ ZE = colsE (univ.image P.zeta) (((B - 1) * g : ℕ) : ℤ)
  hFr : X ∪ ZF = rowsF (univ.image P.xi) ((A * B * g - (B - 1) * g : ℕ) : ℤ)
  hFc : Y ∪ ZF = colsF (univ.image P.zeta) ((A * B * g - (B - 1) * g : ℕ) : ℤ)

/-- The factor `U = B_0 ∘_∅ V_B` of a native, `V_B` a line of at least two cells. -/
def NativeLineFactor (U : Diagram) : Prop :=
  ∃ (B₀ V : Diagram) (B : ℕ) (u : ℤ × ℤ), IsConnectedSkew B₀ ∧ IsConnectedSkew V ∧ IsLine V ∧
    V.card = B ∧ 2 ≤ B ∧ U = translate u ((emptyMarkH B₀).compose V)

/-- Window data of the `μ = 1` branch belonging to the comparison: the profile is that of `H`
and the inners are `E`, `U`, in the original frame or after a simultaneous antitransposition. -/
def EmptyWindowData.OfComparison (d : EmptyWindowData) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (_ : Comparison n F H χ χ') : Prop :=
  (d.P.schur = cellSchur H ∧ d.E = χ.ω.E ∧ d.U = χ'.ω.E) ∨
    (d.P.schur = cellSchur (antitranspose H) ∧ d.E = antitranspose χ.ω.E ∧
      d.U = antitranspose χ'.ω.E)

/-- **The chart geometry of `lem:empty-seams`.**  For every original comparison with two empty
marks and nondividing periods, either the outers factor as in `eq:empty-outer-factors` with
`μ ≥ 2`, or the comparison carries the window data of the `μ = 1` branch, and equal windows give
the line factor `U = B_0 ∘_∅ V_B` of the competing native. -/
def EmptySeamsFactors : Prop :=
  ∀ {n F H χ χ'} (c : Comparison n F H χ χ'), ¬ c.q ∣ c.p →
    markKind χ.ω = .empty → markKind χ'.ω = .empty →
    (∃ A B : ℕ, 2 ≤ B ∧ 2 ≤ A ∧ B * c.p = A * c.q ∧
      OuterLineSplit χ.D B ∧ OuterLineSplit χ'.D A) ∨
    (∃ d : EmptyWindowData, d.OfComparison c ∧ (d.ZE = d.ZF → NativeLineFactor χ'.ω.E))

/-- **`prop:empty-exit`**, from the chart geometry of `lem:empty-seams`. -/
theorem emptyExit_of_factors (hG : EmptySeamsFactors) : EmptyExit := by
  intro n F H χ χ' c hnd h1 h2
  rcases hG c hnd h1 h2 with ⟨A, B, hB, hA, hper, sD, sC⟩ | ⟨d, -, hd⟩
  · exact empty_exit_of_splits c h1 h2 hB hA hper sD sC
  · obtain ⟨B₀, V, B, u, hB₀, hV, hVl, hVB, hB, hU⟩ :=
      hd (empty_exit_windows_of_rows d.P d.hE d.hU d.hAB d.hBA d.hB d.hg d.hpE d.hqU d.hF d.hH
        d.hN d.S d.hint d.hEr d.hEc d.hFr d.hFc)
    exact empty_exit_of_native_factor c h2 hB₀ hV hVl hVB hB hU

end SkewRibbonPeriod
