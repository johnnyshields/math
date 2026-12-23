/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinFinal.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinChain

/-!
# The blocks of `lem:windows` from the named inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`Setting.concreteBlocks` assembles `ConcreteBlocks S P₂.cells S.cellOf` from

* `p ≤ s` and `p ≤ span P₂`;
* the balance of the proper flags of the mate and of its half-turn at `p` (`hcutF`, `hcutT`);
* the last gap `p ≤ span P₂ - e (r - 1)`;
* `ChainSource`: the source product `P` and the products of the matched source borders and of the
  children.

`Setting.windows_of_inputs` is the conclusion for the large intervals of `Setting.cellOf`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The cut hypotheses of the second clause of `lem:windows`** ("the cuts before `p` from each
end hold in the parent and in the proper parts of the children"): the large span, the length of
the parent and of its last gap, and the balance of the proper flags of the mate and of its
half-turn at `p`. -/
def ParentCuts : Prop :=
  p ≤ s ∧ p ≤ Prof.span P₂ ∧ Bal (profRows P₂) (profCols P₂) p ∧
    Bal (profRows P₂.rotate) (profCols P₂.rotate) p ∧ p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1)

/-- **`ConcreteBlocks` from the named inputs.** -/
theorem concreteBlocks (hps : p ≤ s) (hpP : p ≤ Prof.span P₂)
    (hcutF : Bal (profRows P₂) (profCols P₂) p)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p)
    (hlast : p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1)) (hsrc : S.ChainSource) :
    ConcreteBlocks S P₂.cells S.cellOf where
  chain_hyp := fun hm => S.chainHypC_of_source hm hps hlast hsrc
  side := S.sideC_of_cuts hps hpP hcutF hcutT
  free := S.freeFormC_of_cuts hps hpP hcutF hcutT
  windows := fun hI => S.windowsAgree_of_inputs hps hpP hI

/-- **The windows of the large intervals** agree with those of the mate, from the named inputs. -/
theorem windows_of_inputs (hps : p ≤ s) (hpP : p ≤ Prof.span P₂)
    (hcutF : Bal (profRows P₂) (profCols P₂) p)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p)
    (hlast : p ≤ Prof.span P₂ - S.O₂.e (S.O₂.r - 1)) (hsrc : S.ChainSource) :
    ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells := by
  have B := S.concreteBlocks hps hpP hcutF hcutT hlast hsrc
  have hm := S.matchingC
  have hc := S.chainC_of_hyp B.side (B.chain_hyp hm)
  have hi := S.inputsC_of_chain B.free hc
  exact B.windows hi

end Setting

end SkewRestorationClock.Windows

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- `lem:windows`, second clause, from `ParentCuts` and `ChainSource`. -/
theorem Setting.windows_of_parentCuts (S : Setting p w s f P₁ P₂) (h : S.ParentCuts)
    (hsrc : S.ChainSource) : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells :=
  S.windows_of_inputs h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hsrc

end SkewRestorationClock.Windows
