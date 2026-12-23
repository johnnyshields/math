/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/MixedTrialChildren.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.TrialFinal
import SkewRestorationClock.Probes.TrialRefl
import SkewRestorationClock.Grid.LargePrimeOccurrences

/-!
# The children of a trial with several large primes

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): the trial `T_K` on the actual layout of the mate, with its actual
coarse children on their disjoint closed intervals.

`Probes.lemPrivateReturn_final_of_trial` takes one `Setting S`, for one prime, whose occurrences are
all the children (`hr`, `hchart`, `ha`, `hs`, `hocc`).  With several large primes each child has its
own prime.  `ChildSetting` is the datum of one child: a `Setting` of the prime of the child whose
occurrence `k` is the child, with its chart.  The three places where the proof of
`lemPrivateReturn_final_of_trial` reads `S` are replaced by:

* `hmate_of_childSetting`: the words of the mate on the interval of a child are those of the
  composite of the child (`hmate`);
* `isPosComp_of_childSetting`: the interval of a child is a positive component of the mate (`hint`);
* `largePosComps_of_children`, `largePosCompsRefl_of_children`: the layouts of the two readings
  (`hlayP`, `hlayM`) from `LargeAreChildren`, with per-child spans.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Probes SkewRestorationClock.Words SkewRestorationClock.Ribbon

/-- **A child of a trial with its own `Setting`**: the prime of the composite of the child `Di` at
the grid position `ai`, an occurrence `k` of it in the mate with the chart of the child. -/
def ChildSetting {n₂ : ℕ} (P₂ : Profile n₂) (ω : MarkedInner) (p : ℕ) (Di : Diagram) (ai : ℕ) :
    Prop :=
  ∃ (n₁ s : ℕ) (f : Lambda) (P₁ : Profile n₁) (S : Windows.Setting p ω.width s f P₁ P₂)
    (k : ℕ) (v : ℤ × ℤ),
    k < S.O₂.r ∧ S.O₂.a (k + 1) = ai * p ∧ S.cellOf (k + 1) = translate v (ω.compose Di) ∧
      span Di * p + ω.width = s

/-- **The words of the mate on the interval of a child** (`hmate` of the trial theorem). -/
theorem hmate_of_childSetting {n₂ p ai : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {Di : Diagram}
    (hω : ω.IsLegal) (hp : ω.period = p) (hD : IsConnectedSkew Di)
    (h : ChildSetting P₂ ω p Di ai) {j : ℕ} (hj : j ≤ span Di * p + ω.width) :
    wordX P₂.cells (ai * p + j) = wordX (ω.compose Di) j ∧
      wordY P₂.cells (ai * p + j) = wordY (ω.compose Di) j := by
  obtain ⟨n₁, s, f, P₁, S, k, v, hk, ha, hv, hs⟩ := h
  exact hmate_of_setting S hD hω hp hk hv hs ha (by omega)

/-- **The interval of a child is a positive component of the mate** (`hint` of the trial
theorem). -/
theorem isPosComp_of_childSetting {n₂ p ai : ℕ} {P₂ : Profile n₂} {ω : MarkedInner}
    {Di : Diagram} (h : ChildSetting P₂ ω p Di ai) :
    IsPosComp (profRows P₂, profCols P₂) (ai * p) ((ai + span Di) * p + ω.width) := by
  obtain ⟨n₁, s, f, P₁, S, k, v, hk, ha, hv, hs⟩ := h
  have hc := S.O₂.flags.comp k hk
  have e := S.O₂.e_eq k hk
  have e2 : S.O₂.e k = (ai + span Di) * p + ω.width := by
    rw [e, ha, ← hs]; ring
  rw [ha, e2] at hc
  exact hc

/-- **`LargePosComps` of the trial layout from `LargeAreChildren`** (`hlayP`), with the spans of
the children. -/
theorem largePosComps_of_children {n₂ : ℕ} {P₂ : Profile n₂} {p w r : ℕ} {a : ℕ → ℕ}
    {D : ℕ → Diagram} (h : LargeAreChildren P₂ p w r a (fun i => span (D i))) :
    LargePosComps P₂ (trialLarge r a D) p w := by
  intro A B hc hspan
  obtain ⟨i, hi, hA, hB⟩ := h A B hc hspan
  beta_reduce at hB
  exact ⟨a i, span (D i), ⟨i, hi, rfl, rfl⟩, by omega, by omega⟩

/-- **`LargePosCompsRefl` of the reflected trial layout from `LargeAreChildren`** (`hlayM`). -/
theorem largePosCompsRefl_of_children {n₂ : ℕ} {P₂ : Profile n₂} {p w r M : ℕ} {a : ℕ → ℕ}
    {D : ℕ → Diagram} (hlay : TrialLayout r M a D) (hm : Prof.span P₂ = M * p + w)
    (h : LargeAreChildren P₂ p w r a (fun i => span (D i))) :
    LargePosCompsRefl P₂ (trialLargeRefl r M a D) p w := by
  intro A B hc hspan
  obtain ⟨i, hi, hA, hB⟩ := h A B hc hspan
  beta_reduce at hB
  have hfin := hlay.fin i hi
  obtain ⟨c, hc'⟩ : ∃ c, M = c + a i + span (D i) := ⟨M - a i - span (D i), by omega⟩
  have e : M * p = c * p + a i * p + span (D i) * p := by rw [hc']; ring
  have e2 : (c + span (D i)) * p = c * p + span (D i) * p := by ring
  have e3 : (a i + span (D i)) * p = a i * p + span (D i) * p := by ring
  refine ⟨c, span (D i), ⟨by omega, ?_⟩, ?_, ?_⟩
  · have : M - c - span (D i) = a i := by omega
    rw [this]; exact ⟨i, hi, rfl, rfl⟩
  · rw [hm, hB]; omega
  · rw [hm, hA]; omega

end SkewRestorationClock.Grid
