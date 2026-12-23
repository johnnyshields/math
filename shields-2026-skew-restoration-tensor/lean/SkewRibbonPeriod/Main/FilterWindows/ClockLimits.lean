-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ClockLimits.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ClockLimits.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ClockLimits.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.OrdinaryBranch

/-!
# The clock identity and the Boolean state from the Boolean limit

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `lem:boolean`, `eq:clock-infinity`) and section "Type and clock
compatibility" (`prop:clocks`, `eq:complementary`).

`OrdBooleanLimit` is the content of `lem:boolean` for an ordinary zero of `S ∈ {F, AT F}` at an
arbitrary clock `λ`: the limits `e_R`, `e_L ∈ {0, 1}` of the two cap responses satisfy
`λ (1 - e_R - e_L) = a + σ - τ` (`eq:clock-infinity`), and `e_R = 0` (`e_L = 0`) exactly when `σ` is
not an added upper column (`τ` not an added lower row) of the `q`-returns.  From it,
`ClockIdentity` and `BooleanQState` are scalar algebra, since `a + σ - τ > 0`
(`capClock_pos`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **`lem:boolean` for an ordinary zero at any clock** (`eq:clock-infinity`). -/
def OrdBooleanLimit : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ}
    {σ τ : ℤ}, CapCtx c A B g L r σ τ → ¬ χ'.ω.case.IsMixed → ∀ S : Diagram,
    (S = F ∨ S = antitranspose F) → ∀ lam : ℚ,
    clockDer (B * g) lam (cellProfile S).2.schur = 0 →
    ∃ eR eL : ℚ, (eR = 0 ∨ eR = 1) ∧ (eL = 0 ∨ eL = 1) ∧
      lam * (1 - eR - eL) = capClock B g L σ τ ∧
      (eR = 0 → σ ∈ refColsOf S ((B * g : ℕ) : ℤ) r → σ ∈ Cplus S r) ∧
      (eL = 0 → τ ∈ lowRowsOf S ((B * g : ℕ) : ℤ) r → τ ∈ Iminus S r)

section

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- The clock `a + σ - τ` is positive. -/
theorem capClock_pos (x : CapCtx c A B g L r σ τ) : 0 < capClock B g L σ τ := by
  have hAL := hAL_source x
  have h1 := x.hBA
  have h2 := x.hrg
  have h3 := x.hr0
  have h4 := x.hτc
  have h5 := x.hσ0
  have hLB : B + 1 ≤ L := by omega
  have hg : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ hLB
  have hg' : ((B + 1) * g : ℤ) ≤ (L * g : ℕ) := by exact_mod_cast hg
  have hBg : (((B * g : ℕ) : ℤ)) = B * g := by push_cast; ring
  unfold capClock
  have : (0 : ℤ) < (((L * g : ℕ) : ℤ) - (B * g : ℕ) + σ - τ) := by
    rw [hBg] at *
    have : ((B + 1) * g : ℤ) = B * g + g := by ring
    have hgr : (r : ℤ) < g := by exact_mod_cast h2
    omega
  exact_mod_cast this

/-- **`ClockIdentity` from the Boolean limit.** -/
theorem clockIdentity_of_limit (h : OrdBooleanLimit) : ClockIdentity := by
  intro n F H χ χ' c A B g L r σ τ x hm lam hz
  obtain ⟨eR, eL, hR, hL, hlam, -, -⟩ := h c x hm F (Or.inl rfl) lam hz
  have hpos := capClock_pos x
  rcases hR with rfl | rfl <;> rcases hL with rfl | rfl
  · left; linarith
  · simp at hlam; linarith
  · simp at hlam; linarith
  · right; linarith

/-- **`BooleanQState` from the Boolean limit.** -/
theorem booleanQState_of_limit (h : OrdBooleanLimit) : BooleanQState := by
  intro n F H χ χ' c A B g L r σ τ x hm S hS hz
  obtain ⟨eR, eL, hR, hL, hlam, h1, h2⟩ :=
    h c x hm S hS (capClock B g L σ τ) hz
  have hpos := capClock_pos x
  have : 1 - eR - eL = 1 := by
    have := mul_left_cancel₀ hpos.ne' (hlam.trans (mul_one _).symm)
    exact this
  rcases hR with rfl | rfl <;> rcases hL with rfl | rfl
  · exact ⟨h1 rfl, h2 rfl⟩
  all_goals norm_num at this

end

end SkewRibbonPeriod
