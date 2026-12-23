/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSide.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinFreeForm
import SkewRestorationClock.Windows.BordersLift

/-!
# Integrality and unit constants of the end inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): the end inputs below `p` are quotients of polynomials in the letters
`h_k`, `k < s`, with a nonzero denominator free of `h_s`, which is prime to `f` because `f`
involves `h_s`; every input has constant term `1`.

`Setting.sideC_of_cuts`: `SideC` from `p ≤ s`, `p ≤ span P₂` and the balance of the proper flags of
the mate and of its half-turn at `p` (the hypotheses of `Setting.freeFormC_of_cuts`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

include S

theorem notMem_vars_of_lt (a : Lambda) (ha : ∀ v ∈ a.vars, (v : ℕ) < s) : s.toPNat' ∉ a.vars :=
  fun hv => by
    have := ha _ hv
    rw [Nat.toPNat'_coe, if_pos S.hs] at this
    omega

theorem fLoc_of_free {x : LambdaField}
    (h : ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < s) ∧ (∀ v ∈ b.vars, (v : ℕ) < s) ∧
      x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a) : FLoc f x := by
  obtain ⟨a, b, hb, ha, hb', h⟩ := h
  exact ⟨a, b, not_dvd_of_free S.top_mem (S.notMem_vars_of_lt b hb') hb, h⟩

theorem coeff_fwd_ge (i : ℕ) {k : ℕ} (hk : p ≤ k) : coeff k (S.fwd i) = 0 := by
  unfold fwd; rw [coeff_truncP, if_neg (by omega)]

theorem coeff_turn_ge (i : ℕ) {k : ℕ} (hk : p ≤ k) : coeff k (S.turn i) = 0 := by
  unfold turn; rw [coeff_truncP, if_neg (by omega)]

theorem fwd_of_gt {i : ℕ} (hi : S.O₂.r < i) : S.fwd i = truncP p 1 := by
  unfold fwd
  rw [if_neg (by omega : i ≠ 0), if_neg (by omega : ¬ i ≤ S.O₂.r)]

theorem turn_of_out {i : ℕ} (h1 : ¬ i = S.O₂.r + 1) (h2 : ¬ (1 ≤ i ∧ i ≤ S.O₂.r)) :
    S.turn i = truncP p 1 := by
  unfold turn
  rw [if_neg h1, if_neg h2]

theorem fLoc_truncP_one (k : ℕ) : FLoc f (coeff k (truncP p (1 : PowerSeries LambdaField))) := by
  rw [coeff_truncP]
  split_ifs
  · rw [coeff_one]
    split_ifs
    · exact FLoc.one S.hf
    · exact FLoc.zero S.hf
  · exact FLoc.zero S.hf

theorem const_truncP_one : constantCoeff (truncP p (1 : PowerSeries LambdaField)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_truncP, if_pos S.hp, coeff_one, if_pos rfl]

/-- **`SideC`**: every end input below `p` is integral at `f` with constant term `1`. -/
theorem sideC_of_cuts (hps : p ≤ s) (hpP : p ≤ Prof.span P₂)
    (hcutF : Bal (profRows P₂) (profCols P₂) p)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p) : S.SideC where
  fwd_loc i k := by
    by_cases hk : k < p
    · by_cases hi : i ≤ S.O₂.r
      · exact S.fLoc_of_free (S.fwd_free hps hpP hcutF hi hk)
      · rw [S.fwd_of_gt (by omega)]; exact S.fLoc_truncP_one k
    · rw [S.coeff_fwd_ge i (by omega)]; exact FLoc.zero S.hf
  turn_loc i k := by
    by_cases hk : k < p
    · by_cases hi : 1 ≤ i ∧ i ≤ S.O₂.r + 1
      · exact S.fLoc_of_free (S.turn_free hps hpP hcutT hi.1 hi.2 hk)
      · rw [S.turn_of_out (by omega) (by omega)]; exact S.fLoc_truncP_one k
    · rw [S.coeff_turn_ge i (by omega)]; exact FLoc.zero S.hf
  fwd_const i := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    by_cases hi : i ≤ S.O₂.r
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [S.coeff_fwd_parent S.hp, coeff_zero_eq_constantCoeff_apply]
        exact Prof.unitU_zero P₂
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [S.coeff_fwd_child (by omega) S.hp, coeff_zero_eq_constantCoeff_apply]
        exact Prof.unitU_zero _
    · rw [S.fwd_of_gt (by omega), coeff_zero_eq_constantCoeff_apply]; exact S.const_truncP_one
  turn_const i := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ S.O₂.r + 1
    · by_cases hir : i = S.O₂.r + 1
      · subst hir
        rw [S.coeff_turn_parent S.hp, coeff_zero_eq_constantCoeff_apply]
        exact Prof.unitU_zero _
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [S.coeff_turn_child (by omega) S.hp, coeff_zero_eq_constantCoeff_apply]
        exact Prof.unitU_zero _
    · rw [S.turn_of_out (by omega) (by omega), coeff_zero_eq_constantCoeff_apply]
      exact S.const_truncP_one

end Setting

end SkewRestorationClock.Windows
