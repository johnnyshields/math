/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleKth
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# A profile from position flags

The proper row positions `R` and proper column positions `C` of a weak forest, both in `(0, N)` with
equal cardinality `n` and nonnegative prefix height, together with the top label `N`, are the
beta lists `ξ = (N, R ↓)`, `ζ = (C ↓, 0)` of a profile with `n + 1` rows.  A column coinciding with a
row is the overlap `ζ_j = ξ_{j+1}`, a scalar unit.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The beta pair of position flags. -/
noncomputable def flagBetaPair (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) :
    Profile.BetaPair n where
  xi i := if h : i.val = 0 then (N : ℤ) else (R.orderEmbOfFin hR ⟨n - i.val, by omega⟩ : ℕ)
  zeta i := if h : i.val = n then 0 else (C.orderEmbOfFin hC ⟨n - 1 - i.val, by omega⟩ : ℕ)
  xi_strictAnti := by
    intro i j hij
    have hij' := Fin.lt_def.mp hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, dite_true, dite_false]
      have := hN _ (R.orderEmbOfFin_mem hR ⟨n - j.val, by omega⟩)
      exact_mod_cast this
    · have hj : j.val ≠ 0 := by omega
      simp only [hi, hj, dite_false]
      have := (R.orderEmbOfFin hR).strictMono (show (⟨n - j.val, by omega⟩ : Fin n) <
        ⟨n - i.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
      exact_mod_cast this
  zeta_strictAnti := by
    intro i j hij
    have hij' := Fin.lt_def.mp hij
    by_cases hj : j.val = n
    · have hi : i.val ≠ n := by omega
      simp only [hj, hi, dite_true, dite_false]
      have := hCpos _ (C.orderEmbOfFin_mem hC ⟨n - 1 - i.val, by omega⟩)
      exact_mod_cast this
    · have hi : i.val ≠ n := by omega
      simp only [hj, hi, dite_false]
      have := (C.orderEmbOfFin hC).strictMono (show (⟨n - 1 - j.val, by omega⟩ : Fin n) <
        ⟨n - 1 - i.val, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
      exact_mod_cast this
  zeta_last := by simp
  zeta_le_xi_succ := by
    intro j
    have hj : j.val ≠ n := by have := j.isLt; omega
    have hs : ¬ (j.val + 1 = 0) := by omega
    simp only [Fin.val_castSucc, Fin.val_succ, hj, hs, dite_false]
    have := Kth.kth_col_le_kth_row R C n hR hC hh ⟨n - 1 - j.val, by omega⟩
    have e : (⟨n - (j.val + 1), by omega⟩ : Fin n) = ⟨n - 1 - j.val, by omega⟩ :=
      Fin.ext (by simp only; omega)
    rw [e]
    exact_mod_cast this
  xi_last_pos := by
    by_cases h0 : n = 0
    · subst h0; simpa using hNpos
    · simp only [Fin.val_last, h0, dite_false]
      have := hRpos _ (R.orderEmbOfFin_mem hR ⟨n - n, by omega⟩)
      exact_mod_cast this

/-- The profile of position flags. -/
noncomputable def flagProfile (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) :
    Profile n :=
  Profile.ofBetaPair (flagBetaPair R C n hR hC N hN hNpos hRpos hCpos hh)

/-- The beta lists of the flag profile are the flag lists. -/
theorem flagProfile_lists (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) :
    (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).xi =
        (flagBetaPair R C n hR hC N hN hNpos hRpos hCpos hh).xi ∧
      (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).zeta =
        (flagBetaPair R C n hR hC N hN hNpos hRpos hCpos hh).zeta := by
  have hP : Profile.toBetaPair (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh) =
      flagBetaPair R C n hR hC N hN hNpos hRpos hCpos hh :=
    Profile.equivBetaPair.right_inv _
  exact ⟨congrArg Profile.BetaPair.xi hP, congrArg Profile.BetaPair.zeta hP⟩

/-- The top label of the flag profile. -/
theorem flagProfile_xi_zero (R C : Finset ℕ) (n : ℕ) (hR : R.card = n) (hC : C.card = n)
    (N : ℕ) (hN : ∀ x ∈ R, x < N) (hNpos : 0 < N) (hRpos : ∀ x ∈ R, 0 < x)
    (hCpos : ∀ y ∈ C, 0 < y) (hh : ∀ x, (R.filter (· ≤ x)).card ≤ (C.filter (· ≤ x)).card) :
    (flagProfile R C n hR hC N hN hNpos hRpos hCpos hh).xi 0 = N := by
  rw [(flagProfile_lists R C n hR hC N hN hNpos hRpos hCpos hh).1]
  simp [flagBetaPair]

end SkewRestorationBash
