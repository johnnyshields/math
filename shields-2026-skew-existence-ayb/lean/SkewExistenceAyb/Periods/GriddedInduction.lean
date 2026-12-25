/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.CyclicProduct
import SkewExistenceAyb.Periods.TwoStarts

/-!
# The induction on costs over the two gridded starts

The induction of `prop:stopped-period` along one progression of costs `r + m b₀`, on two gridded
starts.  The period `B` at smaller costs and the individual shifts `eq:strict-shifts`, which the
step at one cost uses, are proved here from the equations at all smaller costs.

`X k x` is the coefficient `A_x^{k b₀}`, `W m` the list at cost `r + m b₀` and `c k` the class of
`k b₀` in the cycle.
-/

namespace SkewExistenceAyb

open Finset

/-- `eq:terminal-square` with its older terms at every cost of the progression up to step `T`,
with the three older-term tests. -/
structure GriddedData {G K : Type*} [AddCommGroup G] [Field K] (H : AddSubgroup G) [Fintype H]
    (γ : G) (f : G → K) [Fintype (periodGroup H f)] (X W : ℕ → G → K) (c : ℕ → G)
    (old : ℕ → G → G → K) (T : ℕ) : Prop where
  /-- The leading cycle has period `h`. -/
  period : ∀ h ∈ H, ∀ x, f (x + h) = f x
  /-- The leading cycle is odd about `γ`. -/
  odd : ∀ x, f (γ - x) = -f x
  /-- The leading cycle is not zero. -/
  nonzero : ∃ x, f x ≠ 0
  /-- The coefficient of cost zero is the leading cycle. -/
  leading : X 0 = f
  /-- Cost zero does not move. -/
  shift_zero : c 0 = 0
  /-- `eq:terminal-square`. -/
  equation : ∀ n ≤ T, ∀ x y,
    ∑ k ∈ range (n + 1), (X k x * (W (n - k) (y + x + c k) - W (n - k) y)
      + X k y * (W (n - k) (x + y + c k) - W (n - k) x)) + old n x y = 0
  /-- No older term on two safe positions. -/
  old_safe : ∀ n ≤ T, ∀ x y, x - γ ∉ H → y - γ ∉ H → old n x y = 0
  /-- The older terms have zero mean on a nonzero class modulo `B`. -/
  old_mean_period : ∀ n ≤ T, ∀ x y, y ∉ periodGroup H f →
    ∑ k : periodGroup H f, old n x (y + k) = 0
  /-- The older terms have zero mean on a safe class against an unsafe first position. -/
  old_mean_step : ∀ n ≤ T, ∀ x y, x - γ ∈ H → y - γ ∉ H → ∑ k : H, old n x (y + k) = 0

variable {G K : Type*} [AddCommGroup G] [Finite G] [Field K] [CharZero K] {H : AddSubgroup G}
  [Fintype H] {γ : G} {f : G → K} [Fintype (periodGroup H f)] {X W : ℕ → G → K} {c : ℕ → G}
  {old : ℕ → G → G → K} {T : ℕ}

omit [CharZero K] [Finite G] [AddCommGroup G] in
/-- The convolution at total `n`, split into the leading term and the positive costs. -/
private theorem sum_split (F : ℕ → ℕ → K) (n : ℕ) :
    ∑ p ∈ antidiagonal n, F p.1 p.2 = F 0 n + ∑ k : Fin n, F (k + 1) (n - (k + 1)) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', add_comm, Nat.sub_zero,
    Fin.sum_univ_eq_sum_range (fun k => F (k + 1) (n - (k + 1)))]

/-- **The induction on costs for two gridded starts in `prop:stopped-period`.**  Every list on the
progression has period `B = ⟨h, supp f⟩`, and every active coefficient shifts every partner
whose combined cost fits, which is `eq:strict-shifts` on these classes. -/
theorem GriddedData.periodic_and_shifts (D : GriddedData H γ f X W c old T) :
    (∀ n ≤ T, ∀ w ∈ periodGroup H f, ∀ x, W n (x + w) = W n x) ∧
      ∀ v w, v + w ≤ T → ∀ x, X v x ≠ 0 → ∀ y, W w (y + (x + c v)) = W w y := by
  classical
  -- the individual products at totals where the full convolution vanishes
  have products : ∀ M, (∀ m ≤ M, ∀ x y,
        ∑ p ∈ antidiagonal m, X p.1 x * (W p.2 (y + (x + c p.1)) - W p.2 y) = 0) →
      ∀ v w, v + w ≤ M → ∀ x, X v x ≠ 0 → ∀ y, W w (y + (x + c v)) = W w y := by
    intro M hM v w hvw x hx y
    have h := mul_diff_eq_zero (fun k => X k x) (fun k => x + c k) W M
      (fun m hm => ⟨0, fun y => hM m hm x y⟩) hvw y
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hx)
  have main : ∀ n ≤ T, (∀ w ∈ periodGroup H f, ∀ x, W n (x + w) = W n x) ∧
      ∀ x y, ∑ p ∈ antidiagonal n, X p.1 x * (W p.2 (y + (x + c p.1)) - W p.2 y) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      have shifts : ∀ v w, v + w < n → ∀ x, X v x ≠ 0 → ∀ y,
          W w (y + (x + c v)) = W w y := by
        intro v w hvw
        refine products (v + w) (fun m hm x y => ?_) v w le_rfl
        exact (ih m (by omega) (by omega)).2 x y
      -- the data of the step at cost `n`
      have step : TwoStartsData (ι := Fin n) H γ f (W n) (fun k => X (k + 1))
          (fun k => W (n - (k + 1))) (fun k => c (k + 1)) (old n) :=
        { period := D.period
          odd := D.odd
          nonzero := D.nonzero
          equation := fun x y => by
            have h := D.equation n hn x y
            rw [sum_range_succ', D.leading, D.shift_zero] at h
            simp only [add_zero, Nat.sub_zero] at h
            rw [Fin.sum_univ_eq_sum_range (fun k =>
              X (k + 1) x * (W (n - (k + 1)) (y + x + c (k + 1)) - W (n - (k + 1)) y)
                + X (k + 1) y * (W (n - (k + 1)) (x + y + c (k + 1)) - W (n - (k + 1)) x))]
            linear_combination h
          partner := fun k w hw y =>
            (ih (n - (k + 1)) (by have := k.2; omega) (by omega)).1 w hw y
          strict := fun v w hvw x hx y => by
            have hv : (v : ℕ) < w := hvw
            have hw := w.2
            exact shifts (v + 1) (n - (w + 1)) (by omega) x hx y
          old_safe := D.old_safe n hn
          old_mean_period := D.old_mean_period n hn
          old_mean_step := D.old_mean_step n hn }
      have hper := step.periodic
      refine ⟨hper, fun x y => ?_⟩
      rw [sum_split (fun a b => X a x * (W b (y + (x + c a)) - W b y)), D.leading, D.shift_zero,
        add_zero]
      have h0 : f x * (W n (y + x) - W n y) = 0 := by
        by_cases hx : f x = 0
        · rw [hx, zero_mul]
        rw [hper x (AddSubgroup.subset_closure (Or.inr hx)), sub_self, mul_zero]
      have h1 := step.positive_sum_eq_zero x y
      simp only [add_assoc] at h1
      rw [h0, zero_add]
      exact h1
  refine ⟨fun n hn => (main n hn).1, ?_⟩
  exact products T fun m hm => (main m hm).2

/-- A nondegenerate instance: on `ZMod 4` the lists are not constant, the positive coefficients are
not zero, and `B` is the proper subgroup of even classes. -/
example [Fintype (periodGroup (⊥ : AddSubgroup (ZMod 4)) (![1, 0, -1, 0] : Fin 4 → ℚ))] (T : ℕ) :
    GriddedData (⊥ : AddSubgroup (ZMod 4)) (2 : ZMod 4) (![1, 0, -1, 0] : Fin 4 → ℚ)
      (fun _ => (![1, 0, -1, 0] : Fin 4 → ℚ)) (fun _ => (![0, 1, 0, 1] : Fin 4 → ℚ))
      (fun _ => 0) (fun _ _ _ => 0) T := by
  have key : ∀ x y : Fin 4, (![1, 0, -1, 0] : Fin 4 → ℚ) x
      * ((![0, 1, 0, 1] : Fin 4 → ℚ) (y + x) - (![0, 1, 0, 1] : Fin 4 → ℚ) y) = 0 := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp
  refine
    { period := fun h hh x => by rw [AddSubgroup.mem_bot.1 hh, add_zero]
      odd := ?_
      nonzero := ⟨(0 : ZMod 4), one_ne_zero⟩
      leading := rfl
      shift_zero := rfl
      equation := fun n _ x y => ?_
      old_safe := fun _ _ _ _ _ _ => rfl
      old_mean_period := fun _ _ _ _ _ => by simp
      old_mean_step := fun _ _ _ _ _ _ => by simp }
  · intro x
    change Fin 4 at x
    fin_cases x
    · change (-1 : ℚ) = -1
      rfl
    · change (0 : ℚ) = -0
      norm_num
    · change (1 : ℚ) = -(-1)
      norm_num
    · change (0 : ℚ) = -0
      norm_num
  · rw [add_zero]
    refine sum_eq_zero fun k _ => ?_
    simp only [add_zero]
    change Fin 4 at x y
    exact (congrArg₂ (· + ·) (key x y) (key y x)).trans (add_zero 0)

end SkewExistenceAyb
