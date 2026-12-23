-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnEquations.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnEquations.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ReturnEquations.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.SourceSolutions
import SkewRibbonPeriod.Main.SourceTruncation

/-!
# The return systems of the actual source as coefficient readings

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:base-residuals`: `P_i = [z^{a+i}] 𝓗 R⁰`, `Q_j = [z^{m-j}] 𝓗 L⁰`).

`readH R k = [z^k] 𝓗 R` is the coefficient reading of a polynomial against `𝓗 = ∑ h_k z^k`.  For
the first-window coframes `R⁰ = 1 - ∑_{C j < a} u_j z^{C j}` (`rightBase`) and
`L⁰ = 1 - ∑_{N - a < I i} v_i z^{N - I i}` (`leftBase`) of the source:

* `readH_rightBase`, `readH_leftBase`: the readings are `h_k - ∑ h_{k - C j} u_j` and
  `h_{k} - ∑ h_{I i - ...} v_i`, the base residuals;
* `return_right_system`: for a row `I i ∈ [a, m]`, `∑_{C j ∈ [a, m]} h_{I i - C j} ρ_j =
  [z^{I i}] 𝓗 R⁰` (the right return system `B_R ρ = P`);
* `return_left_system`: for a column `C j ∈ [N - m, N - a]`, `∑_{I i ∈ [N-m, N-a]} h_{I i - C j}
  ζ_i = [z^{N - C j}] 𝓗 L⁰` (the left return system `B_L^t ζ = Q`).

The labels are those of the actual source: the cross entries between the two ends are constants
`h_{q+x-j}` and the high variables enter only through the readings.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

/-- `[z^k] 𝓗 R = ∑_{e ≤ k} h_{k-e} R_e`. -/
noncomputable def readH (R : Polynomial LamK) (k : ℤ) : LamK :=
  ∑ e ∈ range (k.toNat + 1), iota (hh (k - e)) * R.coeff e

theorem readH_add (R S : Polynomial LamK) (k : ℤ) : readH (R + S) k = readH R k + readH S k := by
  unfold readH; simp [Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]

theorem readH_sub (R S : Polynomial LamK) (k : ℤ) : readH (R - S) k = readH R k - readH S k := by
  unfold readH; simp [Polynomial.coeff_sub, mul_sub, Finset.sum_sub_distrib]

theorem readH_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial LamK) (k : ℤ) :
    readH (∑ x ∈ s, f x) k = ∑ x ∈ s, readH (f x) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [readH]
  | insert a s ha ih => rw [Finset.sum_insert ha, readH_add, ih, Finset.sum_insert ha]

theorem readH_monomial (b : LamK) (d : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    readH (Polynomial.C b * Polynomial.X ^ d) k = iota (hh (k - d)) * b := by
  unfold readH
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : (d : ℤ) ≤ k
  · rw [Finset.sum_eq_single d]
    · simp [mul_comm]
    · intro e _ hed; simp [hed]
    · intro hd; exfalso; apply hd; simp; omega
  · rw [Finset.sum_eq_zero]
    · rw [hh_of_neg (by omega)]; simp
    · intro e he
      have : e ≠ d := by
        rintro rfl; simp at he; omega
      simp [this]

theorem readH_one {k : ℤ} (hk : 0 ≤ k) : readH 1 k = iota (hh k) := by
  have := readH_monomial (1 : LamK) 0 hk
  simpa using this

/-- **The observer reading shifts labels.**  `[z^k] 𝓗 (z^d R) = [z^{k-d}] 𝓗 R` for `d ≤ k`: the
cross term of a return term `z^{a+j}` against `L⁰` in the reading at `m = a + c` has the relative
label `c - j - e`, independent of `a` and `q`. -/
theorem readH_X_pow_mul (R : Polynomial LamK) (d : ℕ) {k : ℤ} (hdk : (d : ℤ) ≤ k) :
    readH (Polynomial.X ^ d * R) k = readH R (k - d) := by
  unfold readH
  have hk : (k - d).toNat + d = k.toNat := by omega
  have e1 : range (k.toNat + 1) = range d ∪ Finset.Ico d (k.toNat + 1) := by
    ext x; simp; omega
  have e2 : Disjoint (range d) (Finset.Ico d (k.toNat + 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  rw [e1, Finset.sum_union e2]
  rw [Finset.sum_eq_zero (s := range d) (fun x hx => by
    rw [Polynomial.coeff_X_pow_mul', if_neg (by simp at hx; omega)]; simp), zero_add]
  rw [show Finset.Ico d (k.toNat + 1) = (range ((k - d).toNat + 1)).map
      ⟨(· + d), add_left_injective d⟩ by
    ext x; simp; constructor
    · intro hx; exact ⟨x - d, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Polynomial.coeff_X_pow_mul, show k - ((x + d : ℕ) : ℤ) = (k - d) - x by push_cast; ring]

theorem readH_cross (b : LamK) (d : ℕ) (R : Polynomial LamK) {k : ℤ} (hdk : (d : ℤ) ≤ k) :
    readH (Polynomial.C b * Polynomial.X ^ d * R) k = b * readH R (k - d) := by
  unfold readH
  have : ∀ e, (Polynomial.C b * Polynomial.X ^ d * R).coeff e = b * (Polynomial.X ^ d * R).coeff e := by
    intro e; rw [mul_assoc, Polynomial.coeff_C_mul]
  simp only [this]
  have h := readH_X_pow_mul R d hdk
  unfold readH at h
  simp only [Finset.mul_sum] at *
  calc _ = ∑ x ∈ range (k.toNat + 1), b * (iota (hh (k - x)) * (Polynomial.X ^ d * R).coeff x) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [← Finset.mul_sum, h, Finset.mul_sum]

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The first-window right coframe `R⁰ = 1 - ∑_{C j < a} u_j z^{C j}`. -/
noncomputable def rightBase (a : ℤ) : Polynomial LamK :=
  1 - ∑ j ∈ univ.filter (fun j => C j < a),
    Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat

/-- The first-window left coframe `L⁰ = 1 - ∑_{N - a < I i} v_i z^{N - I i}`. -/
noncomputable def leftBase (a : ℤ) : Polynomial LamK :=
  1 - ∑ i ∈ univ.filter (fun i => N - a < I i),
    Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat

theorem readH_rightBase (hC : ∀ j, 0 ≤ C j) (a : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    readH (rightBase I C a) k = iota (hh k) -
      ∑ j ∈ univ.filter (fun j => C j < a), iota (hh (k - C j)) * srcU I C j := by
  unfold rightBase
  rw [readH_sub, readH_one hk, readH_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [readH_monomial _ _ hk, Int.toNat_of_nonneg (hC j)]

theorem readH_leftBase (hI : ∀ i, I i ≤ N) (a : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    readH (leftBase I C N a) k = iota (hh k) -
      ∑ i ∈ univ.filter (fun i => N - a < I i), iota (hh (k - (N - I i))) * srcV I C N i := by
  unfold leftBase
  rw [readH_sub, readH_one hk, readH_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readH_monomial _ _ hk, Int.toNat_of_nonneg (by linarith [hI i])]

/-- **The right return system** `B_R ρ = P`, `P_i = [z^{a+i}] 𝓗 R⁰`. -/
theorem return_right_system (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (a m : ℤ)
    (ha : 0 ≤ a) (i : Fin n) (h1 : a ≤ I i) (h2 : I i ≤ m) :
    ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a), iota (hh (I i - C j)) * srcU I C j =
      readH (rightBase I C a) (I i) := by
  rw [readH_rightBase I C hC a (by omega)]
  have := srcU_return I C hκ a m i h1 h2
  simp only [srcMat_apply, srcB] at this
  exact this

/-- **The left return system** `B_L^t ζ = Q`, `Q_j = [z^{N - C j}] 𝓗 L⁰`. -/
theorem return_left_system (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) (a m : ℤ)
    (ha : 0 ≤ a) (j : Fin n) (h1 : N - m ≤ C j) (h2 : C j ≤ N - a) :
    ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
        iota (hh (I i - C j)) * srcV I C N i = readH (leftBase I C N a) (N - C j) := by
  rw [readH_leftBase I C N hI a (by omega)]
  have := srcV_return I C N hκ a m j h1 h2
  simp only [srcMat_apply, srcW] at this
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show N - C j - (N - I i) = I i - C j by ring]

end SkewRibbonPeriod.Response
