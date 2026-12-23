-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/ObserverTail.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/ObserverTail.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/ObserverTail.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ReturnEquations
import SkewRibbonPeriod.Main.WholeObserverZeros

/-!
# The whole observer of the actual source in return-tail form

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:whole-observers`, `eq:source-truncations`, `eq:base-residuals`,
`eq:cap-duality`).

`obsRead λ R k = ∑_{e ≤ k} (k - λ - e) h_{k-e} R_e` is the clocked reading of a polynomial at the
observer slot `m = k`.  A return term `z^{d} ·` shifts the slot (`obsRead_cross`), so the cross
term of a return term `z^{a+j}` against `L⁰` is read at the relative slot `c - j`, with the
template's relative labels and `ν = h_0` on the diagonal.

`observer_tail_decomposition`: for the actual source, with `N - q = m`, `a ≤ m < 2a`, the reading of
`R_S L_S` at `m` is `obsRead(R⁰L⁰) - ∑_j ρ_j obsRead(L⁰)(m - C_j) - ∑_i ζ_i obsRead(R⁰)(m - N + I_i)`
with `ρ = srcU`, `ζ = srcV` the return corrections.  `clock_observer_eq_zero` states this for a
clocked zero of the source.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

/-- `obsRead λ R k = ∑_{e ≤ k} (k - λ - e) h_{k-e} R_e`. -/
noncomputable def obsRead (lam : ℚ) (R : Polynomial LamK) (k : ℤ) : LamK :=
  ∑ e ∈ range (k.toNat + 1), (((k : LamK) - (lam : LamK) - (e : LamK)) * iota (hh (k - e))) *
    R.coeff e

theorem obsRead_sub (lam : ℚ) (R S : Polynomial LamK) (k : ℤ) :
    obsRead lam (R - S) k = obsRead lam R k - obsRead lam S k := by
  unfold obsRead; simp [Polynomial.coeff_sub, mul_sub, Finset.sum_sub_distrib]

theorem obsRead_sum {ι : Type*} (lam : ℚ) (s : Finset ι) (f : ι → Polynomial LamK) (k : ℤ) :
    obsRead lam (∑ x ∈ s, f x) k = ∑ x ∈ s, obsRead lam (f x) k := by
  classical
  unfold obsRead
  simp only [Polynomial.finsetSum_coeff, Finset.mul_sum]
  exact Finset.sum_comm

/-- **The observer reading shifts slots.**  For `d ≤ k`,
`obsRead λ (b z^d R) k = b · obsRead λ R (k - d)`. -/
theorem obsRead_cross (lam : ℚ) (b : LamK) (d : ℕ) (R : Polynomial LamK) {k : ℤ}
    (hdk : (d : ℤ) ≤ k) :
    obsRead lam (Polynomial.C b * Polynomial.X ^ d * R) k = b * obsRead lam R (k - d) := by
  unfold obsRead
  have hco : ∀ e, (Polynomial.C b * Polynomial.X ^ d * R).coeff e =
      b * (Polynomial.X ^ d * R).coeff e := fun e => by
    rw [mul_assoc, Polynomial.coeff_C_mul]
  have hk : (k - d).toNat + d = k.toNat := by omega
  have e1 : range (k.toNat + 1) = range d ∪ Finset.Ico d (k.toNat + 1) := by
    ext x; simp; omega
  have e2 : Disjoint (range d) (Finset.Ico d (k.toNat + 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega
  rw [e1, Finset.sum_union e2]
  rw [Finset.sum_eq_zero (s := range d) (fun x hx => by
    rw [hco, Polynomial.coeff_X_pow_mul', if_neg (by simp at hx; omega)]; simp), zero_add]
  rw [show Finset.Ico d (k.toNat + 1) = (range ((k - d).toNat + 1)).map
      ⟨(· + d), add_left_injective d⟩ by
    ext x; simp; constructor
    · intro hx; exact ⟨x - d, by omega, by omega⟩
    · rintro ⟨y, hy, rfl⟩; omega]
  rw [Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [hco, Polynomial.coeff_X_pow_mul,
    show k - ((x + d : ℕ) : ℤ) = (k - d) - x by push_cast; ring]
  push_cast
  ring

/-- The reading at slot `m` equals the clocked sum over any longer range of coefficients. -/
theorem obsRead_eq_sum (lam : ℚ) (P : Polynomial LamK) {m : ℤ} (hm : 0 ≤ m) (K : ℕ)
    (hK : m < K) :
    obsRead lam P m = ∑ d ∈ range K, (((m : LamK) - (lam : LamK) - (d : LamK)) *
      iota (hh (m - d))) * P.coeff d := by
  unfold obsRead
  have : range K = range (m.toNat + 1) ∪ Finset.Ico (m.toNat + 1) K := by
    ext x; simp; omega
  rw [this, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; omega),
    Finset.sum_eq_zero (s := Finset.Ico (m.toNat + 1) K), add_zero]
  intro x hx
  simp at hx
  rw [hh_of_neg (by omega), map_zero]; simp

/-- `obsRead` only sees coefficients through degree `m`. -/
theorem obsRead_congr (lam : ℚ) {P Q : Polynomial LamK} {m : ℤ} (hm : 0 ≤ m)
    (h : ∀ k : ℕ, (k : ℤ) ≤ m → P.coeff k = Q.coeff k) : obsRead lam P m = obsRead lam Q m := by
  unfold obsRead
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h e (by simp at he; omega)]

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- **The whole observer of the actual source in return-tail form** (`eq:source-truncations` read
through `eq:whole-observers`). -/
theorem observer_tail_decomposition (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ha : 0 ≤ a) (hm0 : 0 ≤ m) (ham : a ≤ m + 1) (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (lam : ℚ) :
    obsRead lam (srcR I C * srcL I C N) m =
      obsRead lam (rightBase I C a * leftBase I C N a) m
        - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
            srcU I C j * obsRead lam (leftBase I C N a) (m - C j)
        - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
            srcV I C N i * obsRead lam (rightBase I C a) (m - (N - I i)) := by
  set Rt : Polynomial LamK := ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
    Polynomial.C (srcU I C j) * Polynomial.X ^ (C j).toNat with hRt
  set Lt : Polynomial LamK := ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
    Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat with hLt
  have htr : ∀ k : ℕ, (k : ℤ) ≤ m → (srcR I C * srcL I C N).coeff k =
      (rightBase I C a * leftBase I C N a - Rt * leftBase I C N a
        - rightBase I C a * Lt).coeff k := by
    intro k hk
    exact srcRL_coeff_truncation I C N hκ hI a m ha ham hm2 (hkerR_of_card I C hκ m hcardR)
      (srcU I C) (srcU I C) (fun i hi => srcU_base I C hκ a i hi)
      (fun i h1 h2 => srcU_return I C hκ a m i h1 h2) (hkerL_of_card I C N hκ m hcardL)
      (srcV I C N) (srcV I C N) (fun j hj => srcV_base I C N hκ a j hj)
      (fun j h1 h2 => srcV_return I C N hκ a m j h1 h2) k hk
  rw [obsRead_congr lam hm0 htr, obsRead_sub, obsRead_sub]
  congr 2
  · rw [hRt, Finset.sum_mul, obsRead_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := (Finset.mem_filter.mp hj).2.1
    have hd : (((C j).toNat : ℕ) : ℤ) ≤ m := by rw [Int.toNat_of_nonneg (hC j)]; exact this
    rw [obsRead_cross lam _ _ _ hd, Int.toNat_of_nonneg (hC j)]
  · rw [hLt, Finset.mul_sum, obsRead_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2.1
    have hd : (((N - I i).toNat : ℕ) : ℤ) ≤ m := by
      rw [Int.toNat_of_nonneg (by linarith [hI i])]; omega
    rw [show rightBase I C a * (Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat) =
      Polynomial.C (srcV I C N i) * Polynomial.X ^ (N - I i).toNat * rightBase I C a by ring,
      obsRead_cross lam _ _ _ hd, Int.toNat_of_nonneg (by linarith [hI i])]

/-- **`O_λ = 0` as a vanishing slot reading.**  A clocked zero of the source `S` with beta lists
`ξ`, `ζ` gives `obsRead λ (R_S L_S) (ξ_0 - q) = 0`. -/
theorem obsRead_clock_zero {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0) (hne : ∀ i, ζ i < ξ i) {q : ℕ} (hq : 0 < q)
    (lam : ℚ) (hN0 : 0 < ξ 0) (hm : 0 ≤ ξ 0 - q)
    (hW : clockDer q lam (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    obsRead lam (srcR (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) *
      srcL (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) (ξ 0 - q) = 0 := by
  rw [obsRead_eq_sum lam _ hm ((ξ 0 - q).toNat + 1) (by omega)]
  exact clock_read_eq_zero ξ ζ hξ hζ hz hne hq lam hN0 hW hκ _ (by omega)

end SkewRibbonPeriod.Response
