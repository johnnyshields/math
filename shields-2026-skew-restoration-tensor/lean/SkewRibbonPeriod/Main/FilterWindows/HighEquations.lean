-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/HighEquations.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/HighEquations.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/HighEquations.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.ObserverTail
import SkewRibbonPeriod.Main.FilterWindows.CapTruncation

/-!
# The shared-high coefficient equations of a clocked zero

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:cap-high`: "each whole observer is equivalent to these `c + 1`
coefficient equations").

A clocked zero of the source is a vanishing `obsRead` (`obsRead_clock_zero`).  The coframes `R⁰`,
`L⁰` and the return matrices involve only labels below `a`, so the derivation `∂_{h_t}`,
`t ≥ a`, kills their coefficients and acts on a slot reading as `∂_t obsRead λ P m =
(t - λ) P_{m-t}` (`pderiv_obsRead`).  Differentiating the return-tail form of the observer
(`observer_tail_decomposition`) gives, for every high variable `h_t`:

`(t - λ)[z^{m-t}](R⁰L⁰) = ∑_j ∂ρ_j · obsRead λ L⁰ (m - C_j) + ∑_i ∂ζ_i · obsRead λ R⁰ (m - N + I_i)`
(`high_equation_of_zero`), where `B_R ∂ρ = ∂P` and `B_L^t ∂ζ = ∂Q` carry the coefficients
`r_{I_i - t}`, `l_{N - C_j - t}` of the base residuals (`pderiv_return_right`,
`pderiv_return_left`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Finset

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- Every coefficient of `P` is killed by `D`. -/
def DFree (t : ℕ+) (P : Polynomial LamK) : Prop :=
  ∀ e : ℕ, fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (P.coeff e) = 0

theorem DFree.mul {t : ℕ+} {P Q : Polynomial LamK} (hP : DFree t P)
    (hQ : DFree t Q) : DFree t (P * Q) := by
  intro e
  rw [Polynomial.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [Derivation.leibniz, smul_eq_mul, hP x.1, hQ x.2, mul_zero, add_zero]

theorem DFree.one {t : ℕ+} : DFree t 1 := by
  intro e
  rw [Polynomial.coeff_one]
  split_ifs
  · have h1 : (1 : LamK) = iota 1 := (map_one iota).symm
    rw [h1, fracDer_algebraMap, Derivation.map_one_eq_zero, map_zero]
  · exact map_zero _

theorem DFree.sub {t : ℕ+} {P Q : Polynomial LamK} (hP : DFree t P)
    (hQ : DFree t Q) : DFree t (P - Q) := by
  intro e; rw [Polynomial.coeff_sub, map_sub, hP, hQ]; simp

theorem DFree.sum {t : ℕ+} {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial LamK) (h : ∀ x ∈ s, DFree t (f x)) : DFree t (∑ x ∈ s, f x) := by
  intro e
  rw [Polynomial.finsetSum_coeff, map_sum]
  exact Finset.sum_eq_zero fun x hx => h x hx e

theorem DFree.monomial {t : ℕ+} (b : LamK) (hb : fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) b = 0) (d : ℕ) :
    DFree t (Polynomial.C b * Polynomial.X ^ d) := by
  intro e
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hb
  · exact map_zero _

theorem rightBase_dfree (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j) (a : ℤ)
    (hcard : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) :
    DFree t (rightBase I C a) :=
  DFree.sub DFree.one (DFree.sum _ _ fun j hj =>
    DFree.monomial _ (srcU_base_pderiv I C hκ hC a hcard t ht j (Finset.mem_filter.mp hj).2) _)

theorem leftBase_dfree (hκ : (jtMatrix I C).det ≠ 0) (hI : ∀ i, I i ≤ N) (a : ℤ)
    (hcard : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (t : ℕ+) (ht : a ≤ ((t : ℕ) : ℤ)) :
    DFree t (leftBase I C N a) :=
  DFree.sub DFree.one (DFree.sum _ _ fun i hi =>
    DFree.monomial _ (srcV_base_pderiv I C N hκ hI a hcard t ht i (Finset.mem_filter.mp hi).2) _)

/-- **`∂_{h_t}` of a slot reading**: for a polynomial with `D`-free coefficients,
`∂_t obsRead λ P k = (t - λ) P_{k-t}`. -/
theorem pderiv_obsRead (t : ℕ+) (lam : ℚ) {P : Polynomial LamK}
    (hP : DFree t P) {k : ℤ}
    (hk : 0 ≤ k) :
    fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (obsRead lam P k) =
      if ((t : ℕ) : ℤ) ≤ k then (((t : ℕ) : LamK) - (lam : LamK)) * P.coeff (k - (t : ℕ)).toNat
      else 0 := by
  set D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) with hD
  have hq : ∀ q : ℚ, D (q : LamK) = 0 := fun q => by
    have h0 : (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda) (algebraMap ℚ Lambda q) = 0 :=
      Derivation.map_algebraMap _ q
    have e : algebraMap Lambda LamK (algebraMap ℚ Lambda q) = (q : LamK) :=
      (IsScalarTower.algebraMap_apply ℚ Lambda LamK q).symm.trans (eq_ratCast _ q)
    rw [← e, hD, fracDer_algebraMap, h0, map_zero]
  have hnat : ∀ q : ℤ, D (q : LamK) = 0 := fun q => by simpa using hq (q : ℚ)
  have hh' : ∀ x : ℤ, D (iota (hh x)) = if x = ((t : ℕ) : ℤ) then 1 else 0 := fun x => by
    rw [hD, fracDer_algebraMap, pderiv_hh]; simp
  unfold obsRead
  rw [map_sum]
  have hterm : ∀ e ∈ range (k.toNat + 1),
      D ((((k : LamK) - (lam : LamK) - (e : LamK)) * iota (hh (k - e))) * P.coeff e) =
        if k - e = ((t : ℕ) : ℤ) then ((k : LamK) - (lam : LamK) - (e : LamK)) * P.coeff e
        else 0 := by
    intro e _
    have hPe : D (P.coeff e) = 0 := hP e
    simp only [Derivation.leibniz, smul_eq_mul, hPe]
    have h1 : D ((k : LamK) - (lam : LamK) - (e : LamK)) = 0 := by
      have a1 := hnat k
      have a2 := hq lam
      have a3 := hnat (e : ℤ)
      simp only [Int.cast_natCast] at a3
      rw [map_sub, map_sub, a2, a3]
      simpa using a1
    rw [h1, hh']
    split_ifs <;> simp [mul_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases htk : ((t : ℕ) : ℤ) ≤ k
  · rw [if_pos htk, Finset.sum_eq_single (k - (t : ℕ)).toNat]
    · have : k - (((k - (t : ℕ)).toNat : ℕ) : ℤ) = ((t : ℕ) : ℤ) := by omega
      rw [if_pos this]
      have : (((k - (t : ℕ)).toNat : ℕ) : LamK) = (k : LamK) - ((t : ℕ) : LamK) := by
        have : (((k - (t : ℕ)).toNat : ℕ) : ℤ) = k - (t : ℕ) := by omega
        have := congrArg (fun z : ℤ => (z : LamK)) this
        simpa using this
      rw [this]; ring
    · intro e _ he
      rw [if_neg]
      intro h; apply he; omega
    · intro h; exfalso; apply h; simp
  · rw [if_neg htk]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [if_neg]
    simp at he
    omega

/-- **The shared-high equation of a clocked zero** (`eq:cap-high`): differentiating the vanishing
return-tail form of the observer by `∂_{h_t}`, `t ≥ a`. -/
theorem high_equation_of_zero (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ha : 0 ≤ a) (hm0 : 0 ≤ m) (ham : a ≤ m + 1)
    (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsRead lam (srcR I C * srcL I C N) m = 0) (t : ℕ+)
    (ht : a ≤ ((t : ℕ) : ℤ)) :
    let D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
    0 = D (obsRead lam (rightBase I C a * leftBase I C N a) m)
        - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
            (srcU I C j * D (obsRead lam (leftBase I C N a) (m - C j))
              + obsRead lam (leftBase I C N a) (m - C j) * D (srcU I C j))
        - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
            (srcV I C N i * D (obsRead lam (rightBase I C a) (m - (N - I i)))
              + obsRead lam (rightBase I C a) (m - (N - I i)) * D (srcV I C N i)) := by
  dsimp only
  have h := observer_tail_decomposition I C N hκ hC hI a m ha hm0 ham hm2 hcardR hcardL lam
  rw [h0] at h
  have h2 := congrArg (fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)) h
  rw [map_zero, map_sub, map_sub, map_sum, map_sum] at h2
  simp only [Derivation.leibniz, smul_eq_mul] at h2
  exact h2

/-- The explicit form: with `∂ρ`, `∂ζ` the derivatives of the return corrections and the readings
of the `D`-free coframes by `pderiv_obsRead`. -/
theorem high_equation_explicit (hκ : (jtMatrix I C).det ≠ 0) (hC : ∀ j, 0 ≤ C j)
    (hI : ∀ i, I i ≤ N) (a m : ℤ) (ha : 0 ≤ a) (hm0 : 0 ≤ m) (ham : a ≤ m + 1)
    (hm2 : m < 2 * a)
    (hcardR : Fintype.card {i // I i ≤ m} = Fintype.card {j // C j ≤ m})
    (hcardL : Fintype.card {i // N - m ≤ I i} = Fintype.card {j // N - m ≤ C j})
    (hcardR' : Fintype.card {i // I i ≤ a - 1} = Fintype.card {j // C j ≤ a - 1})
    (hcardL' : Fintype.card {i // N - (a - 1) ≤ I i} = Fintype.card {j // N - (a - 1) ≤ C j})
    (lam : ℚ) (h0 : obsRead lam (srcR I C * srcL I C N) m = 0) (t : ℕ+)
    (ht : a ≤ ((t : ℕ) : ℤ)) (hCm : ∀ j, C j ≤ m → 0 ≤ m - C j)
    (hIm : ∀ i, N - m ≤ I i → 0 ≤ m - (N - I i)) :
    let D := fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
    0 = (if ((t : ℕ) : ℤ) ≤ m then (((t : ℕ) : LamK) - (lam : LamK)) *
          (rightBase I C a * leftBase I C N a).coeff (m - (t : ℕ)).toNat else 0)
        - ∑ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
            (srcU I C j * (if ((t : ℕ) : ℤ) ≤ m - C j then
                (((t : ℕ) : LamK) - (lam : LamK)) *
                  (leftBase I C N a).coeff (m - C j - (t : ℕ)).toNat else 0)
              + obsRead lam (leftBase I C N a) (m - C j) * D (srcU I C j))
        - ∑ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
            (srcV I C N i * (if ((t : ℕ) : ℤ) ≤ m - (N - I i) then
                (((t : ℕ) : LamK) - (lam : LamK)) *
                  (rightBase I C a).coeff (m - (N - I i) - (t : ℕ)).toNat else 0)
              + obsRead lam (rightBase I C a) (m - (N - I i)) * D (srcV I C N i)) := by
  dsimp only
  have h := high_equation_of_zero I C N hκ hC hI a m ha hm0 ham hm2 hcardR hcardL hcardR' hcardL'
    lam h0 t ht
  dsimp only at h
  have hR := rightBase_dfree I C hκ hC a hcardR' t ht
  have hL := leftBase_dfree I C N hκ hI a hcardL' t ht
  have hRL := DFree.mul hR hL
  rw [pderiv_obsRead t lam hRL hm0] at h
  have e1 : ∀ j ∈ univ.filter (fun j => C j ≤ m ∧ ¬ C j < a),
      fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
        (obsRead lam (leftBase I C N a) (m - C j)) =
      if ((t : ℕ) : ℤ) ≤ m - C j then (((t : ℕ) : LamK) - (lam : LamK)) *
        (leftBase I C N a).coeff (m - C j - (t : ℕ)).toNat else 0 := fun j hj =>
    pderiv_obsRead t lam hL (hCm j (Finset.mem_filter.mp hj).2.1)
  have e2 : ∀ i ∈ univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i),
      fracDer (MvPolynomial.pderiv t : Derivation ℚ Lambda Lambda)
        (obsRead lam (rightBase I C a) (m - (N - I i))) =
      if ((t : ℕ) : ℤ) ≤ m - (N - I i) then (((t : ℕ) : LamK) - (lam : LamK)) *
        (rightBase I C a).coeff (m - (N - I i) - (t : ℕ)).toNat else 0 := fun i hi =>
    pderiv_obsRead t lam hR (hIm i (Finset.mem_filter.mp hi).2.1)
  rw [Finset.sum_congr (s₁ := univ.filter (fun j => C j ≤ m ∧ ¬ C j < a)) rfl (fun j hj => by rw [e1 j hj]),
    Finset.sum_congr (s₁ := univ.filter (fun i => N - m ≤ I i ∧ ¬ N - a < I i)) rfl (fun i hi => by rw [e2 i hi])] at h
  exact h

end SkewRibbonPeriod.Response
