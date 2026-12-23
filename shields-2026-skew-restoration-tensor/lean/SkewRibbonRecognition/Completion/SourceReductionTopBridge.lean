-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTopBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTopBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTopBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTopGood
import SkewRibbonRecognition.Completion.SourceReductionTopStruct
import SkewRibbonRecognition.Completion.SourceReductionWeightCoord

/-!
# The earlier pivots enter `Ψ_k^<` within their budgets

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`): "for a weight-`k` monomial `f^ν`, each product of earlier `Z_j`'s has
total `C`-denominator exponent `k`, while its `A`-exponents add to `|ν|`".  `good_psi` is that
sentence for the polynomial `Ψ_k^<` of `top_insG`: evaluating a homogeneous polynomial of pivot
weight `2 k` that is annihilated by `∂_{z_j}`, `j ≥ k`, at coordinates `Z_j` of budget `j` for the
pivots `z_j = h_{r j + v}` and at constants of `O` for the other letters yields budget `k`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

/-- **The budget of `Ψ_k^<`.** -/
theorem good_psi {r v : ℤ} (hr : 0 < r) {F : Type*} [Field F] [CharZero F] {O : Subring F}
    (hQ : ∀ q : ℚ, (q : F) ∈ O) {A C : F} (k : ℕ) (Ψl : Lambda)
    (hhom : ztop (pivW r v) (2 * k) Ψl = Ψl)
    (hder : ∀ j : ℕ, k ≤ j → ∀ m : ℕ+, (m : ℤ) = r * j + v → dh m Ψl = 0)
    (sp : ℕ+ → F) (hsp : ∀ n, pivW r v n = 0 → sp n ∈ O)
    (Z : ℕ → MvPolynomial ℕ F) (hZ : ∀ j, 1 ≤ j → j < k → GoodAt O A C j (Z j)) :
    GoodAt O A C k (MvPolynomial.aeval
      (fun n : ℕ+ => if pivW r v n = 0 then MvPolynomial.C (sp n) else Z (((n : ℤ) / r).toNat))
      Ψl) := by
  classical
  refine GoodAt.subst hQ Ψl _ (fun n => pivW r v n / 2) k ?_ ?_
  · intro d hd
    have hc := hd
    rw [MvPolynomial.mem_support_iff] at hc
    have h1 : (ztop (pivW r v) (2 * k) Ψl).coeff d ≠ 0 := by rw [hhom]; exact hc
    rw [coeff_ztop] at h1
    have hw : (Finsupp.weight (pivW r v) d : ℤ) = 2 * k := by
      by_contra hne; rw [if_neg hne] at h1; exact h1 rfl
    have h2 : (d.sum fun n e => e * pivW r v n) = 2 * k := by
      have : Finsupp.weight (pivW r v) d = 2 * k := by exact_mod_cast hw
      rw [← this, Finsupp.weight_apply]
      exact Finsupp.sum_congr fun n _ => by simp
    have h3 : (d.sum fun n e => e * pivW r v n) = 2 * d.sum fun n e => e * (pivW r v n / 2) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun n _ => ?_
      obtain ⟨j, hj⟩ := pivW_even r v n
      rw [hj, show j + j = 2 * j by ring, Nat.mul_div_cancel_left _ (by norm_num)]; ring
    omega
  · intro d hd n hn
    by_cases h0 : pivW r v n = 0
    · rw [if_pos h0]
      simp only [h0, Nat.zero_div]
      exact GoodAt.const (hsp n h0)
    · rw [if_neg h0]
      have hp : (n : ℤ) % r = v ∧ v < (n : ℤ) := by
        by_contra hh; apply h0; unfold pivW; rw [if_neg hh]
      have hdiv : pivW r v n = 2 * ((n : ℤ) / r).toNat := by unfold pivW; rw [if_pos hp]
      have hq := Int.emod_add_mul_ediv (n : ℤ) r
      have hq0 : 0 ≤ (n : ℤ) / r := Int.ediv_nonneg (by omega) hr.le
      have hj1 : 1 ≤ ((n : ℤ) / r).toNat := by
        by_contra hlt
        have : (n : ℤ) / r = 0 := by omega
        rw [this] at hq; omega
      have hjk : ((n : ℤ) / r).toNat < k := by
        by_contra hge
        push Not at hge
        have hder' := hder ((n : ℤ) / r).toNat hge n (by
          have : (((n : ℤ) / r).toNat : ℤ) = (n : ℤ) / r := Int.toNat_of_nonneg hq0
          rw [this]; omega)
        have := vars_of_dh_zero n hder' d hd
        exact (Finsupp.mem_support_iff.1 hn) this
      have : pivW r v n / 2 = ((n : ℤ) / r).toNat := by omega
      rw [this]
      exact hZ _ hj1 hjk

end SkewRibbonRecognition
