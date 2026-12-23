-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagChain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagDual

/-!
# The compensated chain rule

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): with a dot the derivative along a spectator with all `f_k` fixed, the compensated
chain rule reads `Ḟ = ∂_t F |_{z} + ∑_j (∂_{z_j} F) ż_j`.  Here `dD n` differentiates the
coefficients (in the fraction field of `Λ`) of a polynomial and fixes every variable; it is a
derivation of the polynomial ring (`dD_mul`), and `dD_aeval` is the chain rule for a substitution
`q`: `dD (P (q)) = (dD P)(q) + ∑_j (∂_j P)(q) · dD (q_j)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing SkewRibbonRecognition.Comparison

section chain

variable {σ τ : Type*}

/-- Differentiate the coefficients. -/
noncomputable def dD (n : ℕ+) (p : MvPolynomial σ (FractionRing Lambda)) :
    MvPolynomial σ (FractionRing Lambda) :=
  ∑ m ∈ p.support, MvPolynomial.monomial m (dK n (p.coeff m))

theorem coeff_dD (n : ℕ+) (p : MvPolynomial σ (FractionRing Lambda)) (m : σ →₀ ℕ) :
    (dD n p).coeff m = dK n (p.coeff m) := by
  classical
  unfold dD
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp only [if_true]
  · intro b _ hb; simp [hb]
  · intro hm; simp [MvPolynomial.notMem_support_iff.1 hm, dK_zero]

theorem dD_add (n : ℕ+) (p q : MvPolynomial σ (FractionRing Lambda)) :
    dD n (p + q) = dD n p + dD n q := by
  ext m; simp [coeff_dD, dK_add]

theorem dD_C (n : ℕ+) (c : FractionRing Lambda) :
    dD n (MvPolynomial.C c : MvPolynomial σ (FractionRing Lambda)) = MvPolynomial.C (dK n c) := by
  classical
  ext m
  rw [coeff_dD, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · exact dK_zero n

theorem dD_X (n : ℕ+) (i : σ) :
    dD n (MvPolynomial.X i : MvPolynomial σ (FractionRing Lambda)) = 0 := by
  classical
  ext m
  rw [coeff_dD, MvPolynomial.coeff_X']
  split_ifs
  · simp [dK, fst_dualHom]
  · simp [dK_zero]

theorem dD_sum {ι : Type*} (n : ℕ+) (s : Finset ι) (p : ι → MvPolynomial σ (FractionRing Lambda)) :
    dD n (∑ i ∈ s, p i) = ∑ i ∈ s, dD n (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext m; simp [coeff_dD, dK_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dD_add, ih]

theorem dD_mul (n : ℕ+) (p q : MvPolynomial σ (FractionRing Lambda)) :
    dD n (p * q) = p * dD n q + q * dD n p := by
  classical
  rw [mul_comm q (dD n p)]
  ext m
  rw [coeff_dD, MvPolynomial.coeff_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_mul,
    MvPolynomial.coeff_mul]
  have hs : ∀ (s : Finset ((σ →₀ ℕ) × (σ →₀ ℕ))) (f : (σ →₀ ℕ) × (σ →₀ ℕ) → FractionRing Lambda),
      dK n (∑ x ∈ s, f x) = ∑ x ∈ s, dK n (f x) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [dK_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dK_add, ih]
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dK_mul, coeff_dD, coeff_dD]
  ring

theorem dD_pow_aux : True := trivial

variable [Fintype σ] [DecidableEq σ]

/-- **The compensated chain rule.** -/
theorem dD_aeval (n : ℕ+) (P : MvPolynomial σ (FractionRing Lambda))
    (q : σ → MvPolynomial τ (FractionRing Lambda)) :
    dD n (MvPolynomial.aeval q P) =
      MvPolynomial.aeval q (dD n P) +
        ∑ j, MvPolynomial.aeval q (MvPolynomial.pderiv j P) * dD n (q j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.algebraMap_eq, dD_C]
  | add p r ihp ihr =>
    rw [map_add, dD_add, ihp, ihr, dD_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    abel
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.aeval_X, dD_mul, ih, dD_mul, dD_X]
    simp only [mul_zero, zero_add, map_mul, MvPolynomial.aeval_X]
    have hsum : ∑ j, MvPolynomial.aeval q (MvPolynomial.pderiv j (p * MvPolynomial.X i)) *
        dD n (q j) = q i * ∑ j, MvPolynomial.aeval q (MvPolynomial.pderiv j p) * dD n (q j) +
          MvPolynomial.aeval q p * dD n (q i) := by
      have hj : ∀ j, MvPolynomial.aeval q (MvPolynomial.pderiv j (p * MvPolynomial.X i)) *
          dD n (q j) = q i * (MvPolynomial.aeval q (MvPolynomial.pderiv j p) * dD n (q j)) +
            MvPolynomial.aeval q p * ((if j = i then 1 else 0) * dD n (q j)) := by
        intro j
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X, Pi.single_apply]
        by_cases hji : j = i
        · simp [hji]; ring
        · have : ¬ i = j := fun h => hji h.symm
          simp [hji, this]; ring
      rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp
    rw [hsum]
    ring

end chain

end SkewRibbonRecognition
