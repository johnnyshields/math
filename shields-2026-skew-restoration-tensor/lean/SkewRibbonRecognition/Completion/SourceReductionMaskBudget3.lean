-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget3.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget3.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget3.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget2

/-!
# The mask budget for a masked raised matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "The mask retains all strictly negative physical positions, including native/port and
native/native positions."  The mask is the raised matrix with some entries replaced by zero, and
the budget of `rt:principal-mask-budget` is a statement about entries that are zero or raised
entries, so it holds for the mask.  `GradedKernel.mask` shows that masking a raised matrix keeps
the hypotheses of `GradedKernel`; `mask_budget_generic` is the budget of the cleared kernel of any
`GradedKernel`, with the divisibility of the leading forms of the native adjugate entries by
`C^e` as hypotheses.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section maskgraded

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {r v : ℤ} {k : ℕ+} {lam c0 : ℤ} {N : Matrix n n Lambda} {P : Matrix m n Lambda}
  {Q0 : Matrix n m Lambda} {Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda} {ρ : n → ℤ} {πr πc : m → ℤ}

/-- **Masking the raised matrix keeps the graded hypotheses.** -/
theorem GradedKernel.mask (G : GradedKernel r v k lam c0 N P Q0 Kr ρ πr πc)
    (φ : n ⊕ m → n ⊕ m → Prop) [∀ a b, Decidable (φ a b)] :
    GradedKernel r v k lam c0 N P Q0 (Matrix.of fun a b => if φ a b then Kr a b else 0)
      ρ πr πc :=
  { G with
    hK := fun a b => by
      simp only [Matrix.of_apply]
      split_ifs
      · exact G.hK a b
      · exact ZDeg.zero _
    eK := fun a b => by
      simp only [Matrix.of_apply]
      split_ifs
      · exact G.eK a b
      · exact EvenW.zero
    dK := fun a b => by
      simp only [Matrix.of_apply]
      split_ifs
      · exact G.dK a b
      · rw [map_zero]; exact ZDeg.zero _ }

end maskgraded

section maskbudgetgeneric

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {M : ℕ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **The mask budget, cleared of denominators, for any graded kernel.** -/
theorem mask_budget_generic [CharZero (FractionRing Lambda)]
    (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc) (L0 : ℤ) (hlam : lam = 2 * L0)
    (Cd : Lambda) (e : ℕ)
    (hadj : ∀ c i : ι, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
      ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
    (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)
    (hCd : ZDeg (pivW r v) 0 Cd)
    {O : Subring (FractionRing Lambda)} {A : FractionRing Lambda}
    (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW r v n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ j : Fin M, WDeg (wPiv (M := M)) (wPiv j) (q j))
    (hqt : ∀ j : Fin M, ZDeg (wPiv (M := M)) ((wPiv j : ℤ) - 2 * L0 - 2) (dD tg (q j)))
    (hnpiv : ∀ j : Fin M, pivIdx r v j ≠ tg)
    (hZ : ∀ j : Fin M, GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd)
      ((j : ℕ) + 1) (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv j) (q j))))
    (x y : κ) (Kq : ℕ) (hKq : ((2 * Kq : ℕ) : ℤ) = c0 + πr x - πc y - lam) :
    ∃ W : MvPolynomial (Fin M) (FractionRing Lambda),
      ztop (wPiv (M := M)) ((2 * Kq : ℕ) : ℤ)
          (dD tg (substΨ (fun j : Fin M => pivIdx r v j) q
            (kernelNum N Q0 P N.det Kr x y))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda) (Cd ^ (2 * e))) * W ∧
      GoodAt O A (algebraMap Lambda (FractionRing Lambda) Cd) Kq
        (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1) W) := by
  classical
  have hp := kernelNum_zdeg N Q0 P N.det ρ ρ πr πc G.hN rfl G.hP G.hQ G.hd0 Kr c0 G.hK x y
  have hdp := dh_kernelNum_zdeg (pivW r v) tg N Q0 P N.det ρ ρ πr πc lam G.hN rfl G.hP G.hQ
    G.hd0 G.dN G.dP G.dQ G.hdd Kr c0 G.hK G.dK x y
  have hmain : Cd ^ (2 * e) ∣ ztop (pivW r v) ((2 * Kq : ℕ) : ℤ)
      (dh tg (kernelNum N Q0 P N.det Kr x y)) := by
    rw [hKq]
    rw [G.ztop_dh_kernelNum x y]
    refine Finset.dvd_sum fun a _ => Finset.dvd_sum fun b _ => ?_
    obtain ⟨E1, h1⟩ := ellNum_top_div G Cd e hadj hdet x a
    obtain ⟨E2, h2⟩ := uNum_top_div G Cd e hadj hdet y b
    have := mul_dvd_mul (Dvd.intro _ h1.symm) (Dvd.intro _ h2.symm)
    rw [← pow_add, ← two_mul] at this
    rw [mul_right_comm]
    exact this.mul_right _
  obtain ⟨W0, hW0⟩ := hmain
  have hpow : ZDeg (pivW r v) 0 (Cd ^ (2 * e)) := by
    simpa using hCd.pow_nat (2 * e)
  have hztop : ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) (dh tg (kernelNum N Q0 P N.det Kr x y)) =
      Cd ^ (2 * e) * ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0 := by
    rw [← ztop_ztop, hW0]
    exact ztop_mul_weightZero _ hpow W0
  have step := ztop_dD_substΨ hr hv0 hv tg hnpiv L0 q hqw hqt (c := c0 + πr x - πc y) hp
    (2 * Kq) (by rw [hKq, hlam]) (by rw [hKq]; simpa [hlam] using hdp)
  refine ⟨MvPolynomial.aeval (qTop (r := r) (v := v) q)
    (ztop (pivW r v) ((2 * Kq : ℕ) : ℤ) W0), ?_, ?_⟩
  · rw [step, hztop, map_mul, aeval_qTop_zero hr hv0 hv q hpow]
  · refine good_aeval_qTop hr hv0 hv hQ hsp q hZ Kq _ fun d hd => ?_
    rw [MvPolynomial.mem_support_iff] at hd
    rw [coeff_ztop] at hd
    by_contra hne
    apply hd
    rw [if_neg]
    intro h2
    apply hne
    exact_mod_cast h2

end maskbudgetgeneric

end SkewRibbonRecognition
