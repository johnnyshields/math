-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionKernelDiv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionKernelDiv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionKernelDiv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionKernelSource

/-!
# The leading forms of the cleared rows and columns carry the factor `C^M`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "The private determinants cancel in these marked-to-marked Cramer ratios."  If the
leading form of every marked-to-marked adjugate entry of the native matrix, and of its determinant,
is divisible by `Cd ^ e`, then so is the leading form of every cleared row `ℓ̃_x` and cleared column
`ũ_y` at its exact weight (`ellNum_top_div`, `uNum_top_div`): at an odd vertex the leading form
vanishes by parity, at a port it is a multiple of the determinant, and at a marked native vertex it
is a sum over the marked columns (rows) of a port entry times a marked adjugate entry.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

theorem ztop_neg' {σ K : Type*} [CommRing K] {w : σ → ℕ} (k : ℤ) (p : MvPolynomial σ K) :
    ztop w k (-p) = -ztop w k p := by
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, coeff_ztop]
  split_ifs <;> simp

section kerneldiv

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {r v : ℤ} {k : ℕ+} {lam c0 : ℤ} {N : Matrix n n Lambda} {P : Matrix m n Lambda}
  {Q0 : Matrix n m Lambda} {Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda} {ρ : n → ℤ} {πr πc : m → ℤ}
  (G : GradedKernel r v k lam c0 N P Q0 Kr ρ πr πc) (Cd : Lambda) (e : ℕ)
  (hadj : ∀ c i : n, ∃ E : Lambda, ρ c % 2 = 0 → ρ i % 2 = 0 →
    ztop (pivW r v) (ρ c - ρ i) ((Matrix.adjugate N) c i) = Cd ^ e * E)
  (hdet : ∃ E : Lambda, ztop (pivW r v) 0 N.det = Cd ^ e * E)

include G hadj hdet in
/-- **The leading form of a cleared row is divisible by `Cd ^ e`.** -/
theorem ellNum_top_div (x : m) (a : n ⊕ m) :
    ∃ E : Lambda, ztop (pivW r v) (πr x - Sum.elim ρ πr a) (ellNum N P N.det x a) = Cd ^ e * E := by
  choose Eadj hEadj using hadj
  obtain ⟨Edet, hEdet⟩ := hdet
  have hpx := G.pr_even x
  rcases a with i | x'
  · by_cases hi : ρ i % 2 = 0
    · refine ⟨-∑ c, if ρ c % 2 = 0 then ztop (pivW r v) (πr x - ρ c) (P x c) * Eadj c i else 0, ?_⟩
      simp only [ellNum, Sum.elim_inl]
      rw [ztop_neg', ztop_sum, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : ρ c % 2 = 0
      · rw [if_pos hc]
        have hadjb := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl c i
        have := ztop_mul (G.hP x c) hadjb
        have e1 : πr x - ρ i = (πr x - ρ c) + (ρ c - ρ i) := by ring
        rw [e1, this, hEadj c i hc hi]
        ring
      · rw [if_neg hc]
        have h1 := (G.hP x c).of_even_odd (G.eP x c) (by omega)
        have hadjb := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl c i
        have := ztop_eq_zero_of_zdeg_lt (h1.mul hadjb) (K0 := πr x - ρ i) (by omega)
        rw [this, mul_zero]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      have hw := ellNum_zdeg N P N.det ρ ρ πr G.hN rfl G.hP G.hd0 x (Sum.inl i)
      have hev : EvenW r v (ellNum N P N.det x (Sum.inl i)) := by
        simp only [ellNum, Sum.elim_inl]
        exact EvenW.neg (EvenW.sum _ _ fun c _ => (G.eP x c).mul (EvenW.adjugate N G.eN c i))
      have := hw.of_even_odd hev (by simp only [Sum.elim_inl]; omega)
      exact ztop_eq_zero_of_zdeg_lt this (by omega)
  · by_cases h : x' = x
    · subst h
      simp only [ellNum, Sum.elim_inr, if_true]
      refine ⟨Edet, ?_⟩
      rw [sub_self]; exact hEdet
    · refine ⟨0, ?_⟩
      simp only [ellNum, Sum.elim_inr, if_neg h]
      rw [mul_zero]; exact ztop_zero _

include G hadj hdet in
/-- **The leading form of a cleared column is divisible by `Cd ^ e`.** -/
theorem uNum_top_div (y : m) (b : n ⊕ m) :
    ∃ E : Lambda, ztop (pivW r v) (Sum.elim ρ πc b - πc y) (uNum N Q0 N.det y b) = Cd ^ e * E := by
  choose Eadj hEadj using hadj
  obtain ⟨Edet, hEdet⟩ := hdet
  have hpy := G.pc_even y
  rcases b with j | y'
  · by_cases hj : ρ j % 2 = 0
    · refine ⟨-∑ i, if ρ i % 2 = 0 then Eadj j i * ztop (pivW r v) (ρ i - πc y) (Q0 i y) else 0, ?_⟩
      simp only [uNum, Sum.elim_inl]
      rw [ztop_neg', ztop_sum, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ρ i % 2 = 0
      · rw [if_pos hi]
        have hadjb := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl j i
        have := ztop_mul hadjb (G.hQ i y)
        have e1 : ρ j - πc y = (ρ j - ρ i) + (ρ i - πc y) := by ring
        rw [e1, this, hEadj j i hj hi]
        ring
      · rw [if_neg hi]
        have h1 := (G.hQ i y).of_even_odd (G.eQ i y) (by omega)
        have hadjb := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl j i
        have := ztop_eq_zero_of_zdeg_lt (hadjb.mul h1) (K0 := ρ j - πc y) (by omega)
        rw [this, mul_zero]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      have hw := uNum_zdeg N Q0 N.det ρ ρ πc G.hN rfl G.hQ G.hd0 y (Sum.inl j)
      have hev : EvenW r v (uNum N Q0 N.det y (Sum.inl j)) := by
        simp only [uNum, Sum.elim_inl]
        exact EvenW.neg (EvenW.sum _ _ fun i _ => (EvenW.adjugate N G.eN j i).mul (G.eQ i y))
      have := hw.of_even_odd hev (by simp only [Sum.elim_inl]; omega)
      exact ztop_eq_zero_of_zdeg_lt this (by omega)
  · by_cases h : y' = y
    · subst h
      simp only [uNum, Sum.elim_inr, if_true]
      refine ⟨Edet, ?_⟩
      rw [sub_self]; exact hEdet
    · refine ⟨0, ?_⟩
      simp only [uNum, Sum.elim_inr, if_neg h]
      rw [mul_zero]; exact ztop_zero _

end kerneldiv

end SkewRibbonRecognition
