-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagDetGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagDetGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagDetGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagDet

/-!
# The derivative of a determinant along a costly letter, for general entries

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "An internal tag occurrence in an inverse has the same loss: its only cost-`L_0`
placement is private/private, which cannot join the two marked endpoints critically."  This is
`dh_det_zdeg_tag` for a matrix whose entries are arbitrary polynomials of `Λ` (in particular a
matrix with a row replaced by constants, whose determinant is an adjugate entry): whenever the
derivative of an entry is nonzero it is a constant, of cost at least `c₀`, with equality only
between two odd vertices, then the derivative of the determinant has weight at most
`∑ ρ - ∑ γ - c₀ - 1` (`dh_det_zdeg_tag_gen`), and so does the derivative of an adjugate entry
between two vertices of even potential (`dh_adjugate_zdeg_tag`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section taggen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The derivative of a determinant along a costly letter**, for general entries. -/
theorem dh_det_zdeg_tag_gen (w : ℕ+ → ℕ) (n : ℕ+) (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (c0 : ℤ) (hc0 : 0 < c0)
    (hwt : ∀ a b, ZDeg w (ρ a - γ b) (M a b))
    (hodd : ∀ a b, (ρ a - γ b) % 2 = 1 → ztop w (ρ a - γ b) (M a b) = 0)
    (hbal : ∑ a, (if ρ a % 2 = 1 then ρ a else 0) = ∑ b, (if γ b % 2 = 1 then γ b else 0))
    (htag : ∀ a b, dh n (M a b) ≠ 0 → ZDeg w 0 (dh n (M a b)) ∧
      c0 ≤ ρ a - γ b ∧ (ρ a - γ b = c0 → ρ a % 2 = 1 ∧ γ b % 2 = 1)) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - c0 - 1) (dh n M.det) := by
  classical
  rw [dh_det_apply]
  refine ZDeg.sum _ _ fun σ _ => ?_
  refine ZDeg.smul_int _ (ZDeg.sum _ _ fun i _ => ?_)
  by_cases hl : dh n (M (σ i) i) = 0
  · rw [hl, mul_zero]; exact ZDeg.zero _
  obtain ⟨hd0, hci, hpar⟩ := htag _ _ hl
  have hsum : ∑ j ∈ Finset.univ.erase i, (ρ (σ j) - γ j) =
      ∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i) := by
    have h1 : ∑ j, (ρ (σ j) - γ j) = ∑ a, ρ a - ∑ b, γ b := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ ρ]
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hprod : ZDeg w (∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i))
      (∏ j ∈ Finset.univ.erase i, M (σ j) j) := by
    rw [← hsum]
    exact ZDeg.prod _ _ _ fun j _ => hwt _ _
  have key : ZDeg w (∑ a, ρ a - ∑ b, γ b - c0 - 1) (∏ j ∈ Finset.univ.erase i, M (σ j) j) := by
    by_cases hgt : c0 < ρ (σ i) - γ i
    · exact hprod.mono (by omega)
    have hceq : ρ (σ i) - γ i = c0 := by omega
    rw [hceq] at hprod
    refine zdeg_of_ztop_zero hprod ?_
    by_contra hne
    rw [← hceq, ← hsum, ztop_prod _ _ _ fun j _ => hwt _ _] at hne
    have hne' := Finset.prod_ne_zero_iff.1 hne
    have hnn : ∀ j, j ≠ i → 0 ≤ ρ (σ j) - γ j ∧ (ρ (σ j) - γ j) % 2 = 0 := by
      intro j hj
      have h1 := hne' j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact h1 (by
          have := zdeg_neg_zero (by omega) (hwt (σ j) j)
          rw [this]; ext d; simp [coeff_ztop])
      · by_contra hodd'
        exact h1 (hodd _ _ (by omega))
    obtain ⟨hρi, hγi⟩ := hpar hceq
    have hiff : ∀ j, (γ j % 2 = 1 ↔ ρ (σ j) % 2 = 1) := by
      intro j
      by_cases hj : j = i
      · subst hj; exact ⟨fun _ => hρi, fun _ => hγi⟩
      · have := (hnn j hj).2; omega
    have hz : ∑ j, (if γ j % 2 = 1 then ρ (σ j) - γ j else 0) = 0 := by
      have e1 : ∑ j, (if γ j % 2 = 1 then ρ (σ j) else 0) =
          ∑ a, (if ρ a % 2 = 1 then ρ a else 0) := by
        rw [← Equiv.sum_comp σ (fun a => if ρ a % 2 = 1 then ρ a else 0)]
        exact Finset.sum_congr rfl fun j _ => by simp only [hiff j]
      have e2 : ∑ j, (if γ j % 2 = 1 then ρ (σ j) - γ j else 0) =
          ∑ j, (if γ j % 2 = 1 then ρ (σ j) else 0) - ∑ j, (if γ j % 2 = 1 then γ j else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [e2, e1, hbal]; ring
    have hnon : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ (if γ j % 2 = 1 then ρ (σ j) - γ j else 0) := by
      intro j _
      split_ifs
      · by_cases hj : j = i
        · subst hj; omega
        · exact (hnn j hj).1
      · exact le_rfl
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnon).1 hz i (Finset.mem_univ i)
    rw [if_pos hγi] at hzero
    omega
  have := key.mul hd0
  simpa using this

/-- **The derivative of an adjugate entry along a costly letter.**  For two vertices `c`, `i` of
even potential, in a balanced matrix whose entries have no leading form of odd cost, the derivative
of the adjugate entry `(c, i)` has weight at most `ρ-bound - c₀ - 1`. -/
theorem dh_adjugate_zdeg_tag (w : ℕ+ → ℕ) (n : ℕ+) (M : Matrix ι ι Lambda) (ρ γ : ι → ℤ)
    (c0 : ℤ) (hc0 : 0 < c0)
    (hwt : ∀ a b, ZDeg w (ρ a - γ b) (M a b))
    (hodd : ∀ a b, (ρ a - γ b) % 2 = 1 → ztop w (ρ a - γ b) (M a b) = 0)
    (hbal : ∑ a, (if ρ a % 2 = 1 then ρ a else 0) = ∑ b, (if γ b % 2 = 1 then γ b else 0))
    (htag : ∀ a b, dh n (M a b) ≠ 0 → ZDeg w 0 (dh n (M a b)) ∧
      c0 ≤ ρ a - γ b ∧ (ρ a - γ b = c0 → ρ a % 2 = 1 ∧ γ b % 2 = 1))
    (i c : ι) (hi : ρ i % 2 = 0) (hc : γ c % 2 = 0) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - ρ i + γ c - c0 - 1) (dh n ((Matrix.adjugate M) c i)) := by
  classical
  rw [Matrix.adjugate_apply]
  have hrow : ∀ b, dh n ((Pi.single c (1 : Lambda) : ι → Lambda) b) = 0 := by
    intro b
    by_cases hb : b = c
    · subst hb; simp only [Pi.single_eq_same]; exact Derivation.map_one_eq_zero _
    · simp only [Pi.single_eq_of_ne hb]; exact map_zero _
  have hconstD : ∀ b, ZDeg w (γ c - γ b) ((Pi.single c (1 : Lambda) : ι → Lambda) b) := by
    intro b
    by_cases hb : b = c
    · subst hb
      simp only [Pi.single_eq_same, sub_self]
      refine ZDeg.of_wdeg (k := 0) ?_
      rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1
    · simp only [Pi.single_eq_of_ne hb]; exact ZDeg.zero _
  have := dh_det_zdeg_tag_gen w n (M.updateRow i (Pi.single c 1)) (Function.update ρ i (γ c)) γ
    c0 hc0
    (fun a b => by
      by_cases ha : a = i
      · subst ha
        simp only [Matrix.updateRow_self, Function.update_self]
        exact hconstD b
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha]
        exact hwt a b)
    (fun a b hab => by
      by_cases ha : a = i
      · subst ha
        simp only [Matrix.updateRow_self, Function.update_self] at hab ⊢
        by_cases hb : b = c
        · subst hb; omega
        · simp only [Pi.single_eq_of_ne hb]; exact ztop_zero _
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha] at hab ⊢
        exact hodd a b hab)
    (by
      have e1 : ∑ a, (if Function.update ρ i (γ c) a % 2 = 1 then Function.update ρ i (γ c) a else 0)
          = ∑ a, (if ρ a % 2 = 1 then ρ a else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a = i
        · subst ha; simp only [Function.update_self]; rw [if_neg (by omega), if_neg (by omega)]
        · simp [Function.update_of_ne ha]
      rw [e1]; exact hbal)
    (fun a b hne => by
      by_cases ha : a = i
      · subst ha
        simp only [Matrix.updateRow_self] at hne
        exact absurd (hrow b) hne
      · simp only [Matrix.updateRow_ne ha, Function.update_of_ne ha] at hne ⊢
        exact htag a b hne)
  have hs : ∑ a, Function.update ρ i (γ c) a = ∑ a, ρ a - ρ i + γ c := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [Finset.sdiff_singleton_eq_erase]
    ring
  rw [hs] at this
  have e : ∑ a, ρ a - ρ i + γ c - ∑ b, γ b - c0 - 1 = ∑ a, ρ a - ∑ b, γ b - ρ i + γ c - c0 - 1 := by
    ring
  rw [e] at this
  exact this

end taggen

end SkewRibbonRecognition
