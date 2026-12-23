-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetSubst
import SkewRibbonRecognition.Completion.SourceReductionTopEntry
import SkewRibbonRecognition.Comparison.Currents

/-!
# The derivative of a determinant along a costly letter

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "a direct source occurrence of `t_*` costs at least `L_0`.  Equality is possible
only in the private/private sector ... Such a forward entry cannot close within the balanced private
blocks ... Its half-unit slack and integral free weight give a loss of at least `L_0 + 1`."

`dh_det_zdeg_tag` is the determinant-level form.  For a matrix of labels `h_{lr a - lc b}` whose
entry `(a, b)` has weight at most `ρ a - γ b`, where no leading entry has odd cost and the odd rows
and odd columns carry the same total potential, the derivative along a letter `h_n` of cost at
least `c0 > 0`, attained only between two odd vertices, has weight at most
`∑ ρ - ∑ γ - c0 - 1`.  The cofactor of a tight placement is a leading form that cannot close: its
nonzero permutation terms would match odd rows to odd columns and force every odd difference to
vanish.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section tagdet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dh_prod (n : ℕ+) (s : Finset ι) (f : ι → Lambda) :
    dh n (∏ j ∈ s, f j) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * dh n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [smul_eq_mul]
    rw [mul_comm (∏ j ∈ s, f j), Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.erase_insert_of_ne (by rintro rfl; exact ha hi), Finset.prod_insert
      (fun h => ha (Finset.mem_of_mem_erase h)), mul_assoc]

theorem dh_det_apply (n : ℕ+) (M : Matrix ι ι Lambda) :
    dh n M.det = ∑ σ : Equiv.Perm ι, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Lambda) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * dh n (M (σ i) i) := by
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, Derivation.leibniz, dh_prod]
  simp [Derivation.map_intCast]

theorem zdeg_neg_zero {w : ℕ+ → ℕ} {k : ℤ} {p : Lambda} (hk : k < 0) (hp : ZDeg w k p) : p = 0 := by
  ext d
  by_contra h
  have := hp d (MvPolynomial.mem_support_iff.2 h)
  have : (0 : ℤ) ≤ (Finsupp.weight w d : ℤ) := by positivity
  omega

theorem zdeg_of_ztop_zero {w : ℕ+ → ℕ} {k : ℤ} {p : Lambda} (hp : ZDeg w k p)
    (h0 : ztop w k p = 0) : ZDeg w (k - 1) p := by
  intro d hd
  have h1 := hp d hd
  by_contra hne
  have heq : (Finsupp.weight w d : ℤ) = k := by omega
  have := congrArg (fun q => q.coeff d) h0
  simp only [coeff_ztop, if_pos heq, MvPolynomial.coeff_zero] at this
  exact (MvPolynomial.mem_support_iff.1 hd) this

/-- **The derivative of a determinant along a costly letter.** -/
theorem dh_det_zdeg_tag (w : ℕ+ → ℕ) (n : ℕ+) (lr lc : ι → ℤ) (ρ γ : ι → ℤ) (c0 : ℤ)
    (hc0 : 0 < c0)
    (hwt : ∀ a b, ZDeg w (ρ a - γ b) (hh (lr a - lc b)))
    (hodd : ∀ a b, (ρ a - γ b) % 2 = 1 → ztop w (ρ a - γ b) (hh (lr a - lc b)) = 0)
    (hbal : ∑ a, (if ρ a % 2 = 1 then ρ a else 0) = ∑ b, (if γ b % 2 = 1 then γ b else 0))
    (htag : ∀ a b, lr a - lc b = (n : ℤ) →
      c0 ≤ ρ a - γ b ∧ (ρ a - γ b = c0 → ρ a % 2 = 1 ∧ γ b % 2 = 1)) :
    ZDeg w (∑ a, ρ a - ∑ b, γ b - c0 - 1)
      (dh n (Matrix.of fun a b => hh (lr a - lc b)).det) := by
  classical
  rw [dh_det_apply]
  refine ZDeg.sum _ _ fun σ _ => ?_
  refine ZDeg.smul_int _ (ZDeg.sum _ _ fun i _ => ?_)
  by_cases hl : lr (σ i) - lc i = (n : ℤ)
  swap
  · simp [dh_hh, hl]
    exact ZDeg.zero _
  simp only [Matrix.of_apply, dh_hh, if_pos hl, mul_one]
  obtain ⟨hci, hpar⟩ := htag _ _ hl
  have hsum : ∑ j ∈ Finset.univ.erase i, (ρ (σ j) - γ j) =
      ∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i) := by
    have h1 : ∑ j, (ρ (σ j) - γ j) = ∑ a, ρ a - ∑ b, γ b := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp σ ρ]
    rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  have hprod : ZDeg w (∑ a, ρ a - ∑ b, γ b - (ρ (σ i) - γ i))
      (∏ j ∈ Finset.univ.erase i, hh (lr (σ j) - lc j)) := by
    rw [← hsum]
    exact ZDeg.prod _ _ _ fun j _ => hwt _ _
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
    have e1 : ∑ j, (if γ j % 2 = 1 then ρ (σ j) else 0) = ∑ a, (if ρ a % 2 = 1 then ρ a else 0) := by
      rw [← Equiv.sum_comp σ (fun a => if ρ a % 2 = 1 then ρ a else 0)]
      exact Finset.sum_congr rfl fun j _ => by simp only [hiff j]
    have e2 : ∑ j, (if γ j % 2 = 1 then ρ (σ j) - γ j else 0) =
        ∑ j, (if γ j % 2 = 1 then ρ (σ j) else 0) - ∑ j, (if γ j % 2 = 1 then γ j else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [e2, e1, hbal]; ring
  have hnon : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (if γ j % 2 = 1 then ρ (σ j) - γ j else 0) := by
    intro j _
    split_ifs
    · by_cases hj : j = i
      · subst hj; omega
      · exact (hnn j hj).1
    · exact le_rfl
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnon).1 hz i (Finset.mem_univ i)
  rw [if_pos hγi] at hzero
  omega

end tagdet

end SkewRibbonRecognition
