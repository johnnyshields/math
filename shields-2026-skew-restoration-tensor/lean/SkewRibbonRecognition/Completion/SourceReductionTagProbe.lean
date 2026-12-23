-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionTagProbe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionTagProbe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionTagProbe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagRow

/-!
# The tag derivative of `G_k`, weight `2 k - 2 L_0 - 2`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`, second bound): "Its half-unit slack and integral free weight give a loss
of at least `L_0 + 1`."  Every monomial of a determinant of entries `h_m` has even pivot weight, a
derivative along a letter of even weight keeps this, and a polynomial of even weights bounded by an
odd integer is bounded by the preceding even one.  So the bound `2 k - 2 L_0 - 1` of
`rowMat_dh_tag_zdeg` improves to `2 k - 2 L_0 - 2` for the row probe (`insG_dh_tag_zdeg`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing Matrix SkewRibbonRecognition.Comparison

section evenw

/-- Every monomial of `p` has even pivot weight. -/
def EvenW (r v : ℤ) (p : Lambda) : Prop :=
  ∀ d ∈ p.support, Even (Finsupp.weight (pivW r v) d)

variable {r v : ℤ}

theorem EvenW.zero : EvenW r v 0 := fun d hd => by simp at hd

theorem EvenW.add {p q : Lambda} (hp : EvenW r v p) (hq : EvenW r v q) : EvenW r v (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  · exact hp d h
  · exact hq d h

theorem EvenW.mul {p q : Lambda} (hp : EvenW r v p) (hq : EvenW r v q) : EvenW r v (p * q) := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hd)
  rw [map_add]
  exact (hp a ha).add (hq b hb)

theorem EvenW.sum {ι : Type*} (s : Finset ι) (p : ι → Lambda) (h : ∀ i ∈ s, EvenW r v (p i)) :
    EvenW r v (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvenW.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem EvenW.one : EvenW r v 1 := by
  intro d hd
  rw [MvPolynomial.support_one] at hd
  simp at hd
  subst hd; simp

theorem EvenW.prod {ι : Type*} (s : Finset ι) (p : ι → Lambda) (h : ∀ i ∈ s, EvenW r v (p i)) :
    EvenW r v (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvenW.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem EvenW.intCast_mul (n : ℤ) {p : Lambda} (hp : EvenW r v p) :
    EvenW r v ((n : Lambda) * p) := by
  have : (n : Lambda) = MvPolynomial.C (n : ℚ) := by simp
  rw [this]
  intro d hd
  apply hp
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.coeff_C_mul] at hd
  intro h; exact hd (by simp [h])

theorem EvenW.hh (m : ℤ) : EvenW r v (hh m) := hh_weight_even r v m

theorem EvenW.det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Lambda)
    (h : ∀ a b, EvenW r v (M a b)) : EvenW r v M.det := by
  rw [Matrix.det_apply]
  refine EvenW.sum _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact EvenW.intCast_mul _ (EvenW.prod _ _ fun i _ => h _ _)

theorem EvenW.dh (n : ℕ+) (hn : Even (pivW r v n)) {p : Lambda} (hp : EvenW r v p) :
    EvenW r v (dh n p) := by
  classical
  intro d hd
  have hd' : d ∈ (MvPolynomial.pderiv n p).support := hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd'
  have hne : p.coeff (d + Finsupp.single n 1) ≠ 0 := fun h => hd' (by simp [h])
  have h1 := hp _ (MvPolynomial.mem_support_iff.2 hne)
  rw [map_add, Finsupp.weight_apply (pivW r v) (Finsupp.single n 1)] at h1
  simp only [Finsupp.sum_single_index, zero_mul, one_smul, smul_eq_mul, one_mul] at h1
  have := (Nat.even_add.1 h1).2 hn
  exact this

theorem zdeg_pred_of_even {k : ℤ} (hk : k % 2 = 1) {p : Lambda} (hz : ZDeg (pivW r v) k p)
    (he : EvenW r v p) : ZDeg (pivW r v) (k - 1) p := by
  intro d hd
  have h1 := hz d hd
  obtain ⟨j, hj⟩ := he d hd
  omega

end evenw

section probe

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- **The tag derivative of `G_k`.**  For a letter `h_n` of label `n = r L_0 + e`, `0 < L_0`,
`v < e < 2 r`, the derivative `∂_{h_n} G_k` has pivot weight at most `2 k - 2 L_0 - 2`. -/
theorem insG_dh_tag_zdeg (k : ℕ) {L0 e : ℤ} (hL : 0 < L0) (he1 : v < e) (n : ℕ+)
    (hn : (n : ℤ) = r * L0 + e) :
    ZDeg (pivW r v) (2 * k - 2 * L0 - 2) (dh n (insG hh r Bp Bm Cp Cm s t k)) := by
  classical
  have hdet := rowk_det d hs0 hs hsp ht0 ht htp k
  set sg : Lambda := (-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) with hsg
  have hsq : sg * sg = 1 := by rw [hsg, ← mul_pow]; simp
  have hG : insG hh r Bp Bm Cp Cm s t k = sg * (rowMat d s t k).det := by
    rw [hdet, ← mul_assoc, hsq, one_mul]
  have hs1 : sg = 1 ∨ sg = -1 := by rw [hsg]; exact neg_one_pow_eq_or _ _
  have hdsg : dh n sg = 0 := by
    rcases hs1 with h | h <;> rw [h]
    · exact Derivation.map_one_eq_zero _
    · simp
  have hD : dh n (insG hh r Bp Bm Cp Cm s t k) = sg * dh n (rowMat d s t k).det := by
    rw [hG, Derivation.leibniz, hdsg]; simp
  have hr : 0 < r := by have := d.hv; have := d.hv0; omega
  have hz := rowMat_dh_tag_zdeg d hs0 hs ht0 ht k hL he1 n hn
  have hev : EvenW r v (dh n (rowMat d s t k).det) := by
    refine EvenW.dh n (pivW_even r v n) (EvenW.det _ fun a b => ?_)
    rw [rowMat_eq_labels d hs0 hs ht0 ht]
    exact EvenW.hh _
  have hz2 := zdeg_pred_of_even (k := 2 * k - 2 * L0 - 1) (by omega) hz hev
  rw [hD]
  have hsgz : ZDeg (pivW r v) 0 sg := by
    rcases hs1 with h | h <;> rw [h]
    · exact ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1)
    · exact ZDeg.neg (ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1))
  have := hsgz.mul hz2
  simpa [show (2 * (k : ℤ) - 2 * L0 - 1 - 1) = 2 * k - 2 * L0 - 2 by ring] using this

end probe

end SkewRibbonRecognition
