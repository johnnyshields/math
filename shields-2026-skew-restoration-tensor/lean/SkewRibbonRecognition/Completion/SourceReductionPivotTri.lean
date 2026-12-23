-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotTri.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotTri.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotTri.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPivotCoeff

/-!
# The pivot letters enter the row probes triangularly

Formalizes `G_k = a_k z_k + 𝓡_k` of `shields-2026-skew-ribbon-recognition.tex` (proof of
`rt:principal-star`, "Moving pivots and their weighted budget"), with the pivot letters
`z_j = h_{rj+v}`: the probe `G_k` involves no letter `h_m` of index `m > rk+v`
(`dh_insG_zero`), is affine in `z_k` with the coefficient `a_k` of `pivot_row_coeff`, which
itself involves no pivot letter of index at least `r` (`dh_rowk_coeff_zero`), and so the
remainder `𝓡_k = G_k - a_k z_k` is annihilated by `∂_{z_j}` for every `j ≥ k`
(`pivot_remainder_zero`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-- Partial derivatives of a multivariate polynomial commute. -/
theorem dh_comm (i j : ℕ+) (p : Lambda) : dh i (dh j p) = dh j (dh i p) := by
  unfold dh
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    have hX : ∀ a b : ℕ+, MvPolynomial.pderiv a (MvPolynomial.pderiv b
        (MvPolynomial.X m : Lambda)) = 0 := by
      intro a b
      rw [MvPolynomial.pderiv_X]
      by_cases h : m = b
      · simp [Pi.single_apply, h]
      · simp [Pi.single_apply, h]
    simp only [MvPolynomial.pderiv_mul, map_add, hX, hp]
    ring

section tri

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

include d hs0 hs hsp ht0 ht htp

/-- **`G_k` involves no letter of index above `r k + v`.** -/
theorem dh_insG_zero (k : ℕ) (m : ℕ+) (hm : r * k + v < (m : ℤ)) :
    dh m (insG hh r Bp Bm Cp Cm s t k) = 0 := by
  classical
  have hdet := rowk_det d hs0 hs hsp ht0 ht htp k
  set sg : Lambda := (-1 : Lambda) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) +
      (Cp.filter (· < t)).card) with hsg
  have hsq : sg * sg = 1 := by rw [hsg, ← mul_pow]; simp
  have hG : insG hh r Bp Bm Cp Cm s t k = sg * (rowMat d s t k).det := by
    rw [hdet, ← mul_assoc, hsq, one_mul]
  have hD : dh m (rowMat d s t k).det = 0 := by
    refine derivation_det_zero (dh m) _ ?_
    unfold rowMat
    rw [jtBorder_eq_of]
    ext a b
    rw [Matrix.map_apply, Matrix.of_apply, dh_hh, Matrix.zero_apply, if_neg]
    have h1 : ∀ a : Fin (rowI r Bp Bm k).card ⊕ Unit, (Sum.elim ((rowI r Bp Bm k).orderEmbOfFin rfl) (fun _ => r * (k : ℤ) + s) a) ≤
        r * k + v := by
      rintro (a | a)
      · exact chain_le_top d.hv d.hv0 d.hp d.hm k _ (Finset.orderEmbOfFin_mem _ _ a)
      · simp only [Sum.elim_inr]; omega
    have h2 : ∀ b : Fin (rowI r Bp Bm k).card ⊕ Unit, 0 ≤ (Sum.elim ((rowI r Cp Cm k).orderEmbOfFin (chain_card_eq d _).symm)
        (fun _ => t) b) := by
      rintro (b | b)
      · exact chain_nonneg d.hv d.hv0 d.hp' d.hm' _ _ (Finset.orderEmbOfFin_mem _ _ b)
      · exact ht0
    have := h1 a; have := h2 b
    omega
  have hs' : dh m sg = 0 := dh_markSign m _
  rw [hG, (dh m).leibniz, hD, hs']
  simp

/-- The coefficient `a_k` involves no letter of index at least `r` and above `v`. -/
theorem dh_rowk_coeff_zero (k : ℕ) (m w : ℕ+) (hm1 : (r : ℤ) ≤ m) (hm2 : v < (m : ℤ))
    (hw : (w : ℤ) = v) :
    dh m ((-1) ^ (k * (Bp.card + Bm.card)) * jtDet hh Bp Cp ^ (k - 1) * jtDet hh Bm Cm ^ k *
        (jtDet hh Bp Cp * dh w (jtDet hh (insert s Bp) (insert t Cp)) -
          jtDet hh (insert s Bp) (insert t Cp) * dh w (jtDet hh Bp Cp))) = 0 := by
  have hB : dh m (jtDet hh Bp Cp) = 0 := by
    refine dh_jtDet_zero m _ _ fun b hb c hc => ?_
    have := d.hp b hb; have := d.hp' c hc; omega
  have hC : dh m (jtDet hh Bm Cm) = 0 := by
    refine dh_jtDet_zero m _ _ fun b hb c hc => ?_
    have := d.hm b hb; have := d.hm' c hc; have := d.hv0; omega
  have hmem : ∀ {S T : Finset ℤ}, (∀ x ∈ S, 0 ≤ x ∧ x ≤ v) → (∀ x ∈ T, 0 ≤ x ∧ x ≤ v) →
      dh m (jtDet hh S T) = 0 := by
    intro S T hS hT
    refine dh_jtDet_zero m _ _ fun b hb c hc => ?_
    have := hS b hb; have := hT c hc; omega
  have hA : dh m (jtDet hh (insert s Bp) (insert t Cp)) = 0 := by
    refine hmem (fun x hx => ?_) (fun x hx => ?_)
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨hs0, hs⟩
      · exact d.hp x hx
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨ht0, ht⟩
      · exact d.hp' x hx
  have hdA : dh m (dh w (jtDet hh (insert s Bp) (insert t Cp))) = 0 := by
    rw [dh_comm, hA, map_zero]
  have hdB : dh m (dh w (jtDet hh Bp Cp)) = 0 := by
    rw [dh_comm, hB, map_zero]
  simp only [(dh m).leibniz, (dh m).leibniz_pow, map_sub, hB, hC, hA, hdA, hdB, dh_markSign,
    smul_eq_mul, smul_zero]
  simp

/-- The pivot coefficient `a_k = (-1)^{k n₀} B^{k-1} C^k 𝒲`, `𝒲 = B ∂_{h_w} A - A ∂_{h_w} B`. -/
noncomputable def pivotCoeff (Bp Bm Cp Cm : Finset ℤ) (s t : ℤ) (w : ℕ+) (k : ℕ) : Lambda :=
  (-1) ^ (k * (Bp.card + Bm.card)) * jtDet hh Bp Cp ^ (k - 1) * jtDet hh Bm Cm ^ k *
    (jtDet hh Bp Cp * dh w (jtDet hh (insert s Bp) (insert t Cp)) -
      jtDet hh (insert s Bp) (insert t Cp) * dh w (jtDet hh Bp Cp))

/-- **`G_k` is affine in the pivot letter**: the second derivative along `h_{rk+v}` vanishes. -/
theorem pivot_affine (k : ℕ) (hk : 1 ≤ k) (w : ℕ+) (hw : (w : ℤ) = v)
    (hvs : v ∈ Bp ∨ s = v) (h0t : 0 ∈ Cp ∨ t = 0)
    (hB : jtDet hΛ Bp Cp ≠ 0) (hC' : jtDet hΛ Bm Cm ≠ 0) (n : ℕ+) (hn : (n : ℤ) = r * k + v) :
    dh n (dh n (insG hh r Bp Bm Cp Cm s t k)) = 0 := by
  have hr0 : 0 < r := by have := d.hv; have := d.hv0; omega
  have hrk : (r : ℤ) ≤ n := by
    have h1 : r * 1 ≤ r * (k : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hr0.le
    have := d.hv0; omega
  have hvn : v < (n : ℤ) := by have := d.hv; omega
  rw [rowk_coeff d hs0 hs hsp ht0 ht htp k hk n w hn hw hvs h0t hB hC']
  exact dh_rowk_coeff_zero d hs0 hs hsp ht0 ht htp k n w hrk hvn hw

/-- **`G_k` is affine in the pivot `z_k`**, with coefficient `a_k`, and the remainder
`𝓡_k = G_k - a_k z_k` is annihilated by `∂_{z_j}` for every `j ≥ k`: it involves only the earlier
pivots and the spectators.  Here `z_j = h_{rj+v}`. -/
theorem pivot_remainder_zero (k : ℕ) (hk : 1 ≤ k) (w : ℕ+) (hw : (w : ℤ) = v)
    (hvs : v ∈ Bp ∨ s = v) (h0t : 0 ∈ Cp ∨ t = 0)
    (hB : jtDet hΛ Bp Cp ≠ 0) (hC' : jtDet hΛ Bm Cm ≠ 0) (n : ℕ+) (hn : (n : ℤ) = r * k + v)
    (j : ℕ) (hj : k ≤ j) (m : ℕ+) (hm : (m : ℤ) = r * j + v) :
    dh m (insG hh r Bp Bm Cp Cm s t k - pivotCoeff Bp Bm Cp Cm s t w k * hh n) = 0 := by
  have hr0 : 0 < r := by have := d.hv; have := d.hv0; omega
  have hrk : (r : ℤ) ≤ n := by
    have h1 : r * 1 ≤ r * (k : ℤ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hr0.le
    have := d.hv0; omega
  have hvn : v < (n : ℤ) := by have := d.hv; omega
  have hcoef := dh_rowk_coeff_zero d hs0 hs hsp ht0 ht htp k n w hrk hvn hw
  have hcoef' : dh n (pivotCoeff Bp Bm Cp Cm s t w k) = 0 := hcoef
  rcases hj.eq_or_lt with rfl | hjk
  · have hmn : m = n := PNat.eq (by omega)
    subst hmn
    have e : dh m (insG hh r Bp Bm Cp Cm s t k) = pivotCoeff Bp Bm Cp Cm s t w k :=
      rowk_coeff d hs0 hs hsp ht0 ht htp k hk m w hn hw hvs h0t hB hC'
    rw [map_sub, (dh m).leibniz, hcoef', e, dh_hh]
    simp

  · have hmk : r * (k : ℤ) + v < m := by
      have : (k : ℤ) < j := by exact_mod_cast hjk
      have h1 : r * ((k : ℤ) + 1) ≤ r * j := mul_le_mul_of_nonneg_left (by omega) hr0.le
      nlinarith
    have hcm1 : (r : ℤ) ≤ m := by
      have h1 : r * 1 ≤ r * (j : ℤ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast (by omega : 1 ≤ j)) hr0.le
      have := d.hv0; omega
    have hcm := dh_rowk_coeff_zero d hs0 hs hsp ht0 ht htp k m w hcm1 (by have := d.hv; omega) hw
    have hcm' : dh m (pivotCoeff Bp Bm Cp Cm s t w k) = 0 := hcm
    rw [map_sub, (dh m).leibniz, hcm', dh_insG_zero d hs0 hs hsp ht0 ht htp k m hmk, dh_hh]
    have : ¬ ((n : ℤ) = m) := by omega
    simp [this]

end tri

section triOrd

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- **Triangularity at an ordinary finer** (`G_k = a_k z_k + 𝓡_k`, `z_j = h_{rj+v}`): the remainder
`G_k - a_k z_k` is annihilated by `∂_{z_j}` for every `j ≥ k`. -/
theorem pivot_remainder_zero_ord (k : ℕ) (hk : 1 ≤ k) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * k + μ.width) (j : ℕ) (hj : k ≤ j) (m : ℕ+)
    (hm : (m : ℤ) = μ.period * j + μ.width) :
    dh m (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t k -
      pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW) k *
        hh n) = 0 := by
  obtain ⟨hv1, h01⟩ := pivot_ord_ends hl hc hph hW
  exact pivot_remainder_zero (ordinaryNativeData hl hc hph hW) (eHyps hl hc hph hW).1
    (eHyps hl hc hph hW).2.1 (eHyps hl hc hph hW).2.2.1 (eHyps hl hc hph hW).2.2.2.1
    (eHyps hl hc hph hW).2.2.2.2.1 (eHyps hl hc hph hW).2.2.2.2.2 k hk (ordWidth hl hc hph hW)
    rfl hv1 h01 (eHB hl hc hph hW) (eHC hl hc hph hW) n hn j hj m hm

/-- **Affineness at an ordinary finer**: `∂²_{z_k} G_k = 0`. -/
theorem pivot_affine_ord (k : ℕ) (hk : 1 ≤ k) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * k + μ.width) :
    dh n (dh n (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t k)) = 0 := by
  obtain ⟨hv1, h01⟩ := pivot_ord_ends hl hc hph hW
  exact pivot_affine (ordinaryNativeData hl hc hph hW) (eHyps hl hc hph hW).1
    (eHyps hl hc hph hW).2.1 (eHyps hl hc hph hW).2.2.1 (eHyps hl hc hph hW).2.2.2.1
    (eHyps hl hc hph hW).2.2.2.2.1 (eHyps hl hc hph hW).2.2.2.2.2 k hk (ordWidth hl hc hph hW)
    rfl hv1 h01 (eHB hl hc hph hW) (eHC hl hc hph hW) n hn

end triOrd

end SkewRibbonRecognition
