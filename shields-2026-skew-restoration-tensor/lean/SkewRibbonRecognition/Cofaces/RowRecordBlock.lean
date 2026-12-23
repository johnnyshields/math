-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordOrdinary
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# The native block of an ordinary finer is invertible

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:source-chart`): the constant block
`D₀ = JT(B₀, C₀)` of the fixed block, with `B₀ = X_J ∩ (0, r)` and `C₀ = (Y_J ∩ [0, r)) \ {t}`
listed in any order, has a nonzero determinant over the fraction field of `Λ`.

The threshold counts `#{C₀ ≥ θ} ≤ #{B₀ ≥ θ}` come from the heights `h_J ≥ 1` and `h_J(r - 1) = 1`
(`ordWords`): `#(Y ∩ [θ, r)) - #(X ∩ [θ, r)) = 1 - h_J(θ - 1) ≤ 0` for `θ ≥ 1`, and `= 1` at
`θ = 0`, so the two lists have equal size and interlace.

* `ordinary_threshold_counts`: the counts.
* `ordinary_blockZero_det_ne_zero`: `det D₀ ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {μ : MarkedInner} {s t : ℤ}

section Block

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

/-- The threshold counts of the native rows and columns. -/
theorem ordinary_threshold_counts (θ : ℤ) (hθ : 0 ≤ θ) (hθr : θ ≤ μ.period) :
    ((((betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period).card : ℤ) -
      (((betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period).card : ℤ)) =
      if θ = 0 then 1 else 1 - hwd μ.E (θ - 1) := by
  have hJ := (show μ.IsLegalNonempty from ⟨hμ, hW⟩).isConnectedSkew_E
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, hh1,
    hh2, hhpos⟩ := ordWords hμ hW hca hph
  have hspan : ((span μ.E : ℕ) : ℤ) = μ.period + μ.width := hsp
  have hXb : ∀ i ∈ Finset.Icc θ (μ.period - 1),
      Xw μ.E i = if i ∈ betaX μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaX_iff_Xw hJ i
    rw [hspan] at hmem
    rcases Xw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]
      have hi1 : 1 ≤ i := by
        by_contra hc
        have : i = 0 := by omega
        rw [this, Xw_zero] at h; omega
      exact (if_pos (hmem.2 ⟨hi1, by omega, h⟩)).symm
  have hYb : ∀ i ∈ Finset.Icc θ (μ.period - 1),
      Yw μ.E i = if i ∈ betaY μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaY_iff_Yw hJ i
    rw [hspan] at hmem
    rcases Yw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]; exact (if_pos (hmem.2 ⟨by omega, by omega, h⟩)).symm
  have e1 : (Finset.Icc θ (μ.period - 1)).filter (· ∈ betaX μ.E) =
      (betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, a, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨a, by omega⟩, c⟩
  have e2 : (Finset.Icc θ (μ.period - 1)).filter (· ∈ betaY μ.E) =
      (betaY μ.E).filter fun x => θ ≤ x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, a, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨a, by omega⟩, c⟩
  have hsum : ∑ i ∈ Finset.Icc θ (μ.period - 1), (Yw μ.E i - Xw μ.E i) =
      ((((betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period).card : ℤ) -
        (((betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period).card : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hXb, Finset.sum_congr rfl hYb,
      Finset.sum_boole, Finset.sum_boole, e1, e2]
  rw [← hsum]
  by_cases h0 : θ = 0
  · subst h0
    rw [if_pos rfl]
    have : hwd μ.E (μ.period - 1) = ∑ i ∈ Finset.Icc 0 (μ.period - 1), (Yw μ.E i - Xw μ.E i) := rfl
    linarith
  · rw [if_neg h0]
    have := hwd_sub μ.E (k₁ := θ - 1) (k₂ := μ.period - 1) (by omega) (by omega)
    rw [show θ - 1 + 1 = θ by ring, hh2] at this
    linarith

/-- **The constant block `D₀` of an ordinary finer is invertible**, for any listing of the native
rows `X ∩ (0, r)` and the native columns `(Y ∩ [0, r)) \ {t}`. -/
theorem ordinary_blockZero_det_ne_zero {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t) :
    (blockZero hF B₀ C₀).det ≠ 0 := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhpos⟩ := ordWords hμ hW hca hph
  set R : Finset ℤ := Finset.univ.image B₀ with hRdef
  set C : Finset ℤ := Finset.univ.image C₀ with hCdef
  have hRc : R.card = k := by rw [hRdef, Finset.card_image_of_injective _ hBi]; simp
  have hCc : C.card = k := by rw [hCdef, Finset.card_image_of_injective _ hCi]; simp
  have hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card := by
    intro θ
    by_cases h0 : θ ≤ 0
    · have hC' : C.filter (θ ≤ ·) = C := Finset.filter_true_of_mem fun y hy => by
        have := ((hC y).1 hy).2.1; omega
      have hR' : R.filter (θ ≤ ·) = R := Finset.filter_true_of_mem fun y hy => by
        have := ((hB y).1 hy).2.1; omega
      rw [hC', hR', hRc, hCc]
    · push Not at h0
      by_cases hθr : μ.period ≤ θ
      · have : C.filter (θ ≤ ·) = ∅ := Finset.filter_false_of_mem fun y hy => by
          have := ((hC y).1 hy).2.2.1; omega
        rw [this]; exact Nat.zero_le _
      · push Not at hθr
        have hcnt := ordinary_threshold_counts hμ hW hca hph θ h0.le hθr.le
        rw [if_neg (by omega)] at hcnt
        have hpos := hhpos (θ - 1) (by omega) (by omega)
        have h1 : C.filter (θ ≤ ·) ⊆ (betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period := by
          intro y hy
          obtain ⟨hyC, hθy⟩ := Finset.mem_filter.1 hy
          obtain ⟨hyY, -, hyr, -⟩ := (hC y).1 hyC
          exact Finset.mem_filter.2 ⟨hyY, hθy, hyr⟩
        have h2 : (R.filter (θ ≤ ·)) = (betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hx, hθx⟩
            obtain ⟨hxX, -, hxr⟩ := (hB x).1 hx
            exact ⟨hxX, hθx, hxr⟩
          · rintro ⟨hxX, hθx, hxr⟩
            exact ⟨(hB x).2 ⟨hxX, by omega, hxr⟩, hθx⟩
        rw [h2]
        have := Finset.card_le_card h1
        have : (((betaY μ.E).filter fun y => θ ≤ y ∧ y < μ.period).card : ℤ) ≤
            (((betaX μ.E).filter fun x => θ ≤ x ∧ x < μ.period).card : ℤ) := by linarith
        exact le_trans (Finset.card_le_card h1) (by exact_mod_cast this)
  set ξ := decEnum R hRc with hξ
  set ζ := decEnum C hCc with hζ
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count hRc hCc hcount
  have hdet := det_jtF_ne_zero (decEnum_strictAnti R hRc) (decEnum_strictAnti C hCc) hle
  obtain ⟨e, he⟩ := exists_equiv_of_values B₀ ξ hBi (decEnum_strictAnti R hRc).injective
    fun v => ⟨fun ⟨x, hx⟩ => exists_decEnum R hRc (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      fun ⟨i, hi⟩ => by
        have : decEnum R hRc i ∈ Finset.univ.image B₀ := decEnum_mem R hRc i
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
        exact ⟨x, hx.trans hi⟩⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_values C₀ ζ hCi (decEnum_strictAnti C hCc).injective
    fun v => ⟨fun ⟨x, hx⟩ => exists_decEnum C hCc (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      fun ⟨i, hi⟩ => by
        have : decEnum C hCc i ∈ Finset.univ.image C₀ := decEnum_mem C hCc i
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 this
        exact ⟨x, hx.trans hi⟩⟩
  have hM : blockZero hF B₀ C₀ = ((jtF ξ ζ).submatrix (f.symm.trans e) id).submatrix f f := by
    ext b c
    simp only [blockZero, jtF, SkewGluing.jtMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, id, he, hf, hF]
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  exact mul_ne_zero (by simp) hdet

/-- **The first-order left record of an ordinary finer at a private row is `-cf_b / cf_{r+s}`**, with
`cf` the left coframe of `J`.  The listings `B₀`, `C₀` of the native rows and columns are arbitrary. -/
theorem leftRecord_private_ordinary {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (b : Fin k) (hb : (μ.width : ℤ) < B₀ b) :
    PowerSeries.coeff 1 (leftRecord hF μ.period.toNat s B₀ C₀ b) =
      -cfF (cellProfile μ.E).2 (B₀ b) / cfF (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hcol := ordinary_col_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hsW : s ∈ ordMarkRows μ s := mem_ordMarkRows.2 (Or.inl rfl)
  have hcard : Fintype.card {b : Fin k // (μ.width : ℤ) < B₀ b} =
      Fintype.card {c : Fin k // (μ.width : ℤ) < C₀ c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun b : Fin k => (μ.width : ℤ) < B₀ b).card =
        ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hBi]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨hx, -, hr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
        exact ⟨hx, hb', hr⟩
      · rintro ⟨hx, hv, hr⟩
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, by omega, hr⟩)
        exact ⟨b', hv, rfl⟩
    have h2 : (Finset.univ.filter fun c : Fin k => (μ.width : ℤ) < C₀ c).card =
        ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hCi]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨hy, -, hr, -⟩ := (hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        exact ⟨hy, hc', hr⟩
      · rintro ⟨hy, hv, hr⟩
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1
          ((hC y).2 ⟨hy, by omega, hr, by omega⟩)
        exact ⟨c', hv, rfl⟩
    rw [h1, h2]
    exact ordinary_private_count hμ hW hca hph
  have h0 := ordinary_blockZero_det_ne_zero hμ hW hca hph B₀ C₀ hBi hCi hB hC
  have hcf0 : cfF (cellProfile μ.E).2 (μ.period + s) ≠ 0 :=
    cfF_ne_zero _ (hWX s hsW)
  have key := leftRecord_private_of_flags hF (fun n hn => hF_neg hn) μ.period.toNat s t μ.width (by omega) hsv
    (by omega) (by omega) (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXr) (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 hcard (cfF (cellProfile μ.E).2) ?_ (by rw [hrz]; exact hcf0) b hb
  · rw [hrz] at key; exact key
  · intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfF_relation _ k''

end Block

end SkewRibbonRecognition
