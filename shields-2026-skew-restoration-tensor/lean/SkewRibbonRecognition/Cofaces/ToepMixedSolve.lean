-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedSolve.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpFixedAbs
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# An abstract fixed-word solution over an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`: the fixed-word solve of
`fixed_solution_ord`, stated for an arbitrary row set `Rw` and a family of column sets `Cf n`
(the unknown columns when the denominator is normalized at `n`) satisfying the interlacing counts.
It is used for the extended system of the amplified chart, whose rows and columns reach degree
`2r + v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison
open scoped Matrix

section Ord

variable {K : Type*} [Field K] (hk : ℤ → K)

theorem fixed_solution_exist (Rw Ct : Finset ℤ) (n : ℤ)
    (hcard : Ct.card = Rw.card)
    (hdn : (jtK hk (decEnum Rw rfl) (decEnum Ct hcard)).det ≠ 0)
    :
    ∃ g : ℤ → K, (∀ y, y ∉ Ct → g y = 0) ∧
      (∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Ct, g y * hk (x - y) = 0) := by
  classical
  set ξ := decEnum Rw rfl with hξdef
  set ζ := decEnum (Ct) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti Rw rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (Ct) hcard
  have hdet := hdn
  have hR : ∀ y, y ∈ Rw ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ Ct := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → K), ∑ j, F (ζ j) = ∑ y ∈ Ct, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → K := fun i => hk (ξ i - n)
  set w := -((jtK hk ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtK hk ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → K, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ Ct → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Ct, g y * hk (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hk (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hk (ξ i - n) + ∑ j, w j * hk (ξ i - ζ j) = 0
    rw [show ∑ j, w j * hk (ξ i - ζ j) =
        ∑ j, hk (ξ i - ζ j) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  exact ⟨g, hg0, hrow⟩

theorem fixed_solution_det (Rw Ct C0 : Finset ℤ) {n : ℤ} (hn0 : n ≠ 0)
    (hcard : Ct.card = Rw.card) (hcard0 : C0.card = Rw.card)
    (hdn : (jtK hk (decEnum Rw rfl) (decEnum Ct hcard)).det ≠ 0)
    (hd0 : (jtK hk (decEnum Rw rfl) (decEnum C0 hcard0)).det ≠ 0)
    (hnC0 : n ∈ C0) (hcolsE : C0.erase n = Ct.erase 0) (hnCn : n ∉ Ct) :
    ∃ g : ℤ → K, (∀ y, y ∉ Ct → g y = 0) ∧
      (∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Ct, g y * hk (x - y) = 0) ∧ g 0 ≠ 0 := by
  classical
  set ξ := decEnum Rw rfl with hξdef
  set ζ := decEnum (Ct) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti Rw rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (Ct) hcard
  have hdet := hdn
  have hR : ∀ y, y ∈ Rw ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ Ct := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → K), ∑ j, F (ζ j) = ∑ y ∈ Ct, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → K := fun i => hk (ξ i - n)
  set w := -((jtK hk ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtK hk ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → K, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ Ct → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Ct, g y * hk (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hk (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hk (ξ i - n) + ∑ j, w j * hk (ξ i - ζ j) = 0
    rw [show ∑ j, w j * hk (ξ i - ζ j) =
        ∑ j, hk (ξ i - ζ j) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  refine ⟨g, hg0, hrow, fun hgz => ?_⟩
  -- the system normalized at `0`
  set ζ0 := decEnum (C0) hcard0
  have hζ0 : StrictAnti ζ0 := decEnum_strictAnti _ hcard0
  have hdet0 := hd0
  have hsum0 : ∀ (F : ℤ → K), ∑ j, F (ζ0 j) = ∑ y ∈ C0, F y :=
    fun F => sum_decEnum _ hcard0 F
  have hnC0' : n ∈ C0 := hnC0
  obtain ⟨j₀, hj₀⟩ : ∃ j, ζ0 j = n := exists_decEnum _ hcard0 hnC0'
  clear_value ζ0
  have hcols := hcolsE
  obtain ⟨W, hWn, hWo⟩ : ∃ W : ℤ → K, W n = 1 ∧ ∀ y, y ≠ n → W y = g y :=
    ⟨fun y => if y = n then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtK hk ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, hk (ξ i - ζ0 j) * W (ζ0 j) = 0
    rw [hsum0 (fun y => hk (ξ i - y) * W y),
      ← Finset.add_sum_erase _ _ hnC0', hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    have h0C : (0 : ℤ) ∈ Ct ∨ (0 : ℤ) ∉ Ct := em _
    have hsum : ∑ y ∈ Ct, g y * hk (ξ i - y) =
        ∑ y ∈ (Ct).erase 0, g y * hk (ξ i - y) := by
      rcases h0C with h0 | h0
      · rw [← Finset.add_sum_erase _ _ h0, hgz, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsum] at hrw
    have hW : ∀ y ∈ (Ct).erase 0,
        hk (ξ i - y) * W y = g y * hk (ξ i - y) :=
      fun y hy => by
        have hyn : y ≠ n := fun h => by subst h; exact hnCn (Finset.mem_of_mem_erase hy)
        rw [hWo y hyn]; ring
    rw [Finset.sum_congr rfl hW, hWn, mul_one]
    exact hrw
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hnull
  have h1 : W (ζ0 j₀) = 0 := congrFun hz j₀
  rw [hj₀, hWn] at h1
  exact one_ne_zero h1

end Ord

end SkewRibbonRecognition
