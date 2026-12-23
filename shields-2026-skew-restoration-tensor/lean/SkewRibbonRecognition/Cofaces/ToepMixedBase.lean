-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedBase.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedBase.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedBase.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts
import SkewRibbonRecognition.Cofaces.ToepMixedSolve

/-!
# The baseline with the bottom mark columns replaced

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the determinant of the
baseline when the bottom copy of the mark columns `C₀` is replaced by `C₀'`: it is
`Â(C₀)² Â(C₀') C_priv²`.

* `det_baseline_bot`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {K : Type*} [Field K]

/-- **The determinant of the square baseline**: `det B_s = Â³ C_priv²`. -/
theorem det_baseline_bot (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r w : ℤ) (R0 C0 C0' R1 C1 : Finset ℤ)
    {a b : ℕ} (hR0 : R0.card = a) (hC0 : C0.card = a) (hC0' : C0'.card = a) (hR1 : R1.card = b) (hC1 : C1.card = b)
    (hw0 : 0 ≤ w) (hw : w < r) (hmR : ∀ x ∈ R0, 0 ≤ x ∧ x ≤ w) (hmC : ∀ x ∈ C0, 0 ≤ x ∧ x ≤ w) (hmC' : ∀ x ∈ C0', 0 ≤ x ∧ x ≤ w)
    (hpR : ∀ x ∈ R1, w < x ∧ x < r) (hpC : ∀ x ∈ C1, w < x ∧ x < r)
    (hAc : (R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))).card = a + ((b + a) + (b + a)))
    (hBc : (C0.image (2 * r + ·) ∪ ((C1 ∪ C0).image (r + ·) ∪ (C1 ∪ C0'))).card = a + ((b + a) + (b + a))) :
    (jtG h (decEnum (R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))) hAc)
      (decEnum (C0.image (2 * r + ·) ∪ ((C1 ∪ C0).image (r + ·) ∪ (C1 ∪ C0'))) hBc)).det =
      (jtG h (decEnum R0 hR0) (decEnum C0 hC0)).det ^ 2 *
        (jtG h (decEnum R0 hR0) (decEnum C0' hC0')).det *
        (jtG h (decEnum R1 hR1) (decEnum C1 hC1)).det ^ 2 := by
  classical
  have hdisj0 : Disjoint R1 R0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpR x hx1).1; have := (hmR x hx0).2; omega
  have hdisjC0 : Disjoint C1 C0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpC x hx1).1; have := (hmC x hx0).2; omega
  have hdisjC0' : Disjoint C1 C0' := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpC x hx1).1; have := (hmC' x hx0).2; omega
  have hT0' : (C1 ∪ C0').card = b + a := by rw [Finset.card_union_of_disjoint hdisjC0', hC1, hC0']
  have hy0' : ∀ x ∈ C1 ∪ C0', 0 ≤ x ∧ x < r := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hpC x hx; omega
    · have := hmC' x hx; omega
  have hS0 : (R1 ∪ R0).card = b + a := by rw [Finset.card_union_of_disjoint hdisj0, hR1, hR0]
  have hT0 : (C1 ∪ C0).card = b + a := by rw [Finset.card_union_of_disjoint hdisjC0, hC1, hC0]
  have inj : ∀ c : ℤ, Function.Injective (c + · : ℤ → ℤ) := fun c => add_right_injective c
  have hS1 : ((R1 ∪ R0).image (r + ·)).card = b + a := by
    rw [Finset.card_image_of_injective _ (inj r), hS0]
  have hT1 : ((C1 ∪ C0).image (r + ·)).card = b + a := by
    rw [Finset.card_image_of_injective _ (inj r), hT0]
  have hP2 : (R0.image (2 * r + ·)).card = a := by
    rw [Finset.card_image_of_injective _ (inj _), hR0]
  have hP2' : (C0.image (2 * r + ·)).card = a := by
    rw [Finset.card_image_of_injective _ (inj _), hC0]
  have hx0 : ∀ x ∈ R1 ∪ R0, 0 ≤ x ∧ x < r := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hpR x hx; omega
    · have := hmR x hx; omega
  have hy0 : ∀ x ∈ C1 ∪ C0, 0 ≤ x ∧ x < r := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hpC x hx; omega
    · have := hmC x hx; omega
  have hS10 : Disjoint ((R1 ∪ R0).image (r + ·)) (R1 ∪ R0) := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hx0 y hy; have := hx0 _ hx'; omega
  have hT10 : Disjoint ((C1 ∪ C0).image (r + ·)) (C1 ∪ C0) := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hy0 y hy; have := hy0 _ hx'; omega
  have hQ : (((R1 ∪ R0).image (r + ·)) ∪ (R1 ∪ R0)).card = (b + a) + (b + a) := by
    rw [Finset.card_union_of_disjoint hS10, hS1, hS0]
  have hT10' : Disjoint ((C1 ∪ C0).image (r + ·)) (C1 ∪ C0') := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hy0 y hy; have := hy0' _ hx'; omega
  have hQ' : (((C1 ∪ C0).image (r + ·)) ∪ (C1 ∪ C0')).card = (b + a) + (b + a) := by
    rw [Finset.card_union_of_disjoint hT10', hT1, hT0']
  have e1 := det_split h hneg (R0.image (2 * r + ·)) (((R1 ∪ R0).image (r + ·)) ∪ (R1 ∪ R0))
    (C0.image (2 * r + ·)) (((C1 ∪ C0).image (r + ·)) ∪ (C1 ∪ C0')) hP2 hQ hP2' hQ' (2 * r)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := (hmR y hy).1; omega)
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hx0 y hy; omega
      · have := hx0 x hx; omega)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := (hmC y hy).1; omega)
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hy0 y hy; omega
      · have := hy0' x hx; omega)
  have e2 := det_split h hneg ((R1 ∪ R0).image (r + ·)) (R1 ∪ R0) ((C1 ∪ C0).image (r + ·)) (C1 ∪ C0')
    hS1 hS0 hT1 hT0' r
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hx0 y hy; omega)
    (fun x hx => (hx0 x hx).2)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hy0 y hy; omega)
    (fun x hx => (hy0' x hx).2)
  have e3' := det_split h hneg R1 R0 C1 C0' hR1 hR0 hC1 hC0' (w + 1)
    (fun x hx => by have := (hpR x hx).1; omega) (fun x hx => by have := (hmR x hx).2; omega)
    (fun x hx => by have := (hpC x hx).1; omega) (fun x hx => by have := (hmC' x hx).2; omega)
  have e3 := det_split h hneg R1 R0 C1 C0 hR1 hR0 hC1 hC0 (w + 1)
    (fun x hx => by have := (hpR x hx).1; omega) (fun x hx => by have := (hmR x hx).2; omega)
    (fun x hx => by have := (hpC x hx).1; omega) (fun x hx => by have := (hmC x hx).2; omega)
  have e4 := det_jt_shift h (R1 ∪ R0) (C1 ∪ C0) hS0 hT0 r
  have e5 := det_jt_shift h R0 C0 hR0 hC0 (2 * r)
  rw [e1, e2, e4, e5, e3, e3']
  ring


end SkewRibbonRecognition
