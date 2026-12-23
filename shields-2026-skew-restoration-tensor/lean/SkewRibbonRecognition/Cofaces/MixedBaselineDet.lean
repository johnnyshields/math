-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.JtThresholdDet

/-!
# The square baseline of the mixed two-copy chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`, `ph:two-copy-equation`
(`ph:mixed-baseline-det`): the square baseline `B_s` of `Z = Row₂ ∘_μ J` has the rows
`X_Z = ⊔_{ℓ=0..2}(ℓ r + R₀) ⊔ ⊔_{ℓ=0..1}(ℓ r + R₁)` and the columns
`⊔_{ℓ=0..2}(ℓ r + C₀) ⊔ ⊔_{ℓ=0..1}(ℓ r + C₁)`, where `R₀ = X_W`, `C₀ = C₊ ∪ {s}` are the mark
blocks (below `r`, with `R₁ = B₋`, `C₁ = C₋` above the marks) and each copy occupies the window
`[ℓ r, (ℓ + 1) r)`.  Its determinant is block triangular with diagonal blocks the three mark
blocks `Â = det JT(R₀, C₀)` and the two private blocks `C_priv = det JT(R₁, C₁)`:
`det B_s = Â³ C_priv²` (`det_baseline`).

* `det_jt_shift`: translation invariance of the set-level Jacobi–Trudi determinant.
* `det_split`: a union of two windows factors.
* `det_baseline`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

variable {K : Type*} [Field K]

theorem decEnum_congr {S S' : Finset ℤ} {m : ℕ} (hS : S.card = m) (hS' : S'.card = m) (h : S = S') :
    decEnum S hS = decEnum S' hS' := by subst h; rfl

/-- **Translation invariance**: shifting rows and columns by `c` does not change the
determinant. -/
theorem det_jt_shift (h : ℤ → K) (S T : Finset ℤ) {m : ℕ} (hS : S.card = m) (hT : T.card = m)
    (c : ℤ) :
    (jtG h (decEnum (S.image (c + ·)) (by rw [Finset.card_image_of_injective _ (add_right_injective c), hS]))
      (decEnum (T.image (c + ·)) (by rw [Finset.card_image_of_injective _ (add_right_injective c), hT]))).det =
      (jtG h (decEnum S hS) (decEnum T hT)).det := by
  have e : ∀ (U : Finset ℤ) (hU : U.card = m),
      decEnum (U.image (c + ·)) (by rw [Finset.card_image_of_injective _ (add_right_injective c), hU]) =
        fun i => c + decEnum U hU i := by
    intro U hU
    symm
    refine (decEnum_eq_of_strictAnti _ _ _ (fun i j hij => ?_) (fun i => ?_))
    · have := decEnum_strictAnti U hU hij
      show c + decEnum U hU j < c + decEnum U hU i
      omega
    · exact Finset.mem_image.mpr ⟨_, decEnum_mem U hU i, rfl⟩
  rw [e S hS, e T hT]
  congr 1
  ext i j
  simp [jtG, add_sub_add_left_eq_sub]

/-- **Two windows factor**: if `P` lies at or above `θ` and `Q` below it, on rows and columns. -/
theorem det_split (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (P Q P' Q' : Finset ℤ) {a b : ℕ}
    (hP : P.card = a) (hQ : Q.card = b) (hP' : P'.card = a) (hQ' : Q'.card = b) (θ : ℤ)
    (hPθ : ∀ x ∈ P, θ ≤ x) (hQθ : ∀ x ∈ Q, x < θ) (hPθ' : ∀ x ∈ P', θ ≤ x)
    (hQθ' : ∀ x ∈ Q', x < θ) :
    (jtG h (decEnum (P ∪ Q) (by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' => by
          have := hPθ x hx; have := hQθ x hx'; omega), hP, hQ]))
      (decEnum (P' ∪ Q') (by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' => by
          have := hPθ' x hx; have := hQθ' x hx'; omega), hP', hQ']))).det =
      (jtG h (decEnum P hP) (decEnum P' hP')).det * (jtG h (decEnum Q hQ) (decEnum Q' hQ')).det := by
  classical
  have hfP : (P ∪ Q).filter (θ ≤ ·) = P := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, h2⟩
      · exact hx
      · have := hQθ x hx; omega
    · intro hx; exact ⟨Or.inl hx, hPθ x hx⟩
  have hfQ : (P ∪ Q).filter (fun x => ¬ θ ≤ x) = Q := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, h2⟩
      · have := hPθ x hx; omega
      · exact hx
    · intro hx; have := hQθ x hx; exact ⟨Or.inr hx, by omega⟩
  have hfP' : (P' ∪ Q').filter (θ ≤ ·) = P' := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, h2⟩
      · exact hx
      · have := hQθ' x hx; omega
    · intro hx; exact ⟨Or.inl hx, hPθ' x hx⟩
  have hfQ' : (P' ∪ Q').filter (fun x => ¬ θ ≤ x) = Q' := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, h2⟩
      · have := hPθ' x hx; omega
      · exact hx
    · intro hx; have := hQθ' x hx; exact ⟨Or.inr hx, by omega⟩
  have := det_jtG_threshold h hneg (P ∪ Q) (P' ∪ Q') (k := a + b) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' => by
        have := hPθ x hx; have := hQθ x hx'; omega), hP, hQ]) (by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx' => by
        have := hPθ' x hx; have := hQθ' x hx'; omega), hP', hQ']) θ a b rfl
    (by rw [hfP, hP]) (by rw [hfP', hP']) (by rw [hfQ, hQ]) (by rw [hfQ', hQ'])
  rw [this, decEnum_congr (by rw [hfP, hP]) hP hfP, decEnum_congr (by rw [hfP', hP']) hP' hfP',
    decEnum_congr (by rw [hfQ, hQ]) hQ hfQ, decEnum_congr (by rw [hfQ', hQ']) hQ' hfQ']

/-- **The determinant of the square baseline**: `det B_s = Â³ C_priv²`. -/
theorem det_baseline (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) (r w : ℤ) (R0 C0 R1 C1 : Finset ℤ)
    {a b : ℕ} (hR0 : R0.card = a) (hC0 : C0.card = a) (hR1 : R1.card = b) (hC1 : C1.card = b)
    (hw0 : 0 ≤ w) (hw : w < r) (hmR : ∀ x ∈ R0, 0 ≤ x ∧ x ≤ w) (hmC : ∀ x ∈ C0, 0 ≤ x ∧ x ≤ w)
    (hpR : ∀ x ∈ R1, w < x ∧ x < r) (hpC : ∀ x ∈ C1, w < x ∧ x < r)
    (hAc : (R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))).card = a + ((b + a) + (b + a)))
    (hBc : (C0.image (2 * r + ·) ∪ ((C1 ∪ C0).image (r + ·) ∪ (C1 ∪ C0))).card = a + ((b + a) + (b + a))) :
    (jtG h (decEnum (R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))) hAc)
      (decEnum (C0.image (2 * r + ·) ∪ ((C1 ∪ C0).image (r + ·) ∪ (C1 ∪ C0))) hBc)).det =
      (jtG h (decEnum R0 hR0) (decEnum C0 hC0)).det ^ 3 *
        (jtG h (decEnum R1 hR1) (decEnum C1 hC1)).det ^ 2 := by
  classical
  have hdisj0 : Disjoint R1 R0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpR x hx1).1; have := (hmR x hx0).2; omega
  have hdisjC0 : Disjoint C1 C0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpC x hx1).1; have := (hmC x hx0).2; omega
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
  have hQ' : (((C1 ∪ C0).image (r + ·)) ∪ (C1 ∪ C0)).card = (b + a) + (b + a) := by
    rw [Finset.card_union_of_disjoint hT10, hT1, hT0]
  have e1 := det_split h hneg (R0.image (2 * r + ·)) (((R1 ∪ R0).image (r + ·)) ∪ (R1 ∪ R0))
    (C0.image (2 * r + ·)) (((C1 ∪ C0).image (r + ·)) ∪ (C1 ∪ C0)) hP2 hQ hP2' hQ' (2 * r)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := (hmR y hy).1; omega)
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hx0 y hy; omega
      · have := hx0 x hx; omega)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := (hmC y hy).1; omega)
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hy0 y hy; omega
      · have := hy0 x hx; omega)
  have e2 := det_split h hneg ((R1 ∪ R0).image (r + ·)) (R1 ∪ R0) ((C1 ∪ C0).image (r + ·)) (C1 ∪ C0)
    hS1 hS0 hT1 hT0 r
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hx0 y hy; omega)
    (fun x hx => (hx0 x hx).2)
    (fun x hx => by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; have := hy0 y hy; omega)
    (fun x hx => (hy0 x hx).2)
  have e3 := det_split h hneg R1 R0 C1 C0 hR1 hR0 hC1 hC0 (w + 1)
    (fun x hx => by have := (hpR x hx).1; omega) (fun x hx => by have := (hmR x hx).2; omega)
    (fun x hx => by have := (hpC x hx).1; omega) (fun x hx => by have := (hmC x hx).2; omega)
  have e4 := det_jt_shift h (R1 ∪ R0) (C1 ∪ C0) hS0 hT0 r
  have e5 := det_jt_shift h R0 C0 hR0 hC0 (2 * r)
  rw [e1, e2, e4, e5, e3]
  ring

/-- The size of a baseline set: `a + 2 (b + a)`. -/
theorem card_baseline_set (r w : ℤ) (R0 R1 : Finset ℤ) {a b : ℕ} (hR0 : R0.card = a)
    (hR1 : R1.card = b) (hw0 : 0 ≤ w) (hw : w < r) (hmR : ∀ x ∈ R0, 0 ≤ x ∧ x ≤ w)
    (hpR : ∀ x ∈ R1, w < x ∧ x < r) :
    (R0.image (2 * r + ·) ∪ ((R1 ∪ R0).image (r + ·) ∪ (R1 ∪ R0))).card =
      a + ((b + a) + (b + a)) := by
  classical
  have hdisj0 : Disjoint R1 R0 := Finset.disjoint_left.mpr fun x hx1 hx0 => by
    have := (hpR x hx1).1; have := (hmR x hx0).2; omega
  have hS0 : (R1 ∪ R0).card = b + a := by rw [Finset.card_union_of_disjoint hdisj0, hR1, hR0]
  have inj : ∀ c : ℤ, Function.Injective (c + · : ℤ → ℤ) := fun c => add_right_injective c
  have hx0 : ∀ x ∈ R1 ∪ R0, 0 ≤ x ∧ x < r := fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hpR x hx; omega
    · have := hmR x hx; omega
  have hS10 : Disjoint ((R1 ∪ R0).image (r + ·)) (R1 ∪ R0) := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := hx0 y hy; have := hx0 _ hx'; omega
  have hQ : (((R1 ∪ R0).image (r + ·)) ∪ (R1 ∪ R0)).card = (b + a) + (b + a) := by
    rw [Finset.card_union_of_disjoint hS10, Finset.card_image_of_injective _ (inj r), hS0]
  have hdisj : Disjoint (R0.image (2 * r + ·)) (((R1 ∪ R0).image (r + ·)) ∪ (R1 ∪ R0)) :=
    Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have := (hmR y hy).1
      rcases Finset.mem_union.mp hx' with h | h
      · obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp h
        have := hx0 z hz; omega
      · have := hx0 _ h; omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (inj _), hR0, hQ]

end SkewRibbonRecognition
