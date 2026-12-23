-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedSetSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedSetSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedSetSystem.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLowBlock

/-!
# Jacobi-Trudi systems of the coherent letters indexed by finite sets

Formalizes the linear algebra behind `shields-2026-skew-ribbon-recognition.tex`, `ph:zero-matrix`:
a square interlaced system `∑_{y ∈ C} f_y h_{x - y} = rhs_x`, `x ∈ R`, in the coherent letters
`cohH` has a unique solution, which lies in a subfield containing the letters and the right-hand
side, and which is affine in a right-hand side parameter.

* `set_kernel`: the homogeneous system has only the zero solution.
* `set_system_affine`: a solution of a system with right-hand side `a + z b` is
  `α + z β` with `α`, `β` in the subfield and `β` solving the system with right-hand side `b`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap
open scoped Matrix

section Exists

variable {K : Type*} [Field K]

/-- A system over a subfield with nonzero determinant has a solution in the subfield. -/
theorem exists_sol_mem (F : Subfield K) {k : ℕ} (A : Matrix (Fin k) (Fin k) K)
    (hA : ∀ i j, A i j ∈ F) (hdet : A.det ≠ 0) (a : Fin k → K) (ha : ∀ i, a i ∈ F) :
    ∃ x : Fin k → K, (∀ i, x i ∈ F) ∧ A *ᵥ x = a := by
  classical
  set A' : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => ⟨A i j, hA i j⟩
  set a' : Fin k → F := fun i => ⟨a i, ha i⟩
  have hmap : A'.map F.subtype = A := by ext i j; simp [A']
  have hdet' : A'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hmap]
    have := RingHom.map_det F.subtype A'
    simpa [h0] using this.symm
  have h1 : A' *ᵥ (A'⁻¹ *ᵥ a') = a' := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec]
  refine ⟨fun i => ((A'⁻¹ *ᵥ a') i : K), fun i => ((A'⁻¹ *ᵥ a') i).2, ?_⟩
  ext i
  have := congrArg F.subtype (congrFun h1 i)
  simpa [Matrix.mulVec, dotProduct, A', a'] using this

end Exists

section Sets

variable (R C : Finset ℤ) (hcard : C.card = R.card)
  (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card)
include hcard hcount

/-- **The homogeneous interlaced system has only the zero solution.** -/
theorem set_kernel (f : ℤ → CohField)
    (h : ∀ x ∈ R, ∑ y ∈ C, f y * cohH (x - y) = 0) : ∀ y ∈ C, f y = 0 := by
  classical
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = decEnum R rfl := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = decEnum C hcard := ⟨_, rfl⟩
  have hξ : StrictAnti ξ := hξdef ▸ decEnum_strictAnti R rfl
  have hζ : StrictAnti ζ := hζdef ▸ decEnum_strictAnti C hcard
  have hle : ∀ i, ζ i ≤ ξ i := hξdef ▸ hζdef ▸ decEnum_le_of_count rfl hcard hcount
  have hdet := coh_jtK_det_ne_zero hξ hζ hle
  have hξm : ∀ i, ξ i ∈ R := fun i => hξdef ▸ decEnum_mem R rfl i
  have hsumζ : ∀ F : ℤ → CohField, ∑ j, F (ζ j) = ∑ y ∈ C, F y := fun F =>
    hζdef ▸ sum_decEnum C hcard F
  have hz : jtK cohH ξ ζ *ᵥ (fun j => f (ζ j)) = 0 := by
    ext i
    have := h (ξ i) (hξm i)
    rw [← hsumζ] at this
    simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz
  intro y hy
  obtain ⟨j, hj⟩ : ∃ j, ζ j = y := hζdef ▸ exists_decEnum C hcard hy
  have := congrFun h0 j
  simpa [hj] using this

/-- **Solutions of interlaced systems are affine in a right-hand side parameter.** -/
theorem set_system_affine (F : Subfield CohField)
    (hF : ∀ x ∈ R, ∀ y ∈ C, cohH (x - y) ∈ F) (f a b : ℤ → CohField) (z : CohField)
    (ha : ∀ x ∈ R, a x ∈ F) (hb : ∀ x ∈ R, b x ∈ F)
    (h : ∀ x ∈ R, ∑ y ∈ C, f y * cohH (x - y) = a x + z * b x) :
    ∃ α β : ℤ → CohField, (∀ y ∈ C, α y ∈ F ∧ β y ∈ F) ∧
      (∀ x ∈ R, ∑ y ∈ C, β y * cohH (x - y) = b x) ∧ ∀ y ∈ C, f y = α y + z * β y := by
  classical
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = decEnum R rfl := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = decEnum C hcard := ⟨_, rfl⟩
  have hξ : StrictAnti ξ := hξdef ▸ decEnum_strictAnti R rfl
  have hζ : StrictAnti ζ := hζdef ▸ decEnum_strictAnti C hcard
  have hle : ∀ i, ζ i ≤ ξ i := hξdef ▸ hζdef ▸ decEnum_le_of_count rfl hcard hcount
  have hdet := coh_jtK_det_ne_zero hξ hζ hle
  have hξm : ∀ i, ξ i ∈ R := fun i => hξdef ▸ decEnum_mem R rfl i
  have hζm : ∀ j, ζ j ∈ C := fun j => hζdef ▸ decEnum_mem C hcard j
  have hsumζ : ∀ F : ℤ → CohField, ∑ j, F (ζ j) = ∑ y ∈ C, F y := fun F =>
    hζdef ▸ sum_decEnum C hcard F
  obtain ⟨xa, hxaF, hxa⟩ := exists_sol_mem F (jtK cohH ξ ζ)
    (fun i j => hF _ (hξm i) _ (hζm j)) hdet (fun i => a (ξ i)) (fun i => ha _ (hξm i))
  obtain ⟨xb, hxbF, hxb⟩ := exists_sol_mem F (jtK cohH ξ ζ)
    (fun i j => hF _ (hξm i) _ (hζm j)) hdet (fun i => b (ξ i)) (fun i => hb _ (hξm i))
  have hw : (fun j => f (ζ j)) = fun j => xa j + z * xb j := by
    have e : jtK cohH ξ ζ *ᵥ (fun j => f (ζ j)) = jtK cohH ξ ζ *ᵥ (fun j => xa j + z * xb j) := by
      ext i
      have h1 := h (ξ i) (hξm i)
      rw [← hsumζ] at h1
      have h2 := congrFun hxa i
      have h3 := congrFun hxb i
      simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply] at h2 h3 ⊢
      simp only [mul_add, Finset.sum_add_distrib]
      have : ∑ j, cohH (ξ i - ζ j) * (z * xb j) = z * ∑ j, cohH (ξ i - ζ j) * xb j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, h2, h3, ← h1]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet (v := (fun j => f (ζ j)) -
      fun j => xa j + z * xb j) (by rw [Matrix.mulVec_sub, e, sub_self])
    funext j
    have := congrFun this j
    simpa [sub_eq_zero] using this
  -- extend from the listing to the set
  set α : ℤ → CohField := fun y => if hy : ∃ j, ζ j = y then xa hy.choose else 0
  set β : ℤ → CohField := fun y => if hy : ∃ j, ζ j = y then xb hy.choose else 0
  have hα : ∀ j, α (ζ j) = xa j := fun j => by
    have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
    simp only [α, dite_eq_left hex]
    rw [hζ.injective hex.choose_spec]
  have hβ : ∀ j, β (ζ j) = xb j := fun j => by
    have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
    simp only [β, dite_eq_left hex]
    rw [hζ.injective hex.choose_spec]
  have hex : ∀ y ∈ C, ∃ j, ζ j = y := fun y hy => hζdef ▸ exists_decEnum C hcard hy
  refine ⟨α, β, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨j, rfl⟩ := hex y hy
    rw [hα, hβ]; exact ⟨hxaF j, hxbF j⟩
  · have hxm : x ∈ Finset.univ.image ξ := by
      obtain ⟨i, hi⟩ : ∃ i, ξ i = x := hξdef ▸ exists_decEnum R rfl hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxm
    rw [← hsumζ]
    have h3 := congrFun hxb i
    simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply] at h3
    simp only [hβ]
    rw [← h3]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · obtain ⟨j, rfl⟩ := hex y hy
    rw [hα, hβ]
    exact congrFun hw j

end Sets

end SkewRibbonRecognition
