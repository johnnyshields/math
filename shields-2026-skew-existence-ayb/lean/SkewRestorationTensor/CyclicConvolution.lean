/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CyclicConvolution.lean (cited tensor)
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Convolution and negatively reflected lists

Formalizes the convolution step in `shields-2026-skew-restoration-tensor.tex`,
«Separation and propagation of shifts» (`sec:propagation`, `lem:propagation`).
The range of convolution by a negatively reflected list meets its kernel only at zero.
-/

open scoped BigOperators

namespace SkewRestorationTensor

variable {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]

/-- Convolution on a finite additive group. -/
def cyclicConvolution (β f : G → K) (y : G) : K :=
  ∑ x : G, β (y - x) * f x

/-- The transpose of convolution with respect to the ordinary dot product. -/
def transposeConvolution (β f : G → K) (x : G) : K :=
  ∑ y : G, β (y - x) * f y

/-- The ordinary finite dot product. -/
def finiteDot (f g : G → K) : K := ∑ x : G, f x * g x

/-- Negative reflection makes the transpose a negative translate of convolution. -/
theorem transpose_eq_negative_translate (β f : G → K) (a : G)
    (reflection : ∀ t, β (a - t) = -β t) (x : G) :
    transposeConvolution β f x = -cyclicConvolution β f (x + a) := by
  unfold transposeConvolution cyclicConvolution
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have h := reflection (y - x)
  have he : a - (y - x) = x + a - y := by abel
  rw [he] at h
  rw [h]
  ring

/-- Convolution and transpose convolution are adjoint for the finite dot product. -/
theorem convolution_adjoint (β f g : G → K) :
    finiteDot (cyclicConvolution β f) g = finiteDot f (transposeConvolution β g) := by
  classical
  unfold finiteDot cyclicConvolution transposeConvolution
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Every convolution is orthogonal to a vector annihilated by its transpose. -/
theorem convolution_orthogonal_of_transpose_zero (β f g : G → K)
    (h : transposeConvolution β g = 0) : finiteDot (cyclicConvolution β f) g = 0 := by
  rw [convolution_adjoint, h]
  simp [finiteDot]

/-- For a negatively reflected list, its convolution kernel is orthogonal to its range. -/
theorem convolution_range_kernel_orthogonal (β f g : G → K) (a : G)
    (reflection : ∀ t, β (a - t) = -β t)
    (h : cyclicConvolution β g = 0) : finiteDot (cyclicConvolution β f) g = 0 := by
  apply convolution_orthogonal_of_transpose_zero
  funext x
  rw [transpose_eq_negative_translate β g a reflection x]
  rw [h]
  simp

omit [AddCommGroup G] in
/-- Over a formally real field, the ordinary dot product is definite. -/
theorem finite_dot_self_eq_zero [IsFormallyReal K] (f : G → K)
    (h : finiteDot f f = 0) : f = 0 := by
  classical
  funext x
  have hsum : f x * f x + ∑ y ∈ Finset.univ.erase x, f y * f y = 0 := by
    calc
      _ = ∑ y : G, f y * f y :=
        Finset.add_sum_erase Finset.univ (fun y => f y * f y) (Finset.mem_univ x)
      _ = 0 := h
  have hs : f x * f x = 0 :=
    IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
      (IsSumSq.sum_mul_self _ _) hsum
  simpa using (mul_self_eq_zero.mp hs)

/-- The convolution range and kernel intersect only at zero. -/
theorem convolution_range_inter_kernel [IsFormallyReal K]
    (β f g : G → K) (a : G) (reflection : ∀ t, β (a - t) = -β t)
    (representation : g = cyclicConvolution β f)
    (kernel : cyclicConvolution β g = 0) : g = 0 := by
  apply finite_dot_self_eq_zero
  rw [representation] at kernel ⊢
  exact convolution_range_kernel_orthogonal β f (cyclicConvolution β f) a reflection kernel

/-- The span of all translates of a list. -/
def translateSpan (β : G → K) : Submodule K (G → K) :=
  Submodule.span K (Set.range fun z : G => fun y => β (y - z))

/-- Every translate is orthogonal to the convolution kernel. -/
theorem translate_orthogonal_of_convolution_zero (β g : G → K) (a z : G)
    (reflection : ∀ t, β (a - t) = -β t)
    (kernel : cyclicConvolution β g = 0) :
    finiteDot (fun y => β (y - z)) g = 0 := by
  have ht : transposeConvolution β g z = 0 := by
    rw [transpose_eq_negative_translate β g a reflection, kernel]
    simp
  exact ht

/-- Every vector in the translate span is orthogonal to the convolution kernel. -/
theorem translate_span_orthogonal (β f g : G → K) (a : G)
    (reflection : ∀ t, β (a - t) = -β t)
    (mem : f ∈ translateSpan β) (kernel : cyclicConvolution β g = 0) :
    finiteDot f g = 0 := by
  induction mem using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨z, rfl⟩ := hf
      exact translate_orthogonal_of_convolution_zero β g a z reflection kernel
  | zero => simp [finiteDot]
  | add f₁ f₂ _ _ h₁ h₂ =>
      simp only [finiteDot, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
      rw [h₁, h₂, add_zero]
  | smul c f _ hf =>
      simp only [finiteDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at *
      rw [hf, mul_zero]

/-- The translate span and convolution kernel intersect only in the zero vector. -/
theorem translate_span_inter_kernel [IsFormallyReal K] (β f : G → K) (a : G)
    (reflection : ∀ t, β (a - t) = -β t)
    (mem : f ∈ translateSpan β) (kernel : cyclicConvolution β f = 0) : f = 0 := by
  apply finite_dot_self_eq_zero
  exact translate_span_orthogonal β f f a reflection mem kernel

/-- Convolution commutes with negation. -/
theorem cyclic_convolution_neg (β f : G → K) :
    cyclicConvolution β (-f) = -cyclicConvolution β f := by
  funext y
  simp [cyclicConvolution, Finset.sum_neg_distrib]

/-- A translate-span term cannot be canceled by a convolution-kernel term
unless both are zero. -/
theorem span_plus_kernel_eq_zero [IsFormallyReal K] (β f g : G → K) (a : G)
    (reflection : ∀ t, β (a - t) = -β t)
    (mem : f ∈ translateSpan β) (kernel : cyclicConvolution β g = 0)
    (identity : f + g = 0) : f = 0 ∧ g = 0 := by
  have hf : f = -g := eq_neg_of_add_eq_zero_left identity
  have hkernel : cyclicConvolution β f = 0 := by
    rw [hf, cyclic_convolution_neg, kernel, neg_zero]
  have hzero := translate_span_inter_kernel β f a reflection mem hkernel
  exact ⟨hzero, by rw [hzero, zero_add] at identity; exact identity⟩

omit [Fintype G] in
/-- A scalar multiple of a difference of translates is in the translate span. -/
theorem scaled_translate_difference_mem (β : G → K) (c : K) (u v : G) :
    (fun y => c * (β (y - u) - β (y - v))) ∈ translateSpan β := by
  have hu : (fun y => β (y - u)) ∈ translateSpan β :=
    Submodule.subset_span ⟨u, rfl⟩
  have hv : (fun y => β (y - v)) ∈ translateSpan β :=
    Submodule.subset_span ⟨v, rfl⟩
  have he : (fun y => c * (β (y - u) - β (y - v))) =
      c • ((fun y => β (y - u)) - fun y => β (y - v)) := by
    funext y
    rfl
  rw [he]
  exact (translateSpan β).smul_mem c ((translateSpan β).sub_mem hu hv)

/-- The signed-induction join for the fresh difference of translates. -/
theorem scaled_translate_difference_cancel [IsFormallyReal K]
    (β g : G → K) (a u v : G) (c : K)
    (reflection : ∀ t, β (a - t) = -β t)
    (kernel : cyclicConvolution β g = 0)
    (identity : ∀ y, c * (β (y - u) - β (y - v)) + g y = 0) :
    (∀ y, c * (β (y - u) - β (y - v)) = 0) ∧ g = 0 := by
  have h := span_plus_kernel_eq_zero β
    (fun y => c * (β (y - u) - β (y - v))) g a reflection
    (scaled_translate_difference_mem β c u v) kernel (by funext y; exact identity y)
  exact ⟨fun y => congrFun h.1 y, h.2⟩

/-- Convolution commutes with translating the input. -/
theorem cyclic_convolution_translate (β f : G → K) (s : G) :
    cyclicConvolution β (fun x => f (x + s)) =
      fun y => cyclicConvolution β f (y + s) := by
  classical
  funext y
  unfold cyclicConvolution
  calc
    ∑ x : G, β (y - x) * f (x + s) =
        ∑ x : G, β ((y + s) - (x + s)) * f (x + s) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      abel
    _ = ∑ x : G, β (y + s - x) * f x :=
      Equiv.sum_comp (Equiv.addRight s) (fun x => β (y + s - x) * f x)

/-- Any translate of a convolution-kernel vector remains in the kernel. -/
theorem translate_convolution_kernel (β f : G → K) (s : G)
    (kernel : cyclicConvolution β f = 0) :
    cyclicConvolution β (fun x => f (x + s)) = 0 := by
  rw [cyclic_convolution_translate, kernel]
  rfl

/-- A finite linear combination of differences of translates of kernel vectors
is again in the convolution kernel. -/
theorem translate_difference_combination_kernel {J : Type*} (S : Finset J)
    (β : G → K) (f : J → G → K) (c : J → K) (u v : J → G)
    (kernel : ∀ i ∈ S, cyclicConvolution β (f i) = 0) :
    cyclicConvolution β
      (fun y => ∑ i ∈ S, c i * (f i (y + u i) - f i (y + v i))) = 0 := by
  classical
  funext y
  simp only [cyclicConvolution, Pi.zero_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have hu := congrFun (translate_convolution_kernel β (f i) (u i) (kernel i hi)) y
  have hv := congrFun (translate_convolution_kernel β (f i) (v i) (kernel i hi)) y
  simp only [cyclicConvolution, Pi.zero_apply] at hu hv
  have he :
      ∑ x : G, β (y - x) * (c i * (f i (x + u i) - f i (x + v i))) =
        c i * ((∑ x : G, β (y - x) * f i (x + u i)) -
          ∑ x : G, β (y - x) * f i (x + v i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he, hu, hv, sub_self, mul_zero]

/-- A fresh difference of translates and a finite combination of earlier kernel
differences must vanish separately. -/
theorem signed_induction_join [IsFormallyReal K] {J : Type*} (S : Finset J)
    (β : G → K) (f : J → G → K) (c : J → K) (u v : J → G)
    (a p q : G) (d : K)
    (reflection : ∀ t, β (a - t) = -β t)
    (kernel : ∀ i ∈ S, cyclicConvolution β (f i) = 0)
    (identity : ∀ y, d * (β (y - p) - β (y - q)) +
      ∑ i ∈ S, c i * (f i (y + u i) - f i (y + v i)) = 0) :
    (∀ y, d * (β (y - p) - β (y - q)) = 0) ∧
      (∀ y, ∑ i ∈ S, c i * (f i (y + u i) - f i (y + v i)) = 0) := by
  have h := scaled_translate_difference_cancel β
    (fun y => ∑ i ∈ S, c i * (f i (y + u i) - f i (y + v i)))
    a p q d reflection (translate_difference_combination_kernel S β f c u v kernel) identity
  exact ⟨h.1, fun y => congrFun h.2 y⟩

end SkewRestorationTensor
