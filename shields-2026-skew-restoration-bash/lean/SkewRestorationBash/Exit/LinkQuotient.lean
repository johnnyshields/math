/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoGaugeHessian

/-!
# The quadratic part of the actual link quotient (`a23hessian:actual-link`)

In the coordinates `a : Fin d` of the raws `h_{tp+w+1+a}`, the second degree part of a product of
two polynomials of the form `constant + linear` is the product of the linear parts.
-/

open MvPolynomial Matrix

namespace SkewRestorationBash

variable {R σ : Type*} [CommRing R]

/-- A polynomial of the form `constant + linear form`, with linear part `L`. -/
def AffineWith (f : MvPolynomial σ R) (L : MvPolynomial σ R) : Prop :=
  L.IsHomogeneous 1 ∧ ∃ k : R, f = C k + L

theorem homogeneousComponent_two_mul {f g Lf Lg : MvPolynomial σ R}
    (hf : AffineWith f Lf) (hg : AffineWith g Lg) :
    homogeneousComponent 2 (f * g) = Lf * Lg := by
  obtain ⟨hLf, a, rfl⟩ := hf
  obtain ⟨hLg, b, rfl⟩ := hg
  have h2 : (Lf * Lg).IsHomogeneous 2 := by simpa using hLf.mul hLg
  have h1 : ((C a : MvPolynomial σ R) * Lg).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C σ a).mul hLg
  have h1' : (Lf * (C b : MvPolynomial σ R)).IsHomogeneous 1 := by
    simpa using hLf.mul (isHomogeneous_C σ b)
  have h0 : ((C a : MvPolynomial σ R) * C b).IsHomogeneous 0 := by
    simpa using (isHomogeneous_C σ a).mul (isHomogeneous_C σ b)
  have : (C a + Lf) * (C b + Lg) = C a * C b + (C a * Lg + Lf * C b) + Lf * Lg := by ring
  have e0 := homogeneousComponent_of_mem (m := 2) (n := 0) (p := C a * C b) h0
  have e1 := homogeneousComponent_of_mem (m := 2) (n := 1) (p := C a * Lg) h1
  have e1' := homogeneousComponent_of_mem (m := 2) (n := 1) (p := Lf * C b) h1'
  have e2 := homogeneousComponent_of_mem (m := 2) (n := 2) (p := Lf * Lg) h2
  rw [this, map_add, map_add, map_add, e0, e1, e1', e2]
  simp

section Window

variable {K : Type*} [CommRing K] {d : ℕ}

theorem sum_range_ite_le (f : ℕ → MvPolynomial (Fin d) K) {x S : ℕ} (hxd : x < d) (hxS : x < S) :
    ∑ i ∈ Finset.range S, (if i ≤ x then f i else 0) =
      ∑ v : Fin d, (if (v : ℕ) ≤ x then f (x - v) else 0) := by
  have h1 : ∑ i ∈ Finset.range S, (if i ≤ x then f i else 0) = ∑ i ∈ Finset.range (x + 1), f i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : ∑ v : Fin d, (if (v : ℕ) ≤ x then f (x - v) else 0) =
      ∑ v ∈ Finset.range (x + 1), f (x - v) := by
    rw [Fin.sum_univ_eq_sum_range (fun v => if v ≤ x then f (x - v) else 0) d,
      ← Finset.sum_filter]
    congr 1
    ext i; simp [Finset.mem_filter, Finset.mem_range]; omega
  rw [h1, h2, ← Finset.sum_range_reflect (fun i => f i) (x + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1

theorem exists_const_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) K)
    (h : ∀ i ∈ s, ∃ k : K, f i = C k) : ∃ k : K, ∑ i ∈ s, f i = C k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨k1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨k2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨k1 + k2, by rw [Finset.sum_insert ha, h1, h2, map_add]⟩

theorem isHomogeneous_linear (γ : Fin d → K) (m : ℕ) :
    (∑ v : Fin d, if (v : ℕ) ≤ m then C (γ v) * (X v : MvPolynomial (Fin d) K) else 0).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun v _ => ?_
  split_ifs
  · simpa using (isHomogeneous_C (Fin d) (γ v)).mul (isHomogeneous_X K v)
  · exact isHomogeneous_zero _ _ _

/-- A window of the raws: the sum `∑_i γ_i h_{n(i)}` is a constant plus a linear form, with the
linear part explicit. -/
theorem affine_sum_window (hh : ℕ → MvPolynomial (Fin d) K) (base : ℕ)
    (hhX : ∀ a : Fin d, hh (base + a) = X a)
    (hhC : ∀ n, (∀ a : Fin d, n ≠ base + a) → ∃ k : K, hh n = C k)
    (γ : ℕ → K) (nidx : ℕ → ℕ) {m S : ℕ} (hmd : m < d) (hmS : m < S)
    (hlow : ∀ i ≤ m, nidx i = base + (m - i))
    (hhigh : ∀ i, m < i → ∀ a : Fin d, nidx i ≠ base + a) :
    AffineWith (∑ i ∈ Finset.range S, C (γ i) * hh (nidx i))
      (∑ v : Fin d, if (v : ℕ) ≤ m then C (γ (m - v)) * X v else 0) := by
  refine ⟨isHomogeneous_linear (fun v => γ (m - v)) m, ?_⟩
  have hsplit : ∑ i ∈ Finset.range S, C (γ i) * hh (nidx i) =
      ∑ i ∈ Finset.range S, (if i ≤ m then C (γ i) * hh (nidx i) else 0) +
      ∑ i ∈ Finset.range S, (if i ≤ m then 0 else C (γ i) * hh (nidx i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  obtain ⟨k, hk⟩ := exists_const_sum (Finset.range S)
    (fun i => if i ≤ m then 0 else C (γ i) * hh (nidx i)) (by
      intro i _
      by_cases h : i ≤ m
      · exact ⟨0, by simp [h]⟩
      · obtain ⟨k, hk⟩ := hhC (nidx i) (hhigh i (by omega))
        exact ⟨γ i * k, by simp [h, hk]⟩)
  refine ⟨k, ?_⟩
  rw [hsplit, hk, sum_range_ite_le (fun i => C (γ i) * hh (nidx i)) hmd hmS, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rw [hlow (m - v) (by omega)]
    have : m - (m - (v : ℕ)) = v := by omega
    rw [this, hhX v]
  · rfl

end Window

section Affine

variable {K : Type*} [CommRing K] {d : ℕ}

theorem AffineWith.add {f g Lf Lg : MvPolynomial (Fin d) K} (hf : AffineWith f Lf)
    (hg : AffineWith g Lg) : AffineWith (f + g) (Lf + Lg) := by
  obtain ⟨h1, a, rfl⟩ := hf
  obtain ⟨h2, b, rfl⟩ := hg
  exact ⟨h1.add h2, a + b, by rw [map_add]; ring⟩

theorem AffineWith.const_mul {f L : MvPolynomial (Fin d) K} (hf : AffineWith f L) (c : K) :
    AffineWith (C c * f) (C c * L) := by
  obtain ⟨h1, a, rfl⟩ := hf
  refine ⟨by simpa using (isHomogeneous_C (Fin d) c).mul h1, c * a, ?_⟩
  rw [map_mul]; ring

theorem affineWith_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin d) K)
    (h : ∀ i ∈ s, ∃ L, AffineWith (f i) L) : ∃ L, AffineWith (∑ i ∈ s, f i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, isHomogeneous_zero _ _ _, 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L1, h1⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨L2, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    exact ⟨L1 + L2, by rw [Finset.sum_insert ha]; exact h1.add h2⟩

theorem homogeneousComponent_two_of_affine {f L : MvPolynomial (Fin d) K} (hf : AffineWith f L) :
    homogeneousComponent 2 f = 0 := by
  obtain ⟨h1, a, rfl⟩ := hf
  have h0 : (C a : MvPolynomial (Fin d) K).IsHomogeneous 0 := isHomogeneous_C _ a
  rw [map_add, homogeneousComponent_of_mem (m := 2) (n := 0) h0,
    homogeneousComponent_of_mem (m := 2) (n := 1) h1]
  simp

end Affine

section Matrices

variable {K : Type*} [CommRing K] {d : ℕ}

/-- The unit lower triangular Toeplitz matrix `(g_{a-b})` of a coframe on the `d` central seats. -/
def toeplitzOn (d : ℕ) (g : ℕ → K) : Matrix (Fin d) (Fin d) K :=
  fun a b => if (b : ℕ) ≤ a then g (a - b) else 0

/-- The reflection `R` of the central seats, `q ↦ p + w − q`, is `Fin.rev` in these coordinates. -/
def reflectOn (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun a b => if b = Fin.rev a then 1 else 0

/-- The coefficient matrix of the quadratic part of the actual link quotient. -/
def linkQuadraticMatrix (d : ℕ) (α β : ℕ → K) (Minv : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K :=
  fun u v => -∑ y, ∑ x, Minv y x *
    (if (u : ℕ) + y ≤ d - 1 then β (d - 1 - y - u) else 0) * (if (v : ℕ) ≤ x then α (x - v) else 0)

/-- **The quadratic part is `Cᵗ R P G`.**  With `P = -Minv` embedded, `G = (g_{a-b})` and
`C = (c_{a-b})`, the matrix of the quadratic part of the link quotient with `α = g`, `β = c` is
`Cᵗ R P G`. -/
theorem linkQuadraticMatrix_eq (g c : ℕ → K) (Minv : Matrix (Fin d) (Fin d) K) :
    linkQuadraticMatrix d g c Minv =
      (toeplitzOn d c)ᵀ * reflectOn d * (-Minv) * toeplitzOn d g := by
  ext u v
  have hCR : ∀ b : Fin d, ((toeplitzOn d c)ᵀ * (reflectOn d : Matrix (Fin d) (Fin d) K)) u b =
      (if (u : ℕ) + b ≤ d - 1 then c (d - 1 - b - u) else 0) := by
    intro b
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev b)]
    · simp only [Matrix.transpose_apply, toeplitzOn, reflectOn, Fin.rev_rev, if_true, mul_one,
        Fin.val_rev]
      have hb := b.isLt
      by_cases h : (u : ℕ) + b ≤ d - 1
      · rw [if_pos h, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg h, if_neg (by omega)]
    · intro a _ ha
      simp only [reflectOn]
      have : b ≠ Fin.rev a := fun h => ha (by rw [h, Fin.rev_rev])
      simp [this]
    · simp
  generalize (toeplitzOn d c)ᵀ * (reflectOn d : Matrix (Fin d) (Fin d) K) = M at hCR ⊢
  simp only [Matrix.mul_apply, linkQuadraticMatrix, Matrix.neg_apply, toeplitzOn, hCR]
  simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_)
    Finset.sum_comm
  ring

end Matrices

section Link

variable {K : Type*} [CommRing K] {d : ℕ}

/-- **The actual link quotient (`a23hessian:actual-link`)**, in the coordinates `a : Fin d` of the
raws `h_{tp+w+1+a}`.  `hh n` is the raw `h_n`, `α` and `β` the coefficients of the two anchor
coframes, `Minv` the inverse of the gap matrix extended by zero, `p = w + 1 + d`, and
`S = tp + w`, `K = (2t+1)p + w`. -/
noncomputable def linkQuotient (p t w : ℕ) (hh : ℕ → MvPolynomial (Fin d) K) (α β : ℕ → K)
    (Minv : Matrix (Fin d) (Fin d) K) : MvPolynomial (Fin d) K :=
  (∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
      C (α i * β j) * hh ((2 * t + 1) * p + w - i - j)) -
  ∑ y : Fin d, ∑ x : Fin d,
    (∑ j ∈ Finset.range (t * p + w), C (β j) * hh ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j)) *
      C (Minv y x) * ∑ i ∈ Finset.range (t * p + w), C (α i) * hh (t * p + (w + 1 + x) - i)

theorem sum4_comm {M : Type*} [AddCommMonoid M] (T : Fin d → Fin d → Fin d → Fin d → M) :
    ∑ y, ∑ x, ∑ u, ∑ v, T y x u v = ∑ u, ∑ v, ∑ y, ∑ x, T y x u v := by
  calc ∑ y, ∑ x, ∑ u, ∑ v, T y x u v
      = ∑ y, ∑ u, ∑ x, ∑ v, T y x u v :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ u, ∑ v, ∑ x, T y x u v :=
        Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u, ∑ y, ∑ v, ∑ x, T y x u v := Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ y, ∑ x, T y x u v :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem quad_sum_identity (Minv : Matrix (Fin d) (Fin d) K) (b a : Fin d → Fin d → K) :
    -∑ y : Fin d, ∑ x : Fin d, C (Minv y x) *
        ((∑ u : Fin d, C (b y u) * (X u : MvPolynomial (Fin d) K)) *
          (∑ v : Fin d, C (a x v) * (X v : MvPolynomial (Fin d) K))) =
      ∑ u : Fin d, ∑ v : Fin d, C (-∑ y : Fin d, ∑ x : Fin d, Minv y x * b y u * a x v) *
        X u * X v := by
  have h1 : ∀ y x : Fin d, C (Minv y x) *
      ((∑ u : Fin d, C (b y u) * (X u : MvPolynomial (Fin d) K)) *
        (∑ v : Fin d, C (a x v) * (X v : MvPolynomial (Fin d) K))) =
      ∑ u : Fin d, ∑ v : Fin d, C (Minv y x * b y u * a x v) * X u * X v := by
    intro y x
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [map_mul]; ring
  simp only [h1]
  have h2 : ∀ u v : Fin d, C (-∑ y : Fin d, ∑ x : Fin d, Minv y x * b y u * a x v) *
      (X u : MvPolynomial (Fin d) K) * X v =
      -∑ y : Fin d, ∑ x : Fin d, C (Minv y x * b y u * a x v) * X u * X v := by
    intro u v
    simp only [map_neg, map_sum, neg_mul, Finset.sum_mul]
  simp only [h2, Finset.sum_neg_distrib]
  exact congrArg (fun z => -z)
    (sum4_comm (fun y x u v => C (Minv y x * b y u * a x v) * (X u : MvPolynomial (Fin d) K) * X v))

theorem affine_const_hh (hh : ℕ → MvPolynomial (Fin d) K) (base : ℕ)
    (hhX : ∀ a : Fin d, hh (base + a) = X a)
    (hhC : ∀ n, (∀ a : Fin d, n ≠ base + a) → ∃ k : K, hh n = C k) (c : K) (n : ℕ) :
    ∃ L, AffineWith (C c * hh n) L := by
  by_cases h : ∃ a : Fin d, n = base + a
  · obtain ⟨a, rfl⟩ := h
    rw [hhX a]
    exact ⟨C c * X a, by simpa using (isHomogeneous_C (Fin d) c).mul (isHomogeneous_X K a), 0, by simp⟩
  · push Not at h
    obtain ⟨k, hk⟩ := hhC n h
    exact ⟨0, isHomogeneous_zero _ _ _, c * k, by simp [hk]⟩

/-- **The second degree part of the link quotient.**  Its quadratic part is the quadratic form of
`Cᵗ R P G` (`linkQuadraticMatrix_eq`) once `α = g` and `β = c`. -/
theorem link_quadratic_part {p t w : ℕ} (hp : p = w + 1 + d) (ht : 1 ≤ t)
    (hh : ℕ → MvPolynomial (Fin d) K)
    (hhX : ∀ a : Fin d, hh (t * p + w + 1 + a) = X a)
    (hhC : ∀ n, (∀ a : Fin d, n ≠ t * p + w + 1 + a) → ∃ k : K, hh n = C k)
    (α β : ℕ → K) (Minv : Matrix (Fin d) (Fin d) K) :
    homogeneousComponent 2 (linkQuotient p t w hh α β Minv) =
      quadraticForm (linkQuadraticMatrix d α β Minv) := by
  have htp : p ≤ t * p := Nat.le_mul_of_pos_left p ht
  have hK : (2 * t + 1) * p = t * p + t * p + p := by ring
  have hA : ∀ x : Fin d, AffineWith
      (∑ i ∈ Finset.range (t * p + w), C (α i) * hh (t * p + (w + 1 + x) - i))
      (∑ v : Fin d, if (v : ℕ) ≤ x then C (α (x - v)) * X v else 0) := by
    intro x
    refine affine_sum_window hh (t * p + w + 1) hhX hhC α _ x.isLt (by have := x.isLt; omega) ?_ ?_
    · intro i hi; omega
    · intro i hi a; omega
  have hB : ∀ y : Fin d, AffineWith
      (∑ j ∈ Finset.range (t * p + w), C (β j) *
        hh ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j))
      (∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then C (β (d - 1 - y - u)) * X u else 0) := by
    intro y
    have hy := y.isLt
    refine affine_sum_window hh (t * p + w + 1) hhX hhC β _ (m := d - 1 - y) (by omega)
      (by omega) ?_ ?_
    · intro j hj; omega
    · intro j hj a; omega
  have hfirst : ∃ L, AffineWith (∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
      C (α i * β j) * hh ((2 * t + 1) * p + w - i - j)) L := by
    refine affineWith_sum _ _ fun i _ => affineWith_sum _ _ fun j _ => ?_
    exact affine_const_hh hh (t * p + w + 1) hhX hhC _ _
  obtain ⟨L1, hL1⟩ := hfirst
  unfold linkQuotient
  rw [map_sub, homogeneousComponent_two_of_affine hL1, zero_sub, map_sum]
  have hterm : ∀ y x : Fin d, homogeneousComponent 2
      ((∑ j ∈ Finset.range (t * p + w), C (β j) *
        hh ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j)) * C (Minv y x) *
        ∑ i ∈ Finset.range (t * p + w), C (α i) * hh (t * p + (w + 1 + x) - i)) =
      C (Minv y x) *
        ((∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then C (β (d - 1 - y - u)) * X u else 0) *
          (∑ v : Fin d, if (v : ℕ) ≤ x then C (α (x - v)) * X v else 0)) := by
    intro y x
    rw [mul_comm _ (C (Minv y x)), mul_assoc, homogeneousComponent_C_mul,
      homogeneousComponent_two_mul (hB y) (hA x)]
  simp only [map_sum, hterm]
  unfold quadraticForm linkQuadraticMatrix
  have hLB : ∀ y : Fin d, (∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then
      C (β (d - 1 - y - u)) * (X u : MvPolynomial (Fin d) K) else 0) =
      ∑ u : Fin d, C (if (u : ℕ) + y ≤ d - 1 then β (d - 1 - y - u) else 0) * X u := by
    intro y
    refine Finset.sum_congr rfl fun u _ => ?_
    have := y.isLt
    by_cases h : (u : ℕ) ≤ d - 1 - y
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; simp
  have hLA : ∀ x : Fin d, (∑ v : Fin d, if (v : ℕ) ≤ x then
      C (α (x - v)) * (X v : MvPolynomial (Fin d) K) else 0) =
      ∑ v : Fin d, C (if (v : ℕ) ≤ x then α (x - v) else 0) * X v := by
    intro x
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : (v : ℕ) ≤ x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp
  simp only [hLB, hLA]
  exact quad_sum_identity Minv _ _

theorem pderiv_pderiv_linear {L : MvPolynomial (Fin d) K} (hL : L.IsHomogeneous 1) (u v : Fin d) :
    pderiv u (pderiv v L) = 0 := by
  have h := hL.pderiv (i := v)
  have h0 : (pderiv v L).totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := pderiv v L)).mpr h
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, pderiv_C]

theorem pderiv_pderiv_affine {f L : MvPolynomial (Fin d) K} (hf : AffineWith f L) (u v : Fin d) :
    pderiv u (pderiv v f) = 0 := by
  obtain ⟨hL, k, rfl⟩ := hf
  simp only [map_add, pderiv_C, map_zero, zero_add]
  exact pderiv_pderiv_linear hL u v

theorem pderiv_pderiv_affine_mul {f g Lf Lg : MvPolynomial (Fin d) K} (hf : AffineWith f Lf)
    (hg : AffineWith g Lg) (u v : Fin d) :
    pderiv u (pderiv v (f * g)) = pderiv u (pderiv v (Lf * Lg)) := by
  obtain ⟨hLf, a, rfl⟩ := hf
  obtain ⟨hLg, b, rfl⟩ := hg
  have e : (C a + Lf) * (C b + Lg) = C (a * b) + (C a * Lg + C b * Lf) + Lf * Lg := by
    rw [map_mul]; ring
  have h1 : pderiv u (pderiv v (C a * Lg)) = 0 := by
    rw [← smul_eq_C_mul, Derivation.map_smul, Derivation.map_smul, pderiv_pderiv_linear hLg, smul_zero]
  have h2 : pderiv u (pderiv v (C b * Lf)) = 0 := by
    rw [← smul_eq_C_mul, Derivation.map_smul, Derivation.map_smul, pderiv_pderiv_linear hLf, smul_zero]
  rw [e]
  simp only [map_add, pderiv_C, h1, h2]
  simp

theorem pderiv_pderiv_C_mul (m : K) (f : MvPolynomial (Fin d) K) (u v : Fin d) :
    pderiv u (pderiv v (C m * f)) = C m * pderiv u (pderiv v f) := by
  rw [← smul_eq_C_mul, Derivation.map_smul, Derivation.map_smul, smul_eq_C_mul]

theorem neg_sum_linear_eq_quadraticForm (α β : ℕ → K) (Minv : Matrix (Fin d) (Fin d) K) :
    -∑ y : Fin d, ∑ x : Fin d, C (Minv y x) *
      ((∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then
          C (β (d - 1 - y - u)) * (X u : MvPolynomial (Fin d) K) else 0) *
        (∑ v : Fin d, if (v : ℕ) ≤ x then C (α (x - v)) * (X v : MvPolynomial (Fin d) K) else 0)) =
      quadraticForm (linkQuadraticMatrix d α β Minv) := by
  unfold quadraticForm linkQuadraticMatrix
  have hLB : ∀ y : Fin d, (∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then
      C (β (d - 1 - y - u)) * (X u : MvPolynomial (Fin d) K) else 0) =
      ∑ u : Fin d, C (if (u : ℕ) + y ≤ d - 1 then β (d - 1 - y - u) else 0) * X u := by
    intro y
    refine Finset.sum_congr rfl fun u _ => ?_
    have := y.isLt
    by_cases h : (u : ℕ) ≤ d - 1 - y
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; simp
  have hLA : ∀ x : Fin d, (∑ v : Fin d, if (v : ℕ) ≤ x then
      C (α (x - v)) * (X v : MvPolynomial (Fin d) K) else 0) =
      ∑ v : Fin d, C (if (v : ℕ) ≤ x then α (x - v) else 0) * X v := by
    intro x
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : (v : ℕ) ≤ x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp
  simp only [hLB, hLA]
  exact quad_sum_identity Minv _ _

/-- **`a23hessian:physical-hessian`.**  The Hessian of the actual link quotient in the
raws `h_{tp+w+1+a}` is `Q + Qᵗ` for the quadratic part matrix `Q = linkQuadraticMatrix`, which is
`Cᵗ R P_B G` once `α = g` and `β = c` (`linkQuadraticMatrix_eq`). -/
theorem link_hessian {p t w : ℕ} (hp : p = w + 1 + d) (ht : 1 ≤ t)
    (hh : ℕ → MvPolynomial (Fin d) K)
    (hhX : ∀ a : Fin d, hh (t * p + w + 1 + a) = X a)
    (hhC : ∀ n, (∀ a : Fin d, n ≠ t * p + w + 1 + a) → ∃ k : K, hh n = C k)
    (α β : ℕ → K) (Minv : Matrix (Fin d) (Fin d) K) (u v : Fin d) :
    pderiv u (pderiv v (linkQuotient p t w hh α β Minv)) =
      C (linkQuadraticMatrix d α β Minv u v + linkQuadraticMatrix d α β Minv v u) := by
  have htp : p ≤ t * p := Nat.le_mul_of_pos_left p ht
  have hK : (2 * t + 1) * p = t * p + t * p + p := by ring
  have hA : ∀ x : Fin d, AffineWith
      (∑ i ∈ Finset.range (t * p + w), C (α i) * hh (t * p + (w + 1 + x) - i))
      (∑ v : Fin d, if (v : ℕ) ≤ x then C (α (x - v)) * X v else 0) := by
    intro x
    refine affine_sum_window hh (t * p + w + 1) hhX hhC α _ x.isLt (by have := x.isLt; omega) ?_ ?_
    · intro i hi; omega
    · intro i hi a; omega
  have hB : ∀ y : Fin d, AffineWith
      (∑ j ∈ Finset.range (t * p + w), C (β j) *
        hh ((2 * t + 1) * p + w - t * p - (w + 1 + y) - j))
      (∑ u : Fin d, if (u : ℕ) ≤ d - 1 - y then C (β (d - 1 - y - u)) * X u else 0) := by
    intro y
    have hy := y.isLt
    refine affine_sum_window hh (t * p + w + 1) hhX hhC β _ (m := d - 1 - y) (by omega)
      (by omega) ?_ ?_
    · intro j hj; omega
    · intro j hj a; omega
  have hfirst : ∃ L, AffineWith (∑ i ∈ Finset.range (t * p + w), ∑ j ∈ Finset.range (t * p + w),
      C (α i * β j) * hh ((2 * t + 1) * p + w - i - j)) L := by
    refine affineWith_sum _ _ fun i _ => affineWith_sum _ _ fun j _ => ?_
    exact affine_const_hh hh (t * p + w + 1) hhX hhC _ _
  obtain ⟨L1, hL1⟩ := hfirst
  rw [← pderiv_pderiv_quadraticForm, ← neg_sum_linear_eq_quadraticForm α β Minv]
  unfold linkQuotient
  rw [map_sub, map_sub, pderiv_pderiv_affine hL1, zero_sub]
  simp only [map_neg, map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_)
  rw [mul_comm _ (C (Minv y x)), mul_assoc, pderiv_pderiv_C_mul, pderiv_pderiv_C_mul,
    pderiv_pderiv_affine_mul (hB y) (hA x)]

end Link

end SkewRestorationBash
