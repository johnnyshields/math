/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Maximal minors with a free row, read through a kernel basis

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`): the linear algebra behind the terminal reader
`rt:mixed-terminal-reader` and the window cofactors `rt:mixed-window-cofactor`.

* `det_cons_eq_sum`: a determinant is a linear form in its first row.
* `vecMul_eq_of_vecMul_kernel`: if `A B = 0`, the rows of `A` are independent and the columns of `B`
  are independent, with `#rows A + #cols B` the number of columns of `A`, then every `w` with
  `w B = 0` is a combination of the rows of `A`.
* `free_row_reader`: for such `A`, `B`, a column list `σ` of length `#rows A + 1` and a disjoint
  injective list `τ` of the remaining length, there is one scalar `c` with
  `det [ω; A]_σ = c · det [ω B; B_τ]` for every row `ω`.  The scalar does not depend on `ω`.
* `left_kernel_eq_smul`: a left kernel vector of a `(p + 1) × p` matrix whose minor without the
  first row is invertible is its first entry times a fixed vector `κ` with `κ₀ = 1`; and `κ_i ≠ 0`
  when the minor without row `i` is invertible.
* `window_cofactor` (`rt:mixed-window-cofactor`): when the rows outside a window vanish on its
  columns, the column cofactors along the window are fixed multiples `κ_i` of the first one.
* `exists_kernel_one`: a column in the span of an invertible set of other columns gives a kernel
  vector with coordinate one there, supported on those columns.

Sorry-free.
-/

namespace SkewRibbonRecognition.Plucker

open Matrix Module

variable {𝕂 : Type*} [Field 𝕂] {ι : Type*} [Fintype ι]

/-- A determinant is a linear form in its first row. -/
theorem det_cons_eq_sum {n : ℕ} (x : Fin (n + 1) → 𝕂) (R : Fin n → Fin (n + 1) → 𝕂) :
    (Matrix.of (Fin.cons x R : Fin (n + 1) → Fin (n + 1) → 𝕂)).det =
      ∑ j, x j * ((-1) ^ (j : ℕ) * ((Matrix.of R).submatrix id j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, Fin.cons_zero]
  have : (Matrix.of (Fin.cons x R : Fin (n + 1) → Fin (n + 1) → 𝕂)).submatrix Fin.succ
      j.succAbove = (Matrix.of R).submatrix id j.succAbove := by
    ext a b; simp
  rw [this]; ring

/-- If `A B = 0` with independent rows of `A`, independent columns of `B`, and the right count,
the left kernel of `B` is the row space of `A`. -/
theorem vecMul_eq_of_vecMul_kernel {p k : ℕ} (A : Matrix (Fin p) ι 𝕂) (B : Matrix ι (Fin k) 𝕂)
    (hAB : A * B = 0) (hA : LinearIndependent 𝕂 A.row) (hB : LinearIndependent 𝕂 Bᵀ.row)
    (hcard : Fintype.card ι = p + k) {w : ι → 𝕂} (hw : w ᵥ* B = 0) :
    ∃ ξ : Fin p → 𝕂, w = ξ ᵥ* A := by
  let f := Matrix.mulVecLin Bᵀ
  have hrk : finrank 𝕂 (LinearMap.range f) = k := by
    have := hB.rank_matrix
    simpa [Matrix.rank] using this
  have hker : finrank 𝕂 (LinearMap.ker f) = p := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [hrk, Module.finrank_fintype_fun_eq_card, hcard] at this
    omega
  set S := Submodule.span 𝕂 (Set.range A.row)
  have hS : finrank 𝕂 S = p := by rw [finrank_span_eq_card hA]; simp
  have hle : S ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, f, Matrix.mulVecLin_apply,
      Matrix.mulVec_transpose]
    ext j
    have := congrFun (congrFun hAB i) j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.row] using this
  have heq : S = LinearMap.ker f := Submodule.eq_of_le_of_finrank_eq hle (by rw [hS, hker])
  have hmem : w ∈ S := by
    rw [heq, LinearMap.mem_ker]
    simpa [f, Matrix.mulVec_transpose] using hw
  obtain ⟨ξ, hξ⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp hmem
  refine ⟨ξ, ?_⟩
  rw [← hξ]
  ext y
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row, mul_comm]

/-- The determinant `det [ω; A]_σ` with the free row `ω` on top. -/
noncomputable def topDet {p : ℕ} (A : Matrix (Fin p) ι 𝕂) (σ : Fin (p + 1) → ι) (ω : ι → 𝕂) :
    𝕂 :=
  (Matrix.of (Fin.cons (fun j => ω (σ j)) (fun i j => A i (σ j)) :
    Fin (p + 1) → Fin (p + 1) → 𝕂)).det

/-- The kernel determinant `det [ω B; B_τ]`. -/
noncomputable def kerDet {m : ℕ} (B : Matrix ι (Fin (m + 1)) 𝕂) (τ : Fin m → ι) (ω : ι → 𝕂) :
    𝕂 :=
  (Matrix.of (Fin.cons (ω ᵥ* B) (fun a => B (τ a)) :
    Fin (m + 1) → Fin (m + 1) → 𝕂)).det

theorem topDet_eq_sum {p : ℕ} (A : Matrix (Fin p) ι 𝕂) (σ : Fin (p + 1) → ι) :
    ∃ c : Fin (p + 1) → 𝕂, ∀ ω, topDet A σ ω = ∑ j, ω (σ j) * c j :=
  ⟨_, fun ω => det_cons_eq_sum _ _⟩

theorem kerDet_eq_sum {m : ℕ} (B : Matrix ι (Fin (m + 1)) 𝕂) (τ : Fin m → ι) :
    ∃ c : Fin (m + 1) → 𝕂, ∀ ω, kerDet B τ ω = ∑ j, (ω ᵥ* B) j * c j :=
  ⟨_, fun ω => det_cons_eq_sum _ _⟩

theorem topDet_sub_smul {p : ℕ} (A : Matrix (Fin p) ι 𝕂) (σ : Fin (p + 1) → ι) (ω ω' : ι → 𝕂)
    (a : 𝕂) : topDet A σ (ω - a • ω') = topDet A σ ω - a * topDet A σ ω' := by
  obtain ⟨c, hc⟩ := topDet_eq_sum A σ
  rw [hc, hc, hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem kerDet_sub_smul {m : ℕ} (B : Matrix ι (Fin (m + 1)) 𝕂) (τ : Fin m → ι) (ω ω' : ι → 𝕂)
    (a : 𝕂) : kerDet B τ (ω - a • ω') = kerDet B τ ω - a * kerDet B τ ω' := by
  obtain ⟨c, hc⟩ := kerDet_eq_sum B τ
  rw [hc, hc, hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_vecMul, Matrix.smul_vecMul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **The free-row reader.**  With `A B = 0`, independent rows of `A` and columns of `B`, and
`#cols A = #rows A + #cols B`, there is one scalar `c` with `det [ω; A]_σ = c · det [ω B; B_τ]`
for every free row `ω`, where `τ` lists the columns outside `σ`. -/
theorem free_row_reader {p m : ℕ} (A : Matrix (Fin p) ι 𝕂) (B : Matrix ι (Fin (m + 1)) 𝕂)
    (hAB : A * B = 0) (hA : LinearIndependent 𝕂 A.row) (hB : LinearIndependent 𝕂 Bᵀ.row)
    (hcard : Fintype.card ι = p + (m + 1)) (σ : Fin (p + 1) → ι) (τ : Fin m → ι)
    (hτ : Function.Injective τ) (hστ : ∀ i a, σ i ≠ τ a) :
    ∃ c : 𝕂, ∀ ω, topDet A σ ω = c * kerDet B τ ω := by
  classical
  have key : ∀ ω, kerDet B τ ω = 0 → topDet A σ ω = 0 := by
    intro ω h2
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h2
    set e : ι → 𝕂 := ∑ a, c a.succ • Pi.single (τ a) 1 with he
    have heσ : ∀ j, e (σ j) = 0 := by
      intro j
      simp only [he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun a _ => by rw [Pi.single_apply, if_neg (hστ j a), mul_zero]
    set w : ι → 𝕂 := c 0 • ω + e with hw
    have hwB : w ᵥ* B = 0 := by
      ext j
      have := congrFun hc j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cons_zero,
        Fin.cons_succ, Pi.zero_apply] at this
      simp only [hw, he, Matrix.vecMul, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, add_mul, Finset.sum_add_distrib, Pi.zero_apply]
      rw [← this]
      congr 1
      · simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Pi.single_apply, mul_assoc]
    obtain ⟨ξ, hξ⟩ := vecMul_eq_of_vecMul_kernel A B hAB hA hB hcard hwB
    rw [topDet, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨Fin.cons (c 0) (-ξ), ?_, ?_⟩
    · intro hd
      have h0 : c 0 = 0 := by simpa using congrFun hd 0
      have hξ0 : ξ = 0 := by
        ext i; have := congrFun hd i.succ; simpa using this
      apply hc0
      ext i
      refine Fin.cases h0 (fun a => ?_) i
      have hw0 : w = 0 := by rw [hξ, hξ0, Matrix.zero_vecMul]
      have := congrFun hw0 (τ a)
      simp only [hw, he, h0, zero_smul, zero_add, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at this
      rw [Finset.sum_eq_single a] at this
      · simpa using this
      · intro b _ hb; rw [Pi.single_apply, if_neg (fun h => hb (hτ h).symm), mul_zero]
      · simp
    · ext j
      have hwj := congrFun hξ (σ j)
      simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, heσ j, add_zero] at hwj
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, Matrix.of_apply, Fin.cons_zero,
        Fin.cons_succ, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
      rw [hwj]
      simp [Matrix.vecMul, dotProduct]
  by_cases h : ∃ ω₀, kerDet B τ ω₀ ≠ 0
  · obtain ⟨ω₀, h0⟩ := h
    refine ⟨topDet A σ ω₀ / kerDet B τ ω₀, fun ω => ?_⟩
    have := key (ω - (kerDet B τ ω / kerDet B τ ω₀) • ω₀) (by
      rw [kerDet_sub_smul]; field_simp; ring)
    rw [topDet_sub_smul, sub_eq_zero] at this
    rw [this]; field_simp
  · push Not at h
    exact ⟨0, fun ω => by rw [key ω (h ω), zero_mul]⟩

/-- **The left kernel of a window.**  If the minor of `W` without its first row is invertible, a
left kernel vector `ℓ` of `W` is `ℓ₀ κ` for the fixed vector `κ` with `κ₀ = 1`. -/
theorem left_kernel_eq_smul {p : ℕ} (W : Matrix (Fin (p + 1)) (Fin p) 𝕂)
    (hW : (W.submatrix Fin.succ id).det ≠ 0) :
    ∃ κ : Fin (p + 1) → 𝕂, κ 0 = 1 ∧ κ ᵥ* W = 0 ∧
      ∀ ℓ : Fin (p + 1) → 𝕂, ℓ ᵥ* W = 0 → ∀ i, ℓ i = ℓ 0 * κ i := by
  classical
  set T := W.submatrix Fin.succ id with hT
  have hTu : IsUnit T.det := isUnit_iff_ne_zero.mpr hW
  let κ : Fin (p + 1) → 𝕂 := Fin.cons 1 (-(W 0 ᵥ* T⁻¹))
  have split : ∀ ℓ : Fin (p + 1) → 𝕂, ℓ ᵥ* W = ℓ 0 • W 0 + Fin.tail ℓ ᵥ* T := by
    intro ℓ; ext j
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, hT, Fin.tail]
  have hκ : κ ᵥ* W = 0 := by
    rw [split]
    simp only [κ, Fin.cons_zero, one_smul, Fin.tail_cons, Matrix.neg_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul _ hTu, Matrix.vecMul_one]
    simp
  refine ⟨κ, by simp [κ], hκ, fun ℓ hℓ i => ?_⟩
  rw [split] at hℓ
  have htail : Fin.tail ℓ = -(ℓ 0 • (W 0 ᵥ* T⁻¹)) := by
    have h1 : Fin.tail ℓ ᵥ* T = -(ℓ 0 • W 0) := by
      rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hℓ
    have h2 := congrArg (· ᵥ* T⁻¹) h1
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hTu, Matrix.vecMul_one] at h2
    rw [h2, Matrix.neg_vecMul, Matrix.smul_vecMul]
  refine Fin.cases (by simp [κ]) (fun a => ?_) i
  have := congrFun htail a
  simp only [Fin.tail, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [κ, Fin.cons_succ, Pi.neg_apply, this]; ring

/-- A left kernel vector with first entry one of a `(p + 1) × p` matrix is nonzero at every row
whose deletion leaves an invertible minor. -/
theorem left_kernel_ne_zero {p : ℕ} (W : Matrix (Fin (p + 1)) (Fin p) 𝕂) {κ : Fin (p + 1) → 𝕂}
    (h0 : κ 0 = 1) (hκ : κ ᵥ* W = 0) (i : Fin (p + 1))
    (hi : (W.submatrix i.succAbove id).det ≠ 0) : κ i ≠ 0 := by
  classical
  intro hk
  apply hi
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨κ ∘ i.succAbove, ?_, ?_⟩
  · intro h
    by_cases hi0 : i = 0
    · subst hi0
      exact absurd h0 (by rw [hk]; exact zero_ne_one)
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hi0)
      have := congrFun h a
      simp [ha, h0] at this
  · rw [← hκ]; ext j
    simp only [Matrix.vecMul, dotProduct, Function.comp, Matrix.submatrix_apply, id]
    rw [Fin.sum_univ_succAbove _ i, hk, zero_mul, zero_add]

/-- **A kernel vector with a prescribed coordinate.**  If the columns `σ` of `K` form an invertible
matrix and avoid the column `c`, there is a kernel vector of `K` equal to one at `c` and supported
on `c` and the columns `σ`. -/
theorem exists_kernel_one {R : ℕ} (K : Matrix (Fin R) ι 𝕂) (σ : Fin R → ι) (c : ι)
    (hσ : Function.Injective σ) (hc : ∀ i, σ i ≠ c) (hdet : (K.submatrix id σ).det ≠ 0) :
    ∃ g : ι → 𝕂, K *ᵥ g = 0 ∧ g c = 1 ∧ ∀ y, y ≠ c → (∀ i, σ i ≠ y) → g y = 0 := by
  classical
  set Kσ := K.submatrix id σ
  have hu : IsUnit Kσ.det := isUnit_iff_ne_zero.mpr hdet
  set x : Fin R → 𝕂 := -(Kσ⁻¹ *ᵥ (fun i => K i c))
  let g : ι → 𝕂 := fun y => if y = c then 1 else if h : ∃ i, σ i = y then x h.choose else 0
  have hgσ : ∀ i, g (σ i) = x i := by
    intro i
    have h1 : ∃ j, σ j = σ i := ⟨i, rfl⟩
    simp only [g, if_neg (hc i), dif_pos h1]
    rw [hσ h1.choose_spec]
  refine ⟨g, ?_, by simp [g], fun y hy hσy => ?_⟩
  · have hsplit : K *ᵥ g = (fun i => K i c) + Kσ *ᵥ x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
      congr 1
      · simp [g]
      · have : ∑ y ∈ Finset.univ.erase c, K i y * g y =
            ∑ y ∈ (Finset.univ.erase c).filter (fun y => ∃ j, σ j = y), K i y * g y := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y hy => ?_
          split_ifs with h
          · rfl
          · simp [g, (Finset.mem_erase.mp hy).1, h]
        rw [this]
        have himg : (Finset.univ.erase c).filter (fun y => ∃ j, σ j = y) =
            Finset.univ.image σ := by
          ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_image, true_and]
          constructor
          · rintro ⟨-, h⟩; exact h
          · rintro ⟨j, rfl⟩; exact ⟨hc j, j, rfl⟩
        rw [himg, Finset.sum_image fun a _ b _ h => hσ h]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hgσ]; rfl
    rw [hsplit]
    simp only [x, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec, add_neg_cancel]
  · simp only [g, if_neg hy]
    rw [dif_neg]; push Not; exact hσy

/-- **The window cofactors** (`rt:mixed-window-cofactor`).  Let `A` be a square matrix with a
window of rows `w : Fin (p + 1) → ι` and columns `c : Fin p → ι`, none of them the column `o`,
such that every row outside the window vanishes on the window columns.  If the window minor
without its first row is invertible, the cofactors at column `o` along the window are
`ℓ_{w i} = κ_i ℓ_{w 0}` for a vector `κ` with `κ₀ = 1` determined by the window alone. -/
theorem window_cofactor [DecidableEq ι] {p : ℕ} (A : Matrix ι ι 𝕂) (o : ι) (w : Fin (p + 1) → ι)
    (c : Fin p → ι) (hw : Function.Injective w) (hc : ∀ j, c j ≠ o)
    (hout : ∀ x, (∀ i, w i ≠ x) → ∀ j, A x (c j) = 0)
    (hW : ((A.submatrix w c).submatrix Fin.succ id).det ≠ 0) :
    ∃ κ : Fin (p + 1) → 𝕂, κ 0 = 1 ∧ (∀ i, ((A.submatrix w c).submatrix i.succAbove id).det ≠ 0 →
        κ i ≠ 0) ∧ ∀ i, adjugate A o (w i) = κ i * adjugate A o (w 0) := by
  classical
  obtain ⟨κ, h0, hκ, hall⟩ := left_kernel_eq_smul (A.submatrix w c) hW
  refine ⟨κ, h0, fun i hi => left_kernel_ne_zero _ h0 hκ i hi, fun i => ?_⟩
  have hker : (fun i => adjugate A o (w i)) ᵥ* A.submatrix w c = 0 := by
    ext j
    have h1 : (adjugate A * A) o (c j) = 0 := by
      rw [adjugate_mul, Matrix.smul_apply, Matrix.one_apply_ne (hc j).symm, smul_zero]
    rw [Matrix.mul_apply] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
    rw [← h1]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image w))]
    · rw [Finset.sum_image fun a _ b _ h => hw h]
    · intro x _ hx
      rw [hout x (fun i h => hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)) j, mul_zero]
  rw [hall _ hker i, mul_comm]

end SkewRibbonRecognition.Plucker
