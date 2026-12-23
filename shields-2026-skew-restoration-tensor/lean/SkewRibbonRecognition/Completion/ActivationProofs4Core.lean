-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Core.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Core.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Core.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Border

/-!
# The block structure of an ordinary source and its raised matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`).
`M` is the matrix `(h_{ρ x - κ y})` of an ordinary source `E` in the block order of
`ordinary_source_blocks`, rows `(τ, μ, λ ; τ₀)`, columns `(π, κ, γ ; t)`, aligned so that the port
`τ₀`/`t` is last.  `Kr` is its raised matrix `(h_{Q + ρ x - κ y})`, `Q = r`.  `OrdBlocks M Kr`
records what the block form gives:

* the blocks `(μ, π)`, `(λ, π)`, `(λ, κ)` of `M` vanish;
* the diagonal blocks `(τ, π)` and `(λ, γ)` of `M` agree (`JT(B₊, C₊)`);
* the raised rows `λ` of `Kr` are the rows `τ` of `M`, and the raised columns `π` of `Kr` are the
  columns `γ` of `M`.

Then `N = M_{(τ μ λ), (π κ γ)}` is block upper triangular with the invertible diagonal
`JT(B₊, C₊)`, `JT(B₋, C₋)`, `JT(B₊, C₊)`, and the extreme records of `N⁻¹` are read off the
mark block (`invN_gamma_row`, `invN_tau_col`).

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

/-- The native index type `(π ⊕ κ) ⊕ γ` of the block form: mark, private, mark. -/
abbrev Jt (ι κ : Type*) : Type _ := (ι ⊕ κ) ⊕ ι

/-- The full index type of the block form, with the port last. -/
abbrev Ix (ι κ : Type*) : Type _ := Jt ι κ ⊕ Unit

variable {ι κ F : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The mark block `JT(B₊, C₊)` of `M`, read at `(τ, π)`. -/
def markBlock (M : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix ι ι F :=
  Matrix.of fun i j => M (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl (Sum.inl j)))

/-- The private block `JT(B₋, C₋)` of `M`, read at `(μ, κ)`. -/
def privBlock (M : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix κ κ F :=
  Matrix.of fun i j => M (Sum.inl (Sum.inl (Sum.inr i))) (Sum.inl (Sum.inl (Sum.inr j)))

/-- The native matrix `N`: the rows `(τ, μ, λ)` and columns `(π, κ, γ)` of `M`. -/
def ordNative (M : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix (Jt ι κ) (Jt ι κ) F :=
  Matrix.of fun x y => M (Sum.inl x) (Sum.inl y)

/-- The structure of an ordinary source matrix `M` and its raised matrix `Kr`. -/
structure OrdBlocks (M Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Prop where
  z_mu_pi : ∀ m j, M (Sum.inl (Sum.inl (Sum.inr m))) (Sum.inl (Sum.inl (Sum.inl j))) = 0
  z_la_pi : ∀ i j, M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl (Sum.inl j))) = 0
  z_la_ka : ∀ i n, M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl (Sum.inr n))) = 0
  H_eq : ∀ i j, M (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) =
    M (Sum.inl (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inl (Sum.inl j)))
  K_la : ∀ i y, Kr (Sum.inl (Sum.inr i)) y = M (Sum.inl (Sum.inl (Sum.inl i))) y
  K_pi : ∀ x j, Kr x (Sum.inl (Sum.inl (Sum.inl j))) = M x (Sum.inl (Sum.inr j))
  detH : (markBlock M).det ≠ 0
  detP : (privBlock M).det ≠ 0

variable {M Kr : Matrix (Ix ι κ) (Ix ι κ) F}

theorem OrdBlocks.det_native (h : OrdBlocks M Kr) :
    (ordNative M).det = (markBlock M).det * (privBlock M).det * (markBlock M).det := by
  have e : ordNative M = fromBlocks
      (fromBlocks (markBlock M) (Matrix.of fun i n => M (Sum.inl (Sum.inl (Sum.inl i)))
        (Sum.inl (Sum.inl (Sum.inr n)))) 0 (privBlock M))
      (Matrix.of fun (x : ι ⊕ κ) j => M (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inr j)))
      0 (markBlock M) := by
    ext (x | x) (y | y)
    · rcases x with x | x <;> rcases y with y | y <;> simp [ordNative, markBlock, privBlock,
        fromBlocks_apply₁₁, h.z_mu_pi]
    · simp [ordNative]
    · rcases y with y | y <;> simp [ordNative, h.z_la_pi, h.z_la_ka]
    · simp [ordNative, markBlock, h.H_eq]
  rw [e, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁]

section Records

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A row of `N⁻¹` is determined by `w N = e_a`. -/
theorem inv_row_eq (N : Matrix J J F) (hN : N.det ≠ 0) (w : J → F) (a : J)
    (hw : ∀ y, ∑ x, w x * N x y = if y = a then 1 else 0) (z : J) : N⁻¹ a z = w z := by
  have hU : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
  have h1 : N * N⁻¹ = 1 := mul_nonsing_inv N hU
  calc N⁻¹ a z = ∑ y, (if y = a then (1 : F) else 0) * N⁻¹ y z := by simp
    _ = ∑ y, (∑ x, w x * N x y) * N⁻¹ y z := by simp_rw [hw]
    _ = ∑ x, w x * (N * N⁻¹) x z := by
        simp only [Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = w z := by rw [h1]; simp [Matrix.one_apply]

/-- A column of `N⁻¹` is determined by `N c = e_b`. -/
theorem inv_col_eq (N : Matrix J J F) (hN : N.det ≠ 0) (c : J → F) (b : J)
    (hc : ∀ x, ∑ y, N x y * c y = if x = b then 1 else 0) (z : J) : N⁻¹ z b = c z := by
  have hU : IsUnit N.det := isUnit_iff_ne_zero.mpr hN
  have h1 : N⁻¹ * N = 1 := nonsing_inv_mul N hU
  calc N⁻¹ z b = ∑ x, N⁻¹ z x * (if x = b then (1 : F) else 0) := by simp
    _ = ∑ x, N⁻¹ z x * ∑ y, N x y * c y := by simp_rw [hc]
    _ = ∑ y, (N⁻¹ * N) z y * c y := by
        simp only [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = c z := by rw [h1]; simp [Matrix.one_apply]

end Records

section NativeRecords

variable (h : OrdBlocks M Kr)
include h

theorem OrdBlocks.isUnit_mark : IsUnit (markBlock M).det := isUnit_iff_ne_zero.mpr h.detH

theorem OrdBlocks.native_ne : (ordNative M).det ≠ 0 := by
  rw [h.det_native]; exact mul_ne_zero (mul_ne_zero h.detH h.detP) h.detH

/-- The row of `N⁻¹` at a column `γ_j` of the second mark block is supported on the rows `λ`. -/
theorem OrdBlocks.invN_gamma_row (j : ι) :
    (∀ x, (ordNative M)⁻¹ (Sum.inr j) (Sum.inl x) = 0) ∧
      ∀ i, (ordNative M)⁻¹ (Sum.inr j) (Sum.inr i) = (markBlock M)⁻¹ j i := by
  have key := inv_row_eq (ordNative M) h.native_ne
    (Sum.elim (fun _ => 0) fun i => (markBlock M)⁻¹ j i) (Sum.inr j) (by
      intro y
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
      rcases y with (y | y) | y
      · simp [ordNative, h.z_la_pi]
      · simp [ordNative, h.z_la_ka]
      · simp only [ordNative, Matrix.of_apply, h.H_eq, Sum.inr.injEq]
        have := congrFun (congrFun (nonsing_inv_mul (markBlock M) h.isUnit_mark) j) y
        simpa [Matrix.mul_apply, Matrix.one_apply, markBlock, eq_comm] using this)
  exact ⟨fun x => by rw [key]; rfl, fun i => by rw [key]; rfl⟩

/-- The column of `N⁻¹` at a row `τ_i` of the first mark block is supported on the columns `π`. -/
theorem OrdBlocks.invN_tau_col (i : ι) :
    (∀ n, (ordNative M)⁻¹ (Sum.inl (Sum.inr n)) (Sum.inl (Sum.inl i)) = 0) ∧
      (∀ j, (ordNative M)⁻¹ (Sum.inr j) (Sum.inl (Sum.inl i)) = 0) ∧
      ∀ j, (ordNative M)⁻¹ (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inl i)) = (markBlock M)⁻¹ j i := by
  have key := inv_col_eq (ordNative M) h.native_ne
    (Sum.elim (Sum.elim (fun j => (markBlock M)⁻¹ j i) fun _ => 0) fun _ => 0)
    (Sum.inl (Sum.inl i)) (by
      intro x
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
      rcases x with (x | x) | x
      · have := congrFun (congrFun (mul_nonsing_inv (markBlock M) h.isUnit_mark) x) i
        simpa [Matrix.mul_apply, Matrix.one_apply, markBlock, ordNative] using this
      · simp [ordNative, h.z_mu_pi]
      · simp [ordNative, h.z_la_pi])
  exact ⟨fun n => by rw [key]; rfl, fun j => by rw [key]; rfl, fun j => by rw [key]; rfl⟩

end NativeRecords

section Port

/-- The port column `q` of `M`. -/
def portCol (M : Matrix (Ix ι κ) (Ix ι κ) F) : Jt ι κ → F := fun x => M (Sum.inl x) (Sum.inr ())

/-- The port row `p` of `M`. -/
def portRow (M : Matrix (Ix ι κ) (Ix ι κ) F) : Jt ι κ → F := fun y => M (Sum.inr ()) (Sum.inl y)

/-- The port entry `h` of `M`. -/
def portEntry (M : Matrix (Ix ι κ) (Ix ι κ) F) : F := M (Sum.inr ()) (Sum.inr ())

theorem eq_portBordered (M : Matrix (Ix ι κ) (Ix ι κ) F) :
    M = portBordered (ordNative M) (portCol M) (portRow M) (portEntry M) := by
  ext (x | x) (y | y) <;> simp [portBordered, ordNative, portCol, portRow, portEntry]

/-- The column vector `U₀ = (-N⁻¹ q, 1)`. -/
noncomputable def recU (M : Matrix (Ix ι κ) (Ix ι κ) F) : Ix ι κ → F :=
  Sum.elim (fun x => -((ordNative M)⁻¹ *ᵥ portCol M) x) fun _ => 1

/-- The row vector `V₀ = (-p N⁻¹, 1)`. -/
noncomputable def recV (M : Matrix (Ix ι κ) (Ix ι κ) F) : Ix ι κ → F :=
  Sum.elim (fun y => -(portRow M ᵥ* (ordNative M)⁻¹) y) fun _ => 1

/-- The Schur scalar of `M`. -/
noncomputable def schurScalar (M : Matrix (Ix ι κ) (Ix ι κ) F) : F :=
  portSigma (ordNative M) (portCol M) (portRow M) (portEntry M)

theorem adjugate_apply_port (hN : (ordNative M).det ≠ 0) (ζ x : Ix ι κ) :
    adjugate M ζ x = ((ordNative M).det * schurScalar M) * borderE (ordNative M) Unit ζ x +
      (ordNative M).det * (recU M ζ * recV M x) := by
  conv_lhs => rw [eq_portBordered M]
  rw [adjugate_portBordered _ _ _ _ hN]
  rcases ζ with ζ | ζ <;> rcases x with x | x <;>
    simp [recU, recV, borderE, schurScalar, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, mul_comm]

theorem det_eq_native_mul (hN : (ordNative M).det ≠ 0) :
    M.det = (ordNative M).det * schurScalar M := by
  conv_lhs => rw [eq_portBordered M]
  exact det_portBordered _ _ _ _ hN

theorem nullU (hN : (ordNative M).det ≠ 0) (x : Jt ι κ) :
    ∑ y, M (Sum.inl x) y * recU M y = 0 := by
  have hU : IsUnit (ordNative M).det := isUnit_iff_ne_zero.mpr hN
  have h1 : (ordNative M) *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M) = portCol M := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have h2 := congrFun h1 x
  rw [Fintype.sum_sum_type]
  simp only [recU, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_one,
    mul_neg]
  rw [Finset.sum_neg_distrib]
  have : ∑ y, M (Sum.inl x) (Sum.inl y) * ((ordNative M)⁻¹ *ᵥ portCol M) y =
      ((ordNative M) *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M)) x := by
    simp [mulVec, dotProduct, ordNative]
  rw [this, h1]
  simp [portCol]

theorem nullV (hN : (ordNative M).det ≠ 0) (y : Jt ι κ) :
    ∑ x, recV M x * M x (Sum.inl y) = 0 := by
  have hU : IsUnit (ordNative M).det := isUnit_iff_ne_zero.mpr hN
  have h1 : (portRow M ᵥ* (ordNative M)⁻¹) ᵥ* (ordNative M) = portRow M := by
    rw [vecMul_vecMul, nonsing_inv_mul _ hU, vecMul_one]
  have h2 := congrFun h1 y
  rw [Fintype.sum_sum_type]
  simp only [recV, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, one_mul,
    neg_mul]
  rw [Finset.sum_neg_distrib]
  have : ∑ x, (portRow M ᵥ* (ordNative M)⁻¹) x * M (Sum.inl x) (Sum.inl y) =
      ((portRow M ᵥ* (ordNative M)⁻¹) ᵥ* (ordNative M)) y := by
    simp [vecMul, dotProduct, ordNative]
  rw [this, h1]
  simp [portRow]

end Port

section Global

variable (h : OrdBlocks M Kr)
include h

/-- The global scalar of `M` against `Kr` is a sum of four contractions. -/
theorem G_expand (ζ S : Ix ι κ) :
    (adjugate M * Kr * adjugate M) ζ S =
      ((ordNative M).det * schurScalar M) ^ 2 *
          (∑ y, ∑ x, borderE (ordNative M) Unit ζ x * Kr x y *
            borderE (ordNative M) Unit y S) +
        ((ordNative M).det * schurScalar M) * (ordNative M).det *
          ((∑ y, ∑ x, borderE (ordNative M) Unit ζ x * Kr x y * recU M y) * recV M S +
            recU M ζ * ∑ y, ∑ x, recV M x * Kr x y * borderE (ordNative M) Unit y S) +
        (ordNative M).det ^ 2 * (recU M ζ * recV M S) *
          ∑ y, ∑ x, recV M x * Kr x y * recU M y := by
  have key : ∀ (a b : F) (x y : Ix ι κ), (a * borderE (ordNative M) Unit ζ x +
      b * (recU M ζ * recV M x)) * Kr x y *
      (a * borderE (ordNative M) Unit y S + b * (recU M y * recV M S)) =
      a ^ 2 * (borderE (ordNative M) Unit ζ x * Kr x y * borderE (ordNative M) Unit y S) +
        a * b * ((borderE (ordNative M) Unit ζ x * Kr x y * recU M y) * recV M S) +
        a * b * (recU M ζ * (recV M x * Kr x y * borderE (ordNative M) Unit y S)) +
        b ^ 2 * (recU M ζ * recV M S) * (recV M x * Kr x y * recU M y) := fun a b x y => by ring
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, adjugate_apply_port h.native_ne, Finset.sum_mul, key]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem rowK_null (i : ι) : ∑ y, Kr (Sum.inl (Sum.inr i)) y * recU M y = 0 := by
  simp_rw [h.K_la]
  exact nullU h.native_ne _

theorem colK_null (j : ι) : ∑ x, recV M x * Kr x (Sum.inl (Sum.inl (Sum.inl j))) = 0 := by
  simp_rw [h.K_pi]
  exact nullV h.native_ne (Sum.inr j)

theorem borderE_inr_left (y : Ix ι κ) : borderE (ordNative M) Unit (Sum.inr ()) y = 0 := by
  rcases y with y | y <;> simp [borderE]

theorem borderE_inr_right (x : Ix ι κ) : borderE (ordNative M) Unit x (Sum.inr ()) = 0 := by
  rcases x with x | x <;> simp [borderE]

theorem alpha_zero (ζ : Ix ι κ) (hζ : ζ = Sum.inr () ∨ ∃ j, ζ = Sum.inl (Sum.inr j)) :
    ∑ y, ∑ x, borderE (ordNative M) Unit ζ x * Kr x y * recU M y = 0 := by
  rw [Finset.sum_comm]
  rcases hζ with rfl | ⟨j, rfl⟩
  · simp [borderE_inr_left h]
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [borderE, (h.invN_gamma_row j).1, (h.invN_gamma_row j).2, rowK_null h]

theorem beta_zero (S : Ix ι κ) (hS : S = Sum.inr () ∨ ∃ i, S = Sum.inl (Sum.inl (Sum.inl i))) :
    ∑ y, ∑ x, recV M x * Kr x y * borderE (ordNative M) Unit y S = 0 := by
  rcases hS with rfl | ⟨i, rfl⟩
  · simp [borderE_inr_right h]
  · simp_rw [← Finset.sum_mul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [borderE, (h.invN_tau_col i).1, (h.invN_tau_col i).2.1, colK_null h]

theorem eta_gamma_tau (j i : ι) :
    ∑ y, ∑ x, borderE (ordNative M) Unit (Sum.inl (Sum.inr j)) x * Kr x y *
      borderE (ordNative M) Unit y (Sum.inl (Sum.inl (Sum.inl i))) = (markBlock M)⁻¹ j i := by
  have hu := h.isUnit_mark
  have e1 : (markBlock M)⁻¹ * markBlock M = 1 := nonsing_inv_mul _ hu
  have e2 := congrFun (congrFun e1 j)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [borderE, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, (h.invN_gamma_row j).1, (h.invN_gamma_row j).2, (h.invN_tau_col i).1,
    (h.invN_tau_col i).2.1, (h.invN_tau_col i).2.2, Fintype.sum_sum_type]
  simp only [zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique,
    Finset.sum_singleton, Matrix.zero_apply, h.K_la]
  have : ∀ j' : ι, ∑ i' : ι, (markBlock M)⁻¹ j i' *
      M (Sum.inl (Sum.inl (Sum.inl i'))) (Sum.inl (Sum.inl (Sum.inl j'))) * (markBlock M)⁻¹ j' i =
      (∑ i' : ι, (markBlock M)⁻¹ j i' * markBlock M i' j') * (markBlock M)⁻¹ j' i := fun j' => by
    simp [Finset.sum_mul, markBlock]
  simp only [this]
  have e3 : ∀ j' : ι, ∑ i' : ι, (markBlock M)⁻¹ j i' * markBlock M i' j' = if j = j' then 1 else 0 :=
    fun j' => by simpa [Matrix.mul_apply, Matrix.one_apply] using e2 j'
  simp [e3]

theorem G_core_pp :
    (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) =
      (ordNative M).det ^ 2 * ∑ y, ∑ x, recV M x * Kr x y * recU M y := by
  rw [G_expand h, alpha_zero h _ (Or.inl rfl), beta_zero h _ (Or.inl rfl)]
  simp [borderE_inr_left h, recU, recV]

/-- `ph:ordinary-activation`, the algebraic core: every global scalar `𝒢_Q` at a port or an
extreme mark coordinate is a multiple of the port-port scalar plus the principal term. -/
theorem G_core_tt (j i : ι) :
    (adjugate M * Kr * adjugate M) (Sum.inl (Sum.inr j)) (Sum.inl (Sum.inl (Sum.inl i))) =
      M.det ^ 2 * (markBlock M)⁻¹ j i +
        recU M (Sum.inl (Sum.inr j)) * recV M (Sum.inl (Sum.inl (Sum.inl i))) *
          (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) := by
  rw [G_core_pp h, G_expand h, alpha_zero h _ (Or.inr ⟨j, rfl⟩),
    beta_zero h _ (Or.inr ⟨i, rfl⟩), eta_gamma_tau h, det_eq_native_mul h.native_ne]
  ring

theorem G_core_tp (j : ι) :
    (adjugate M * Kr * adjugate M) (Sum.inl (Sum.inr j)) (Sum.inr ()) =
      recU M (Sum.inl (Sum.inr j)) *
        (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) := by
  rw [G_core_pp h, G_expand h, alpha_zero h _ (Or.inr ⟨j, rfl⟩), beta_zero h _ (Or.inl rfl)]
  simp [borderE_inr_right h, recV]
  ring

theorem G_core_pt (i : ι) :
    (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl i))) =
      recV M (Sum.inl (Sum.inl (Sum.inl i))) *
        (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) := by
  rw [G_core_pp h, G_expand h, alpha_zero h _ (Or.inl rfl), beta_zero h _ (Or.inr ⟨i, rfl⟩)]
  simp [borderE_inr_left h, recU]
  ring

end Global


end SkewRibbonRecognition
