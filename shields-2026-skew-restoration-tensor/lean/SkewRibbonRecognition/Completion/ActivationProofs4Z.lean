-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Z.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Z.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Z.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Core

/-!
# The two-copy matrix of an ordinary source as a one-port bordered matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
the whole parent `s_{Row₂ ∘_ω E}`.  `twoCopyMat M Kr` is the full matrix of `Z = Row₂ ∘_ω E` in the
order `(τ, μ, λ ; τ, μ ; τ₀)` of rows and `(π, κ, γ ; π, κ ; t)` of columns: the rows of `M` other
than `τ₀` together with the rows `τ, μ, τ₀` of `Kr`, and the columns of `M` other than `t`, the
columns `π, κ` once more, and the column `t`.  It is the one-port bordered matrix whose native
part is block lower triangular with the diagonal `N` and `N'' = M_{(τ μ), (π κ)}`.

`det_mark_mul_zMat` is the determinant identity `det JT(B₊, C₊) · det (twoCopyMat M Kr) = 𝒢_Q`, the port
scalar `(adj M · Kr · adj M)_{t, τ₀}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

open Matrix

variable {ι κ F : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M Kr : Matrix (Ix ι κ) (Ix ι κ) F}

/-- The index type of the two-copy matrix: native, second copy, port. -/
abbrev ZIx (ι κ : Type*) : Type _ := (Jt ι κ ⊕ (ι ⊕ κ)) ⊕ Unit

/-- The block `N'' = M_{(τ μ), (π κ)}`. -/
def zBlock (M : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix (ι ⊕ κ) (ι ⊕ κ) F :=
  Matrix.of fun r c => M (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inl c))

/-- The native part of the two-copy matrix: `[[N, 0], [K₁, N'']]`. -/
def zNative (M Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix (Jt ι κ ⊕ (ι ⊕ κ)) (Jt ι κ ⊕ (ι ⊕ κ)) F :=
  fromBlocks (ordNative M) 0 (Matrix.of fun r y => Kr (Sum.inl (Sum.inl r)) (Sum.inl y))
    (zBlock M)

/-- The port column of the two-copy matrix. -/
def zCol (M Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Jt ι κ ⊕ (ι ⊕ κ) → F :=
  Sum.elim (portCol M) fun r => Kr (Sum.inl (Sum.inl r)) (Sum.inr ())

/-- The port row of the two-copy matrix. -/
def zRow (M Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Jt ι κ ⊕ (ι ⊕ κ) → F :=
  Sum.elim (fun y => Kr (Sum.inr ()) (Sum.inl y)) fun c => portRow M (Sum.inl c)

/-- The full matrix of `Z = Row₂ ∘_ω E`. -/
def twoCopyMat (M Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix (ZIx ι κ) (ZIx ι κ) F :=
  portBordered (zNative M Kr) (zCol M Kr) (zRow M Kr) (Kr (Sum.inr ()) (Sum.inr ()))

/-- The sum over `J ⊕ Unit` splits as the sum over `J` and the value at the port. -/
theorem sum_ix {J : Type*} [Fintype J] (f : J ⊕ Unit → F) :
    ∑ x, f x = ∑ x : J, f (Sum.inl x) + f (Sum.inr ()) := by
  rw [Fintype.sum_sum_type]; simp

section Z

variable (h : OrdBlocks M Kr)
include h

theorem det_zBlock : (zBlock M).det = (markBlock M).det * (privBlock M).det := by
  have e : zBlock M = fromBlocks (markBlock M) (Matrix.of fun i n => M (Sum.inl (Sum.inl (Sum.inl i)))
        (Sum.inl (Sum.inl (Sum.inr n)))) 0 (privBlock M) := by
    ext (x | x) (y | y)
    · simp [zBlock, markBlock]
    · simp [zBlock]
    · simp [zBlock, h.z_mu_pi]
    · simp [zBlock, privBlock]
  rw [e, det_fromBlocks_zero₂₁]

theorem zBlock_ne : (zBlock M).det ≠ 0 := by
  rw [det_zBlock h]; exact mul_ne_zero h.detH h.detP

theorem det_zNative : (zNative M Kr).det = (ordNative M).det * (zBlock M).det := by
  unfold zNative; rw [det_fromBlocks_zero₁₂]

theorem zNative_ne : (zNative M Kr).det ≠ 0 := by
  rw [det_zNative h]; exact mul_ne_zero h.native_ne (zBlock_ne h)

omit h in
/-- A solution `A y = b` of an invertible system is `A⁻¹ b`. -/
theorem inv_mulVec_of_mulVec {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J F)
    (hA : A.det ≠ 0) (y b : J → F) (hy : A *ᵥ y = b) : A⁻¹ *ᵥ b = y := by
  rw [← hy, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

/-- The `μ, τ`-rows of the raised matrix against the native columns. -/
def zK1 (Kr : Matrix (Ix ι κ) (Ix ι κ) F) : Matrix (ι ⊕ κ) (Jt ι κ) F :=
  Matrix.of fun r y => Kr (Sum.inl (Sum.inl r)) (Sum.inl y)

/-- The raised port column on the rows `τ, μ`. -/
def zKcol (Kr : Matrix (Ix ι κ) (Ix ι κ) F) : ι ⊕ κ → F :=
  fun r => Kr (Sum.inl (Sum.inl r)) (Sum.inr ())

theorem zNative_solve :
    (zNative M Kr)⁻¹ *ᵥ zCol M Kr =
      Sum.elim ((ordNative M)⁻¹ *ᵥ portCol M)
        ((zBlock M)⁻¹ *ᵥ (zKcol Kr - zK1 Kr *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M))) := by
  refine inv_mulVec_of_mulVec (zNative M Kr) (zNative_ne h) _ _ ?_
  unfold zNative
  rw [fromBlocks_mulVec]
  have h1 : ordNative M *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M) = portCol M := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.native_ne), one_mulVec]
  have h2 : zBlock M *ᵥ ((zBlock M)⁻¹ *ᵥ (zKcol Kr - zK1 Kr *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M))) =
      zKcol Kr - zK1 Kr *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M) := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (zBlock_ne h)), one_mulVec]
  have h3 : zK1 Kr *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M) +
      zBlock M *ᵥ ((zBlock M)⁻¹ *ᵥ (zKcol Kr - zK1 Kr *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M))) =
      zKcol Kr := by
    rw [h2]; abel
  rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, h1]
  exact congrArg₂ Sum.elim rfl h3

/-- The row record `v = p N⁻¹` on the rows `τ, μ` is `p_X N''⁻¹`. -/
theorem vec_X (r : ι ⊕ κ) :
    (portRow M ᵥ* (ordNative M)⁻¹) (Sum.inl r) =
      ((fun c => portRow M (Sum.inl c)) ᵥ* (zBlock M)⁻¹) r := by
  have hv : (portRow M ᵥ* (ordNative M)⁻¹) ᵥ* (ordNative M) = portRow M := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.native_ne), vecMul_one]
  have hX : ((fun r => (portRow M ᵥ* (ordNative M)⁻¹) (Sum.inl r)) ᵥ* zBlock M) =
      fun c => portRow M (Sum.inl c) := by
    funext c
    have := congrFun hv (Sum.inl c)
    simp only [vecMul, dotProduct] at this ⊢
    rw [Fintype.sum_sum_type] at this
    have h0 : ∀ i : ι, ordNative M (Sum.inr i) (Sum.inl c) = 0 := fun i => by
      rcases c with j | n
      · exact h.z_la_pi i j
      · exact h.z_la_ka i n
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero] at this
    exact this
  have := congrFun (congrArg (fun w => w ᵥ* (zBlock M)⁻¹) hX) r
  simp only [vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (zBlock_ne h)),
    vecMul_one] at this
  exact this

/-- The reduced raised column vanishes on the rows `λ`. -/
theorem w_lambda (i : ι) :
    Kr (Sum.inl (Sum.inr i)) (Sum.inr ()) -
      ∑ y, Kr (Sum.inl (Sum.inr i)) (Sum.inl y) * ((ordNative M)⁻¹ *ᵥ portCol M) y = 0 := by
  have h1 : ordNative M *ᵥ ((ordNative M)⁻¹ *ᵥ portCol M) = portCol M := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.native_ne), one_mulVec]
  have h2 := congrFun h1 (Sum.inl (Sum.inl i))
  simp only [h.K_la]
  rw [sub_eq_zero]
  simpa [mulVec, dotProduct, ordNative, portCol] using h2.symm

/-- The Schur scalar of the two-copy matrix is the port-port contraction of `Kr` against the
records of `M`. -/
theorem zSigma_eq :
    portSigma (zNative M Kr) (zCol M Kr) (zRow M Kr) (Kr (Sum.inr ()) (Sum.inr ())) =
      ∑ y, ∑ x, recV M x * Kr x y * recU M y := by
  set u : Jt ι κ → F := (ordNative M)⁻¹ *ᵥ portCol M with hu
  set v : Jt ι κ → F := portRow M ᵥ* (ordNative M)⁻¹ with hv
  set z : ι ⊕ κ → F := zKcol Kr - zK1 Kr *ᵥ u with hz
  set wv : Jt ι κ → F := fun x => Kr (Sum.inl x) (Sum.inr ()) -
      ∑ y, Kr (Sum.inl x) (Sum.inl y) * u y with hwv
  have hW1 : ∀ r, wv (Sum.inl r) = z r := fun r => by
    simp [hwv, hz, zKcol, zK1, mulVec, dotProduct]
  have hW2 : ∀ i, wv (Sum.inr i) = 0 := fun i => w_lambda h i
  have hsum : ∑ x, v x * wv x = ∑ c, portRow M (Sum.inl c) * ((zBlock M)⁻¹ *ᵥ z) c := by
    rw [Fintype.sum_sum_type]
    simp only [hW1, hW2, mul_zero, Finset.sum_const_zero, add_zero]
    have : ∀ r : ι ⊕ κ, v (Sum.inl r) = ((fun c => portRow M (Sum.inl c)) ᵥ* (zBlock M)⁻¹) r :=
      vec_X h
    simp_rw [this]
    have := dotProduct_mulVec (fun c => portRow M (Sum.inl c)) (zBlock M)⁻¹ z
    simpa [dotProduct] using this.symm
  have hL : portSigma (zNative M Kr) (zCol M Kr) (zRow M Kr) (Kr (Sum.inr ()) (Sum.inr ())) =
      Kr (Sum.inr ()) (Sum.inr ()) - ∑ y, Kr (Sum.inr ()) (Sum.inl y) * u y -
        ∑ c, portRow M (Sum.inl c) * ((zBlock M)⁻¹ *ᵥ z) c := by
    unfold portSigma
    rw [zNative_solve h]
    simp only [dotProduct, zRow, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [hL, ← hsum, sum_ix]
  simp only [recU, recV, ← hu, ← hv, Sum.elim_inl, Sum.elim_inr]
  have e2 : ∀ y : Jt ι κ, ∑ x : Ix ι κ, Sum.elim (fun y => -v y) (fun _ => (1 : F)) x * Kr x
      (Sum.inl y) * (-u y) = (∑ x : Jt ι κ, v x * Kr (Sum.inl x) (Sum.inl y) * u y) -
        Kr (Sum.inr ()) (Sum.inl y) * u y := fun y => by
    rw [sum_ix]; simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, mul_neg, neg_neg,
      Finset.sum_neg_distrib, one_mul]; ring
  have e3 : ∑ x : Ix ι κ, Sum.elim (fun y => -v y) (fun _ => (1 : F)) x * Kr x (Sum.inr ()) * 1 =
      -(∑ x : Jt ι κ, v x * Kr (Sum.inl x) (Sum.inr ())) + Kr (Sum.inr ()) (Sum.inr ()) := by
    rw [sum_ix]; simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, mul_one, one_mul,
      Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun y _ => e2 y), e3]
  simp only [Finset.sum_sub_distrib]
  simp only [hwv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun x y => v x * (Kr (Sum.inl x) (Sum.inl y) * u y))]
  ring

/-- **The two-copy determinant.**  `det JT(B₊, C₊) · det (twoCopyMat M Kr) = 𝒢_Q`, the port-port global
scalar `(adj M · Kr · adj M)_{t, τ₀}`. -/
theorem det_mark_mul_zMat :
    (markBlock M).det * (twoCopyMat M Kr).det =
      (adjugate M * Kr * adjugate M) (Sum.inr ()) (Sum.inr ()) := by
  unfold twoCopyMat
  rw [det_portBordered _ _ _ _ (zNative_ne h), det_zNative h, det_zBlock h, zSigma_eq h,
    G_core_pp h, h.det_native]
  ring

end Z

end SkewRibbonRecognition
