/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/RunKernel.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.CompletionRows
import SkewRestorationClock.Operators.LowDerivative

/-!
# The kernel identity for a run of unreturned pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "The trace completion after `lem:transverse` gives
`X U_u = 0` for all `u`.  Applying `eq:real-self` to a column and varying `u` gives
`[D, M_y] = -2 X M_y` for `y ∈ im X`.  In particular `X M_y` is self-adjoint."

For a deviation `X` with `X U_u x = 0` on `R_0 × R_0` the completion for a row functional
(`completion_functional`) gives `X U_u x = 0` everywhere (`run_completion`).  The exact self
identity `X U_u + V_u X + 2 X M_u X = 0` applied to a column `x₀` with `y = X x₀` then reads
`[D, M_y] v = -2 X M_y v` for every `v` (`run_kernel_eq`), and the operator `X M_y` is
self-adjoint for the residue form (`run_bilG_symm`).  Finally `rho_U_zero` records that
`ρ U_u = 0` for every `u` (skewness of `D`).  The lemma `low_coords_zero` is the elementary fact
that a self-adjoint operator killing the top `r + 1` monomials has zero output in the low `r + 1`
coordinates.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- The last coordinate vector `e_w = z^w` of `R`. -/
def lastVec (w : ℕ) : Fin (w + 1) → K := Pi.single (Fin.last w) 1

theorem mulVec_single_apply (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (j i : Fin (w + 1)) :
    (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct_single]

/-- `ρ b = ⟨e, b⟩`. -/
theorem rho_dot_eq_bilG (W : K⟦X⟧) (b : Fin (w + 1) → K) :
    rhoRow w W ⬝ᵥ b = bilG W (e0 w) b := by
  simp only [bilG, e0, single_dotProduct, one_mul, rhoRow_eq_gram]
  rfl

theorem bilG_add_left (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W (a + b) c = bilG W a c + bilG W b c := by
  unfold bilG; rw [add_dotProduct]

theorem bilG_add_right (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W a (b + c) = bilG W a b + bilG W a c := by
  unfold bilG; rw [Matrix.mulVec_add, dotProduct_add]

theorem bilG_sub_left (W : K⟦X⟧) (a b c : Fin (w + 1) → K) :
    bilG W (a - b) c = bilG W a c - bilG W b c := by
  unfold bilG; rw [sub_dotProduct]

theorem bilG_smul_left (W : K⟦X⟧) (c : K) (a b : Fin (w + 1) → K) :
    bilG W (c • a) b = c * bilG W a b := by
  unfold bilG; rw [smul_dotProduct, smul_eq_mul]

theorem bilG_neg_left (W : K⟦X⟧) (a b : Fin (w + 1) → K) :
    bilG W (-a) b = - bilG W a b := by
  unfold bilG; rw [neg_dotProduct]

/-- Skewness of `D` gives `ρ U_u = 0` for every `u`. -/
theorem rho_U_zero {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (u : K⟦X⟧) (x : Fin (w + 1) → K) : rhoRow w W ⬝ᵥ (S.U u *ᵥ x) = 0 := by
  have hadj := S.adj_D hW
  rw [rho_dot_eq_bilG, HeadSplit.U, Matrix.add_mulVec, bilG_add_right, ← Matrix.mulVec_mulVec]
  have h1 : bilG W (e0 w) (mulMat w u *ᵥ (S.D *ᵥ x)) =
      bilG W (coeffVec w u) (S.D *ᵥ x) := by
    rw [← bilG_mulMat, mulMat_mulVec_e0]
  have h2 : bilG W (e0 w) (mulMat w (act S.D u) *ᵥ x) = bilG W (S.D *ᵥ coeffVec w u) x := by
    rw [← bilG_mulMat, mulMat_mulVec_e0, coeffVec_act]
  rw [h1, h2, bilG_comm W (coeffVec w u), bilG_antiD hW S.D hadj, bilG_comm W x]
  ring

/-- Completion for every row of `X`: `X U_u x = 0` on `R_0 × R_0` gives `X U_u x = 0`. -/
theorem run_completion [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      X *ᵥ (S.U u *ᵥ coeffVec w x) = 0) :
    ∀ (u : K⟦X⟧) (x : Fin (w + 1) → K), X *ᵥ (S.U u *ᵥ x) = 0 := by
  intro u x
  ext r
  have hr := completion_functional hW S (fun j => X r j)
    (fun u' x' hu' hx' => by
      have := congrFun (h u' x' hu' hx') r
      exact this) u (ofVec w x)
  rw [coeffVec_ofVec] at hr
  exact hr

/-- Multiplication by `u` on a vector is multiplication by the vector on the coefficients of `u`. -/
theorem mulMat_vec_comm (u : K⟦X⟧) (y : Fin (w + 1) → K) :
    mulMat w u *ᵥ y = mulMat w (ofVec w y) *ᵥ coeffVec w u := by
  have h1 := mulMat_mulVec (m := w) u (ofVec w y)
  have h2 := mulMat_mulVec (m := w) (ofVec w y) u
  rw [coeffVec_ofVec] at h1
  rw [h1, h2, mul_comm]

/-- **`eq:kernel`.**  From the exact self identity and `X U_u = 0`, for `y = X x₀`:
`[D, M_y] v = -2 X M_y v`. -/
theorem run_kernel_eq [CharZero K] {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hself : ∀ u : K⟦X⟧, X * S.U u + S.V u * X + (2 : K) • (X * mulMat w u * X) = 0)
    (hXU : ∀ (u : K⟦X⟧) (x : Fin (w + 1) → K), X *ᵥ (S.U u *ᵥ x) = 0)
    (x₀ v : Fin (w + 1) → K) :
    S.D *ᵥ (mulMat w (ofVec w (X *ᵥ x₀)) *ᵥ v) - mulMat w (ofVec w (X *ᵥ x₀)) *ᵥ (S.D *ᵥ v) =
      -((2 : K) • (X *ᵥ (mulMat w (ofVec w (X *ᵥ x₀)) *ᵥ v))) := by
  have hv : coeffVec w (ofVec w v) = v := coeffVec_ofVec v
  have h := congrArg (fun N => N *ᵥ x₀) (hself (ofVec w v))
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hXU,
    Matrix.zero_mulVec, zero_add] at h
  rw [HeadSplit.V, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  have e1 : mulMat w (ofVec w v) *ᵥ (X *ᵥ x₀) = mulMat w (ofVec w (X *ᵥ x₀)) *ᵥ v := by
    rw [mulMat_vec_comm, hv]
  have e2 : mulMat w (act S.D (ofVec w v)) *ᵥ (X *ᵥ x₀) =
      mulMat w (ofVec w (X *ᵥ x₀)) *ᵥ (S.D *ᵥ v) := by
    rw [mulMat_vec_comm, coeffVec_act, hv]
  rw [e1, e2] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The form of `X M_y` is symmetric.**  With `y = X x₀` the operator `X M_y` is self-adjoint
for the residue form. -/
theorem run_bilG_symm [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (y : Fin (w + 1) → K)
    (hker : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w y) *ᵥ v) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (X *ᵥ (mulMat w (ofVec w y) *ᵥ v))))
    (a b : Fin (w + 1) → K) :
    bilG W (X *ᵥ (mulMat w (ofVec w y) *ᵥ a)) b =
      bilG W a (X *ᵥ (mulMat w (ofVec w y) *ᵥ b)) := by
  have hadj := S.adj_D hW
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have key : ∀ a b : Fin (w + 1) → K,
      (2 : K) * bilG W (X *ᵥ (mulMat w (ofVec w y) *ᵥ a)) b =
        bilG W (mulMat w (ofVec w y) *ᵥ a) (S.D *ᵥ b) +
          bilG W (S.D *ᵥ a) (mulMat w (ofVec w y) *ᵥ b) := by
    intro a b
    have h3 : (2 : K) • (X *ᵥ (mulMat w (ofVec w y) *ᵥ a)) =
        -(S.D *ᵥ (mulMat w (ofVec w y) *ᵥ a) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ a)) := by
      rw [hker a, neg_neg]
    rw [← bilG_smul_left, h3, bilG_neg_left, bilG_sub_left, bilG_antiD hW S.D hadj,
      bilG_mulMat W (ofVec w y) (S.D *ᵥ a) b]
    ring
  have hk1 := key a b
  have hk2 := key b a
  have c0 := bilG_comm W a (X *ᵥ (mulMat w (ofVec w y) *ᵥ b))
  have c1 := bilG_comm W (mulMat w (ofVec w y) *ᵥ b) (S.D *ᵥ a)
  have c2 := bilG_comm W (S.D *ᵥ b) (mulMat w (ofVec w y) *ᵥ a)
  apply mul_left_cancel₀ h2
  linear_combination hk1 - hk2 - 2 * c0 - c1 - c2

/-- The row `w - j` of the Gram matrix against a vector vanishing below `j`. -/
theorem gram_row_low (W : K⟦X⟧) (b : Fin (w + 1) → K) (j : ℕ) (hj : j ≤ w)
    (hb : ∀ k : Fin (w + 1), (k : ℕ) < j → b k = 0) :
    (gram w W *ᵥ b) ⟨w - j, by omega⟩ = coeff 0 W * b ⟨j, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (w + 1))]
  · simp only [gram, Matrix.of_apply]
    rw [if_pos (by omega : w - j + j ≤ w)]
    have h0 : w - (w - j) - j = 0 := by omega
    rw [h0]
  · intro k _ hk
    by_cases hkj : (k : ℕ) < j
    · rw [hb k hkj, mul_zero]
    · have hkj' : j < (k : ℕ) := by
        have : (k : ℕ) ≠ j := fun e => hk (Fin.ext (by simpa using e))
        omega
      simp only [gram, Matrix.of_apply]
      rw [if_neg (by omega : ¬ (w - j + (k : ℕ) ≤ w)), zero_mul]
  · simp

/-- A symmetric operator that kills the top `r + 1` monomials `z^w, …, z^{w-r}` has zero output in
the coordinates `0, …, r`. -/
theorem low_coords_zero {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hsymm : ∀ a b : Fin (w + 1) → K, bilG W (Z *ᵥ a) b = bilG W a (Z *ᵥ b)) (r : ℕ)
    (hr : r ≤ w)
    (hker : ∀ (l : ℕ) (hl : l ≤ r), Z *ᵥ Pi.single (⟨w - l, by omega⟩ : Fin (w + 1)) 1 = 0)
    (x : Fin (w + 1) → K) :
    ∀ (n : ℕ) (j : Fin (w + 1)), (j : ℕ) = n → n ≤ r → (Z *ᵥ x) j = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hjr
    have hjn : j = ⟨n, by omega⟩ := Fin.ext hj
    have h0 : bilG W (Pi.single (⟨w - n, by omega⟩ : Fin (w + 1)) 1) (Z *ᵥ x) = 0 := by
      rw [← hsymm, hker n hjr]
      simp [bilG]
    have h1 : bilG W (Pi.single (⟨w - n, by omega⟩ : Fin (w + 1)) 1) (Z *ᵥ x) =
        coeff 0 W * (Z *ᵥ x) ⟨n, by omega⟩ := by
      unfold bilG
      rw [single_dotProduct, one_mul]
      exact gram_row_low W (Z *ᵥ x) n (by omega) (fun k hk => ih k hk k rfl (by omega))
    rw [h1] at h0
    rw [hjn]
    have hW' : coeff 0 W ≠ 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (mul_eq_zero.mp h0).resolve_left hW'

end SkewRestorationClock.Compensation
