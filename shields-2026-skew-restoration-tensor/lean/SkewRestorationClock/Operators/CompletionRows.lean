/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/CompletionRows.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.Completion

/-!
# Completion for a row functional of `U_u`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "if a map `X` satisfies `X U_u x = 0` for `u, x ∈ R_0`, then `X U_u = 0` for all
`u`: for each pulled-back row `f^♭` of `X`, the restricted identity says exactly that `[M_f, D]`
vanishes as a form there, up to sign."

For a row functional `n = f^♭` (`f = G⁻¹ n`), the form `(u, x) ↦ n · (U_u x)` equals
`⟨u, [M_f, D] x⟩` (`row_form_eq`), so vanishing on `R_0 × R_0` forces `[M_f, D] = 0`
(`commutator_eq_zero`) and the form vanishes everywhere (`completion_functional`).  Rows of a map
with output modulo constants are treated one row at a time.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- The residue form `⟨a, b⟩ = a · (G b)`. -/
noncomputable def bilG (W : K⟦X⟧) (a b : Fin (w + 1) → K) : K := a ⬝ᵥ (gram w W *ᵥ b)

theorem bilG_comm (W : K⟦X⟧) (a b : Fin (w + 1) → K) : bilG W a b = bilG W b a := by
  unfold bilG
  calc a ⬝ᵥ gram w W *ᵥ b = (gram w W *ᵥ b) ⬝ᵥ a := dotProduct_comm _ _
    _ = (b ᵥ* (gram w W)ᵀ) ⬝ᵥ a := by rw [Matrix.vecMul_transpose]
    _ = b ⬝ᵥ (gram w W)ᵀ *ᵥ a := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = b ⬝ᵥ gram w W *ᵥ a := by rw [gram_symm]

theorem bilG_mulMat (W : K⟦X⟧) (f : K⟦X⟧) (a b : Fin (w + 1) → K) :
    bilG W (mulMat w f *ᵥ a) b = bilG W a (mulMat w f *ᵥ b) := by
  have h := gram_mul_mulMat_symm (w := w) W f
  unfold bilG
  calc (mulMat w f *ᵥ a) ⬝ᵥ gram w W *ᵥ b
      = a ⬝ᵥ ((mulMat w f)ᵀ *ᵥ (gram w W *ᵥ b)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    _ = a ⬝ᵥ (((mulMat w f)ᵀ * gram w W) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
    _ = a ⬝ᵥ (gram w W *ᵥ (mulMat w f *ᵥ b)) := by
        rw [Matrix.mulVec_mulVec]
        congr 2
        rw [Matrix.transpose_mul, gram_symm] at h
        exact h

theorem bilG_antiD {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hD : adj (gram w W) D = -D) (a b : Fin (w + 1) → K) :
    bilG W (D *ᵥ a) b = - bilG W a (D *ᵥ b) := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  have h1 : Dᵀ * gram w W = -(gram w W * D) := by
    have := congrArg (fun N => gram w W * N) hD
    simp only [adj, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul,
      Matrix.mul_neg] at this
    exact this
  unfold bilG
  calc (D *ᵥ a) ⬝ᵥ gram w W *ᵥ b = a ⬝ᵥ (Dᵀ *ᵥ (gram w W *ᵥ b)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
    _ = a ⬝ᵥ ((Dᵀ * gram w W) *ᵥ b) := by rw [Matrix.mulVec_mulVec]
    _ = - (a ⬝ᵥ (gram w W *ᵥ (D *ᵥ b))) := by
        rw [h1, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]

/-- `n · (U_u x) = ⟨u, [M_f, D] x⟩` for `n = G f`. -/
theorem row_form_eq {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (f : Fin (w + 1) → K) (u x : K⟦X⟧) :
    gram w W *ᵥ f ⬝ᵥ (S.U u *ᵥ coeffVec w x) =
      bilG W (coeffVec w u) ((mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f)) *ᵥ
        coeffVec w x) := by
  set F := ofVec w f with hF
  have hfF : coeffVec w F = f := coeffVec_ofVec f
  have hm : ∀ a b : K⟦X⟧, mulMat w a *ᵥ coeffVec w b = coeffVec w (a * b) := mulMat_mulVec
  have hD : ∀ y : K⟦X⟧, S.D *ᵥ coeffVec w y = coeffVec w (act S.D y) := fun y =>
    (coeffVec_act S.D y).symm
  have hadj := S.adj_D hW
  have lhs : gram w W *ᵥ f ⬝ᵥ (S.U u *ᵥ coeffVec w x) =
      bilG W (S.U u *ᵥ coeffVec w x) f := by
    unfold bilG
    rw [dotProduct_comm, dotProduct_comm (S.U u *ᵥ coeffVec w x)]
  have addl : ∀ a b c : Fin (w + 1) → K, bilG W (a + b) c = bilG W a c + bilG W b c := by
    intro a b c; unfold bilG; rw [add_dotProduct]
  have sub : ∀ a b c : Fin (w + 1) → K, bilG W a (b - c) = bilG W a b - bilG W a c := by
    intro a b c; unfold bilG; rw [Matrix.mulVec_sub, dotProduct_sub]
  have n1 : bilG W (S.U u *ᵥ coeffVec w x) f =
      bilG W (coeffVec w (act S.D x)) (mulMat w u *ᵥ f) +
        bilG W (coeffVec w x) (mulMat w (act S.D u) *ᵥ f) := by
    rw [HeadSplit.U, Matrix.add_mulVec, addl, ← Matrix.mulVec_mulVec, bilG_mulMat, bilG_mulMat,
      hD]
  have r1 : bilG W (coeffVec w u) (mulMat w F *ᵥ (S.D *ᵥ coeffVec w x)) =
      bilG W (coeffVec w (act S.D x)) (mulMat w u *ᵥ f) := by
    rw [← bilG_mulMat, bilG_comm, hD, ← hfF, hm, hm, mul_comm]
  have r2 : bilG W (coeffVec w u) (S.D *ᵥ (mulMat w F *ᵥ coeffVec w x)) =
      - bilG W (coeffVec w x) (mulMat w (act S.D u) *ᵥ f) := by
    have h1 := bilG_antiD hW S.D hadj (coeffVec w u) (mulMat w F *ᵥ coeffVec w x)
    have h2 : bilG W (S.D *ᵥ coeffVec w u) (mulMat w F *ᵥ coeffVec w x) =
        bilG W (coeffVec w x) (mulMat w (act S.D u) *ᵥ f) := by
      rw [← bilG_mulMat, bilG_comm, hD, ← hfF, hm, hm, mul_comm]
    linear_combination h1 - h2
  rw [lhs, n1, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub, r1, r2]
  ring

/-- If the form of a row functional `n = G f` vanishes on `R_0 × R_0`, then `[M_f, D] = 0`. -/
theorem row_commutator_eq_zero [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (f : Fin (w + 1) → K)
    (h : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      gram w W *ᵥ f ⬝ᵥ (S.U u *ᵥ coeffVec w x) = 0) :
    mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 := by
  refine commutator_eq_zero hW S.D (S.adj_D hW) (ofVec w f) ?_
  intro x y hx hy
  have := row_form_eq hW S f (ofVec w y) (ofVec w x)
  rw [h _ _ (by rwa [coeffVec_ofVec]) (by rwa [coeffVec_ofVec])] at this
  rw [coeffVec_ofVec, coeffVec_ofVec] at this
  rw [← Matrix.mulVec_mulVec]
  exact this.symm

/-- **Completion for a row functional.**  If the form `(u, x) ↦ n · (U_u x)` vanishes on
`R_0 × R_0`, it vanishes identically. -/
theorem completion_functional [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (n : Fin (w + 1) → K)
    (h : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → rhoRow w W ⬝ᵥ coeffVec w x = 0 →
      n ⬝ᵥ (S.U u *ᵥ coeffVec w x) = 0) :
    ∀ u x : K⟦X⟧, n ⬝ᵥ (S.U u *ᵥ coeffVec w x) = 0 := by
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  set f : Fin (w + 1) → K := (gram w W)⁻¹ *ᵥ n with hf
  have hn : gram w W *ᵥ f = n := by
    rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  set E := mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) with hE
  have hE0 : E = 0 := by
    refine commutator_eq_zero hW S.D (S.adj_D hW) (ofVec w f) ?_
    intro x y hx hy
    have := row_form_eq hW S f (ofVec w y) (ofVec w x)
    rw [hn, h _ _ (by rwa [coeffVec_ofVec]) (by rwa [coeffVec_ofVec])] at this
    rw [coeffVec_ofVec, coeffVec_ofVec] at this
    rw [← Matrix.mulVec_mulVec]
    exact this.symm
  intro u x
  rw [← hn, row_form_eq hW S f u x, ← hE, hE0]
  simp [bilG]

end SkewRestorationClock.Operators
