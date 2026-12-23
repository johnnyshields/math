/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.ColumnResponse

/-!
# The four-word relations and the mixed relation of the column comparison

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`lem:column-comparison`, `eq:four`, `eq:cross`, `eq:first-diagonal`).

Over a commutative ring `A`, the specialization `h = H + ξ z^u F + η z^v G` of the marked
identity (`Cfg`, `ColumnResponse`) gives, in the quotient `A[[w]]/(w^m)` (`Qm`), relations between
the normalized prefixes `z_i = V_i⁻¹ Z_i`, `y_i = V_i⁻¹ Y_i`, `x_i = V_i⁻¹ X_i` of the four words
(`Cfg.zn`, `Cfg.yn`, `Cfg.xn`): `Cfg.four_series` is `eq:four`, `Cfg.log_series` the logarithm of
the `ξ η` coefficient.  Over `K = ℤ[x_1, x_2, …]`, `four_K` is `eq:four`, `cross_K` is `eq:cross`
and `active_K` the active case of `lem:column-comparison`, as identities of the matrices `P_t^{(i)}`
(`PK`), `D_t` (`DK`) and `E_t` (`EK`).  `first_diagonal_K` is `eq:first-diagonal`.
`diff_zero_of_active` and `diff_const_of_neutral` read the `k`th diagonals of these identities.

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open Finset
open scoped Matrix

/-! ### Congruence modulo `w^m` -/

section Trunc

variable {A : Type} [CommRing A]

/-- `A[[w]]/(w^m)`. -/
noncomputable abbrev Qm (m : ℕ) (A : Type) [CommRing A] : Type :=
  PowerSeries A ⧸ Ideal.span {(PowerSeries.X : PowerSeries A) ^ m}

/-- The reduction map `A[[w]] → A[[w]]/(w^m)`. -/
noncomputable def qk (m : ℕ) : PowerSeries A →+* Qm m A := Ideal.Quotient.mk _

theorem qk_eq_iff {m : ℕ} {f g : PowerSeries A} :
    qk m f = qk m g ↔ ∀ j < m, PowerSeries.coeff j f = PowerSeries.coeff j g := by
  unfold qk
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp [sub_eq_zero]

theorem coeffVec_eq_of_qk_eq {m : ℕ} {f g : PowerSeries A} (h : qk m f = qk m g) :
    coeffVec (m := m) f = coeffVec g := by
  ext i
  exact qk_eq_iff.mp h i i.isLt

theorem qk_eq_of_coeffVec_eq {m : ℕ} {f g : PowerSeries A}
    (h : coeffVec (m := m) f = coeffVec g) : qk m f = qk m g := by
  rw [qk_eq_iff]
  intro j hj
  exact congrFun h ⟨j, hj⟩

theorem qk_X_pow_ne {m : ℕ} (j : ℕ) (hj : j < m) :
    coeffVec (m := m) ((PowerSeries.X : PowerSeries A) ^ j) = Pi.single ⟨j, hj⟩ 1 := by
  ext i
  rw [coeffVec, PowerSeries.coeff_X_pow]
  by_cases h : (i : ℕ) = j
  · have : i = ⟨j, hj⟩ := Fin.ext h
    subst this; simp
  · have : i ≠ ⟨j, hj⟩ := fun e => h (by simp [e])
    simp [h, this]

/-- A matrix is determined by its action on the vectors `coeffVec (w^j)`. -/
theorem mat_ext_of_mulVec {m : ℕ} {M M' : Mat m A}
    (h : ∀ j : ℕ, j < m → M *ᵥ coeffVec ((PowerSeries.X : PowerSeries A) ^ j) =
      M' *ᵥ coeffVec ((PowerSeries.X : PowerSeries A) ^ j)) : M = M' := by
  ext i j
  have := congrFun (h j.val j.isLt) i
  rwa [qk_X_pow_ne _ j.isLt, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this

/-- The algebra of the logarithm: from `z₁ + z₄ = z₂ + z₃`, `y₁ + y₄ = y₂ + y₃` and the `ξ η`
coefficient `x₁ + z₁ y₄ + y₁ z₄ + x₄ = x₂ + z₂ y₃ + y₂ z₃ + x₃`. -/
theorem log_identity {R : Type*} [CommRing R] {z₁ z₂ z₃ z₄ y₁ y₂ y₃ y₄ x₁ x₂ x₃ x₄ : R}
    (h2 : z₁ + z₄ = z₂ + z₃) (hy : y₁ + y₄ = y₂ + y₃)
    (h12 : x₁ + z₁ * y₄ + y₁ * z₄ + x₄ = x₂ + z₂ * y₃ + y₂ * z₃ + x₃) :
    (x₁ - z₁ * y₁) - (x₂ - z₂ * y₂) - (x₃ - z₃ * y₃) + (x₄ - z₄ * y₄) = 0 := by
  linear_combination h12 - (y₁ + y₄) * h2 - (z₂ + z₃) * hy

end Trunc

/-! ### The normalized prefixes -/

section Gen

variable {A : Type} [CommRing A] {c : Cfg A} {m N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ}

theorem Cfg.Vs_const (S : Finset ℕ) : PowerSeries.constantCoeff (c.Vs S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa [Cfg.Vs] using (c.W_zero S).1

/-- `z = V⁻¹ Z`. -/
noncomputable def Cfg.zn (S : Finset ℕ) : PowerSeries A := sinv (c.Vs S) * c.Zs S

/-- `y = V⁻¹ Y`. -/
noncomputable def Cfg.yn (S : Finset ℕ) : PowerSeries A := sinv (c.Vs S) * c.Ys S

/-- `x = V⁻¹ X`. -/
noncomputable def Cfg.xn (S : Finset ℕ) : PowerSeries A := sinv (c.Vs S) * c.Xs S

theorem Cfg.Zs_eq_mul (S : Finset ℕ) : c.Zs S = c.Vs S * c.zn S := by
  rw [Cfg.zn, ← mul_assoc, mul_sinv (c.Vs_const S), one_mul]

theorem Cfg.Ys_eq_mul (S : Finset ℕ) : c.Ys S = c.Vs S * c.yn S := by
  rw [Cfg.yn, ← mul_assoc, mul_sinv (c.Vs_const S), one_mul]

theorem Cfg.Xs_eq_mul (S : Finset ℕ) : c.Xs S = c.Vs S * c.xn S := by
  rw [Cfg.xn, ← mul_assoc, mul_sinv (c.Vs_const S), one_mul]

theorem isUnit_qk_Vs (S : Finset ℕ) : IsUnit (qk m (c.Vs S)) :=
  IsUnit.map (qk m) (isUnit_iff_exists_inv.mpr ⟨_, mul_sinv (c.Vs_const S)⟩)

variable (hc : c.Good) (hN : N = c.d * m) (hmk : c.Marked4 N S₁ S₂ S₃ S₄)

include hc hN hmk

theorem Cfg.qk_ratio : qk m (c.Vs S₁ * c.Vs S₄) = qk m (c.Vs S₂ * c.Vs S₃) :=
  qk_eq_iff.mpr fun _ hj => c.marked_rows0 hc hN hmk hj

/-- `eq:four` in series form: `z₁ + z₄ = z₂ + z₃` modulo `w^m`. -/
theorem Cfg.four_series : qk m (c.zn S₁ + c.zn S₄) = qk m (c.zn S₂ + c.zn S₃) := by
  have hP := c.qk_ratio hc hN hmk
  have h1 : qk m (c.Vs S₁ * c.Zs S₄ + c.Zs S₁ * c.Vs S₄) =
      qk m (c.Vs S₂ * c.Zs S₃ + c.Zs S₂ * c.Vs S₃) :=
    qk_eq_iff.mpr fun _ hj => c.marked_rows1 hc hN hmk hj
  have e : ∀ T₁ T₄ : Finset ℕ, c.Vs T₁ * c.Zs T₄ + c.Zs T₁ * c.Vs T₄ =
      c.Vs T₁ * c.Vs T₄ * (c.zn T₁ + c.zn T₄) := fun T₁ T₄ => by
    rw [c.Zs_eq_mul T₄, c.Zs_eq_mul T₁]; ring
  rw [e, e, map_mul (qk m) (c.Vs S₁ * c.Vs S₄), map_mul (qk m) (c.Vs S₂ * c.Vs S₃), ← hP] at h1
  have hu : IsUnit (qk m (c.Vs S₁ * c.Vs S₄)) := by
    rw [map_mul]; exact (isUnit_qk_Vs S₁).mul (isUnit_qk_Vs S₄)
  have h1' := (hu.mul_right_inj).mp h1
  simpa using h1'

/-- The `ξ η` coefficient of the marked identity, normalized:
`x₁ + z₁ y₄ + y₁ z₄ + x₄ = x₂ + z₂ y₃ + y₂ z₃ + x₃` modulo `w^m`. -/
theorem Cfg.xieta_series (huv : c.u + c.v < c.d) :
    qk m (c.xn S₁ + c.zn S₁ * c.yn S₄ + c.yn S₁ * c.zn S₄ + c.xn S₄) =
      qk m (c.xn S₂ + c.zn S₂ * c.yn S₃ + c.yn S₂ * c.zn S₃ + c.xn S₃) := by
  have hP := c.qk_ratio hc hN hmk
  have h1 : qk m (c.Vs S₁ * c.Xs S₄ + c.Zs S₁ * c.Ys S₄ + c.Ys S₁ * c.Zs S₄ +
        c.Xs S₁ * c.Vs S₄) =
      qk m (c.Vs S₂ * c.Xs S₃ + c.Zs S₂ * c.Ys S₃ + c.Ys S₂ * c.Zs S₃ + c.Xs S₂ * c.Vs S₃) :=
    qk_eq_iff.mpr fun _ hj => c.marked_rows12 hc huv hN hmk hj
  have e : ∀ T₁ T₄ : Finset ℕ, c.Vs T₁ * c.Xs T₄ + c.Zs T₁ * c.Ys T₄ + c.Ys T₁ * c.Zs T₄ +
      c.Xs T₁ * c.Vs T₄ = c.Vs T₁ * c.Vs T₄ *
        (c.xn T₁ + c.zn T₁ * c.yn T₄ + c.yn T₁ * c.zn T₄ + c.xn T₄) := fun T₁ T₄ => by
    rw [c.Zs_eq_mul T₄, c.Zs_eq_mul T₁, c.Ys_eq_mul T₄, c.Ys_eq_mul T₁, c.Xs_eq_mul T₄,
      c.Xs_eq_mul T₁]
    ring
  rw [e, e, map_mul (qk m) (c.Vs S₁ * c.Vs S₄), map_mul (qk m) (c.Vs S₂ * c.Vs S₃), ← hP] at h1
  have hu : IsUnit (qk m (c.Vs S₁ * c.Vs S₄)) := by
    rw [map_mul]; exact (isUnit_qk_Vs S₁).mul (isUnit_qk_Vs S₄)
  exact (hu.mul_right_inj).mp h1

/-- The logarithm of the `ξ η` coefficient: `∑ ± (x_i - z_i y_i) = 0` modulo `w^m`. -/
theorem Cfg.log_series (huv : c.u + c.v < c.d)
    (hy : qk m (c.yn S₁ + c.yn S₄) = qk m (c.yn S₂ + c.yn S₃)) :
    qk m (c.xn S₁ - c.zn S₁ * c.yn S₁) - qk m (c.xn S₂ - c.zn S₂ * c.yn S₂) -
      qk m (c.xn S₃ - c.zn S₃ * c.yn S₃) + qk m (c.xn S₄ - c.zn S₄ * c.yn S₄) = 0 := by
  have h2 := c.four_series hc hN hmk
  have h12 := c.xieta_series hc hN hmk huv
  simp only [map_add, map_mul, map_sub] at h2 hy h12 ⊢
  exact log_identity h2 hy h12

end Gen

/-! ### The operators `P_t^{(i)}` and their action -/

section Vec

variable {A : Type} [CommRing A]

theorem coeffVec_add {m : ℕ} (f g : PowerSeries A) :
    coeffVec (m := m) (f + g) = coeffVec f + coeffVec g := by
  ext i; simp [coeffVec]

theorem coeffVec_sub {m : ℕ} (f g : PowerSeries A) :
    coeffVec (m := m) (f - g) = coeffVec f - coeffVec g := by
  ext i; simp [coeffVec]

theorem coeffVec_smul {m : ℕ} (a : A) (f : PowerSeries A) :
    coeffVec (m := m) (a • f) = a • coeffVec f := by
  ext i; simp [coeffVec]

theorem diagMat_congr {m : ℕ} {col col' : ℕ → A} (h : ∀ j < m, col j = col' j) :
    diagMat (m := m) col = diagMat col' := by
  ext i j
  rw [diagMat, diagMat, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs
  · exact h i i.isLt
  · rfl

theorem pconj_congr_col {m : ℕ} (V H : PowerSeries A) {col col' : ℕ → A}
    (h : ∀ j < m, col j = col' j) : pconj (m := m) V col H = pconj V col' H := by
  rw [pconj, pconj, pmat, pmat, diagMat_congr h]

variable (c : Cfg A) (m : ℕ)

/-- `P_t^{(i)} = M_{V_i}⁻¹ P(C_t^{(i)}) M_{V_i}` for the word with cut set `S` at the residue
`t`. -/
noncomputable def Cfg.Pcol (S : Finset ℕ) (t : ℕ) : Mat m A := pconj (c.Vs S) (c.cbit S t) c.Hs

variable {c} {m}

theorem Cfg.zvec (hc : c.Good) (S : Finset ℕ) :
    coeffVec (m := m) (c.zn S) = c.Pcol m S c.u *ᵥ coeffVec c.F := by
  rw [Cfg.zn, ← toep_mulVec, c.resp_xi hc S, Cfg.Pcol, pconj_mulVec, mul_comm c.F]

theorem Cfg.yvec (hc : c.Good) (S : Finset ℕ) :
    coeffVec (m := m) (c.yn S) = c.Pcol m S c.v *ᵥ coeffVec c.G := by
  rw [Cfg.yn, ← toep_mulVec, c.resp_eta hc S, Cfg.Pcol, pconj_mulVec, mul_comm c.G]

theorem Cfg.xvec (hc : c.Good) (huv : c.u + c.v < c.d) (S : Finset ℕ) :
    coeffVec (m := m) (c.xn S) =
      c.Pcol m S (c.u + c.v) *ᵥ coeffVec (c.F * c.yn S + c.G * c.zn S) := by
  have e : c.F * c.Ys S + c.G * c.Zs S = c.Vs S * (c.F * c.yn S + c.G * c.zn S) := by
    rw [c.Ys_eq_mul S, c.Zs_eq_mul S]; ring
  rw [Cfg.xn, ← toep_mulVec, c.resp_xieta hc huv S, e, Cfg.Pcol, pconj_mulVec]

/-- `J = (1 - H)⁻¹`. -/
noncomputable def Cfg.Js (c : Cfg A) : PowerSeries A := sinv (1 - c.Hs)

theorem Cfg.Js_mul (hc : c.Good) : c.Js * (1 - c.Hs) = 1 :=
  sinv_mul (by simp [c.constantCoeff_Hs hc])

/-- A constant column gives `P = g M_J`, for `g ∈ {0, 1}`. -/
theorem Cfg.Pcol_const (hc : c.Good) (S : Finset ℕ) (t : ℕ) {g : A}
    (hg : ∀ j < m, c.cbit S t j = g) (h01 : g = 0 ∨ g = 1) :
    c.Pcol m S t = g • toep (m := m) c.Js := by
  unfold Cfg.Pcol
  rcases h01 with rfl | rfl
  · rw [pconj_congr_col (m := m) (col' := fun _ => (0 : A)) _ _ hg, pconj_zero, zero_smul]
  · rw [pconj_congr_col (m := m) (col' := fun _ => (1 : A)) _ _ hg,
      pconj_one (c.constantCoeff_Hs hc) (c.Vs_const S) (c.Js_mul hc), one_smul]

theorem Cfg.yvec_const (hc : c.Good) (S : Finset ℕ) {g : A}
    (hg : ∀ j < m, c.cbit S c.v j = g) (h01 : g = 0 ∨ g = 1) :
    coeffVec (m := m) (c.yn S) = g • coeffVec (c.Js * c.G) := by
  rw [c.yvec hc S, c.Pcol_const hc S c.v hg h01, Matrix.smul_mulVec, toep_mulVec]

/-- The normalized `ξ η` coefficient minus the product of the linear terms, for a word whose
column at `v` is the constant `g ∈ {0, 1}`, as an operator expression in `F` and `G`. -/
theorem Cfg.term_vec (hc : c.Good) (huv : c.u + c.v < c.d) (S : Finset ℕ) {g : A}
    (hg : ∀ j < m, c.cbit S c.v j = g) (h01 : g = 0 ∨ g = 1) :
    coeffVec (m := m) (c.xn S - c.zn S * c.yn S) =
      c.Pcol m S (c.u + c.v) *ᵥ (g • (toep (c.Js * c.G) *ᵥ coeffVec c.F) +
        toep c.G *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F)) -
      g • (toep (c.Js * c.G) *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F)) := by
  have hy := c.yvec_const hc S hg h01
  have h1 : coeffVec (m := m) (c.F * c.yn S) = g • (toep (c.Js * c.G) *ᵥ coeffVec c.F) := by
    rw [← toep_mulVec, hy, Matrix.mulVec_smul, toep_mulVec, mul_comm c.F, toep_mulVec]
  have h2 : coeffVec (m := m) (c.G * c.zn S) =
      toep c.G *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F) := by
    rw [← toep_mulVec, c.zvec hc S]
  have h3 : coeffVec (m := m) (c.zn S * c.yn S) =
      g • (toep (c.Js * c.G) *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F)) := by
    rw [← toep_mulVec, hy, Matrix.mulVec_smul, toep_mulVec, mul_comm (c.zn S),
      ← toep_mulVec (c.Js * c.G) (c.zn S), c.zvec hc S]
  rw [coeffVec_sub, h3, c.xvec hc huv S, coeffVec_add, h1, h2]

/-- The operator expression of `term_vec`:
`g P_r (M_{JG} F) + P_r (M_G (P_u F)) - g M_{JG} (P_u F)`, with `r = u + v`. -/
noncomputable def Cfg.opTerm (c : Cfg A) (m : ℕ) (S : Finset ℕ) (g : A) : Fin m → A :=
  c.Pcol m S (c.u + c.v) *ᵥ (g • (toep (c.Js * c.G) *ᵥ coeffVec c.F) +
        toep c.G *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F)) -
      g • (toep (c.Js * c.G) *ᵥ (c.Pcol m S c.u *ᵥ coeffVec c.F))

section Master

variable {N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ}

variable (hc : c.Good) (hN : N = c.d * m) (hmk : c.Marked4 N S₁ S₂ S₃ S₄)
  (huv : c.u + c.v < c.d)

variable {g₁ g₂ g₃ g₄ : A}

include hc hN hmk huv in
/-- The mixed relation of `lem:column-comparison`, before the columns are classified:
`∑ ± (g_i P_r^{(i)} M_{JG} F + P_r^{(i)} M_G P_u^{(i)} F - g_i M_{JG} P_u^{(i)} F) = 0` with signs
`+ - - +`, where `g_i ∈ {0, 1}` is the constant bit of the word `i` at `v` and
`g₁ + g₄ = g₂ + g₃`. -/
theorem Cfg.master_vec
    (h₁ : ∀ j < m, c.cbit S₁ c.v j = g₁) (h₂ : ∀ j < m, c.cbit S₂ c.v j = g₂)
    (h₃ : ∀ j < m, c.cbit S₃ c.v j = g₃) (h₄ : ∀ j < m, c.cbit S₄ c.v j = g₄)
    (b₁ : g₁ = 0 ∨ g₁ = 1) (b₂ : g₂ = 0 ∨ g₂ = 1) (b₃ : g₃ = 0 ∨ g₃ = 1) (b₄ : g₄ = 0 ∨ g₄ = 1)
    (hg : g₁ + g₄ = g₂ + g₃) :
    c.opTerm m S₁ g₁ - c.opTerm m S₂ g₂ - c.opTerm m S₃ g₃ + c.opTerm m S₄ g₄ = 0 := by
  have hy : qk m (c.yn S₁ + c.yn S₄) = qk m (c.yn S₂ + c.yn S₃) := by
    refine qk_eq_of_coeffVec_eq ?_
    rw [coeffVec_add, coeffVec_add, c.yvec_const hc S₁ h₁ b₁, c.yvec_const hc S₂ h₂ b₂,
      c.yvec_const hc S₃ h₃ b₃, c.yvec_const hc S₄ h₄ b₄, ← add_smul, ← add_smul, hg]
  have hl := c.log_series hc hN hmk huv hy
  have hq : qk m ((c.xn S₁ - c.zn S₁ * c.yn S₁) - (c.xn S₂ - c.zn S₂ * c.yn S₂) -
      (c.xn S₃ - c.zn S₃ * c.yn S₃) + (c.xn S₄ - c.zn S₄ * c.yn S₄)) = qk m 0 := by
    simp only [map_add, map_sub, map_zero]; exact hl
  have hv := coeffVec_eq_of_qk_eq hq
  have h0 : coeffVec (m := m) (0 : PowerSeries A) = 0 := by ext i; simp [coeffVec]
  rw [coeffVec_add, coeffVec_sub, coeffVec_sub, h0] at hv
  rw [c.term_vec hc huv S₁ h₁ b₁, c.term_vec hc huv S₂ h₂ b₂, c.term_vec hc huv S₃ h₃ b₃,
    c.term_vec hc huv S₄ h₄ b₄] at hv
  simpa [Cfg.opTerm] using hv

end Master

variable {N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ}

/-- `eq:four` applied to `F`: `(P_u^{(1)} + P_u^{(4)}) F = (P_u^{(2)} + P_u^{(3)}) F`. -/
theorem Cfg.four_vec (hc : c.Good) (hN : N = c.d * m) (hmk : c.Marked4 N S₁ S₂ S₃ S₄) :
    (c.Pcol m S₁ c.u + c.Pcol m S₄ c.u) *ᵥ coeffVec c.F =
      (c.Pcol m S₂ c.u + c.Pcol m S₃ c.u) *ᵥ coeffVec c.F := by
  have h := coeffVec_eq_of_qk_eq (c.four_series hc hN hmk)
  rw [coeffVec_add, coeffVec_add, c.zvec hc, c.zvec hc, c.zvec hc, c.zvec hc,
    ← Matrix.add_mulVec, ← Matrix.add_mulVec] at h
  exact h

end Vec

/-! ### Over `K = ℤ[x_1, x_2, …]` -/

noncomputable section KLevel

open SkewRibbonCoarsenings

/-- The generators `x_j = X j` for `j ≥ 1`, and `x_0 = 0`. -/
def xK (j : ℕ) : K := if j = 0 then 0 else MvPolynomial.X j

/-- The specialization data over `K` with the generators `xK`. -/
def cfgK (d u v : ℕ) (F G : PowerSeries K) : Cfg K := ⟨d, u, v, xK, F, G⟩

/-- The series `V` of the word with cut set `S`. -/
def Vk (d : ℕ) (S : Finset ℕ) : PowerSeries K :=
  PowerSeries.mk (rowSeries (gridBit d S))

/-- The series `H = ∑ x_j w^j`. -/
def Hk : PowerSeries K := PowerSeries.mk xK

/-- The series `J = (1 - H)⁻¹`. -/
def Jk : PowerSeries K := sinv (1 - Hk)

/-- The column of bits of `S` at the residue `t`, as a function of the row. -/
def colK (d : ℕ) (S : Finset ℕ) (t j : ℕ) : K := (colBit d S t j : K)

/-- `P_t^{(i)} = M_{V_i}⁻¹ P(C_t^{(i)}) M_{V_i}` for the word `S`. -/
def PK (m d : ℕ) (S : Finset ℕ) (t : ℕ) : Mat m K :=
  pconj (Vk d S) (colK d S t) Hk

theorem cfgK_good {d u v : ℕ} (hd : 0 < d) (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d)
    (huv : u ≠ v) (F G : PowerSeries K) : (cfgK d u v F G).Good :=
  ⟨hd, hu0, hu, hv0, hv, huv, by simp [cfgK, xK]⟩

theorem cfgK_Vs (d u v : ℕ) (F G : PowerSeries K) (hc : (cfgK d u v F G).Good)
    (S : Finset ℕ) : (cfgK d u v F G).Vs S = Vk d S := by
  refine PowerSeries.ext fun j => ?_
  rw [Vk, PowerSeries.coeff_mk]
  exact (cfgK d u v F G).Vs_coeff_rowSeries hc
    (fun j hj => by simp [cfgK, xK, show j ≠ 0 by omega]) S j

theorem cfgK_Hs (d u v : ℕ) (F G : PowerSeries K) : (cfgK d u v F G).Hs = Hk := rfl

theorem cfgK_Js (d u v : ℕ) (F G : PowerSeries K) : (cfgK d u v F G).Js = Jk := rfl

theorem cfgK_cbit (d u v : ℕ) (F G : PowerSeries K) (S : Finset ℕ) (t : ℕ) :
    (cfgK d u v F G).cbit S t = colK d S t := by
  funext j
  by_cases h : t + d * j ∈ S <;> simp [Cfg.cbit, colK, colBit, cfgK, h]

theorem cfgK_Pcol (d u v : ℕ) (F G : PowerSeries K) (hc : (cfgK d u v F G).Good) (m : ℕ)
    (S : Finset ℕ) (t : ℕ) : (cfgK d u v F G).Pcol m S t = PK m d S t := by
  rw [Cfg.Pcol, cfgK_Vs d u v F G hc, cfgK_cbit, cfgK_Hs, PK]

/-- `eq:marked` for the words `S₁, S₂, S₃, S₄`, in every specialization: `U₁ U₄ = U₂ U₃`. -/
def MarkedFour (N : ℕ) (S₁ S₂ S₃ S₄ : Finset ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] (h : ℕ → B) (i : ℕ), i < N →
    ∑ l ∈ range (i + 1), bdry h S₁ l * bdry h S₄ (i - l) =
      ∑ l ∈ range (i + 1), bdry h S₂ l * bdry h S₃ (i - l)

/-- `MarkedIdentity` is `MarkedFour` for the words `α, β, β*, α*`. -/
theorem markedFour_of_markedIdentity {N : ℕ} {F H : Finset ℕ} (h : MarkedIdentity N F H) :
    MarkedFour N F H (revCuts N H) (revCuts N F) := h

theorem MarkedFour.cfg {N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ} (hM : MarkedFour N S₁ S₂ S₃ S₄)
    (c : Cfg K) : c.Marked4 N S₁ S₂ S₃ S₄ := fun i hi => hM (Bd K) c.hsp i hi

variable {d m N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ}

/-- `eq:four`: `P_t^{(1)} + P_t^{(4)} = P_t^{(2)} + P_t^{(3)}` at every residue `0 < t < d`.

**Differs from the paper's route.**  The relation is stated at every residue, with `P_t^{(i)}`
built from the column of word `i`; neutrality enters only to make the differences `D_t`, `E_t`
strictly lower triangular. -/
theorem four_K (hd3 : 3 ≤ d) (hN : N = d * m) (hM : MarkedFour N S₁ S₂ S₃ S₄) {t : ℕ}
    (ht0 : 0 < t) (htd : t < d) :
    PK m d S₁ t + PK m d S₄ t = PK m d S₂ t + PK m d S₃ t := by
  obtain ⟨v, hv0, hvd, hvt⟩ : ∃ v, 0 < v ∧ v < d ∧ t ≠ v := by
    by_cases h : t = 1
    · exact ⟨2, by omega, by omega, by omega⟩
    · exact ⟨1, by omega, by omega, by omega⟩
  refine mat_ext_of_mulVec fun j _ => ?_
  have hc := cfgK_good (by omega) ht0 htd hv0 hvd hvt (PowerSeries.X ^ j) 0
  have h := Cfg.four_vec (m := m) hc hN (hM.cfg (cfgK d t v (PowerSeries.X ^ j) 0))
  rw [cfgK_Pcol d t v _ _ hc, cfgK_Pcol d t v _ _ hc, cfgK_Pcol d t v _ _ hc,
    cfgK_Pcol d t v _ _ hc] at h
  exact h

/-- The matrix of `g P_r M_{JG} + P_r M_G P_u - g M_{JG} P_u` for the word `S`, `r = u + v`. -/
def MopK (m d u v : ℕ) (G : PowerSeries K) (S : Finset ℕ) (g : K) : Mat m K :=
  g • (PK m d S (u + v) * toep (Jk * G)) + PK m d S (u + v) * toep G * PK m d S u -
    g • (toep (Jk * G) * PK m d S u)

theorem opTerm_K {d u v : ℕ} (F G : PowerSeries K) (hc : (cfgK d u v F G).Good) (m : ℕ)
    (S : Finset ℕ) (g : K) :
    (cfgK d u v F G).opTerm m S g = MopK m d u v G S g *ᵥ coeffVec F := by
  unfold Cfg.opTerm MopK
  simp only [cfgK_Pcol d u v F G hc, cfgK_Js]
  change PK m d S (u + v) *ᵥ (g • (toep (Jk * G) *ᵥ coeffVec F) +
        toep G *ᵥ (PK m d S u *ᵥ coeffVec F)) -
      g • (toep (Jk * G) *ᵥ (PK m d S u *ᵥ coeffVec F)) = _
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The mixed relation, as a matrix identity, before the columns are classified. -/
theorem master_K (hd : 0 < d) (hN : N = d * m) (hM : MarkedFour N S₁ S₂ S₃ S₄) {u v : ℕ}
    (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d) (huv : u ≠ v) (hr : u + v < d)
    (G : PowerSeries K) {g₁ g₂ g₃ g₄ : K}
    (h₁ : ∀ j < m, colK d S₁ v j = g₁) (h₂ : ∀ j < m, colK d S₂ v j = g₂)
    (h₃ : ∀ j < m, colK d S₃ v j = g₃) (h₄ : ∀ j < m, colK d S₄ v j = g₄)
    (b₁ : g₁ = 0 ∨ g₁ = 1) (b₂ : g₂ = 0 ∨ g₂ = 1) (b₃ : g₃ = 0 ∨ g₃ = 1) (b₄ : g₄ = 0 ∨ g₄ = 1)
    (hg : g₁ + g₄ = g₂ + g₃) :
    MopK m d u v G S₁ g₁ - MopK m d u v G S₂ g₂ - MopK m d u v G S₃ g₃ +
      MopK m d u v G S₄ g₄ = 0 := by
  refine mat_ext_of_mulVec fun j _ => ?_
  have hc := cfgK_good hd hu0 hu hv0 hv huv (PowerSeries.X ^ j) G
  have h := Cfg.master_vec (m := m) hc hN (hM.cfg (cfgK d u v (PowerSeries.X ^ j) G)) hr
    (fun i hi => (congrFun (cfgK_cbit d u v _ G S₁ v) i).trans (h₁ i hi))
    (fun i hi => (congrFun (cfgK_cbit d u v _ G S₂ v) i).trans (h₂ i hi))
    (fun i hi => (congrFun (cfgK_cbit d u v _ G S₃ v) i).trans (h₃ i hi))
    (fun i hi => (congrFun (cfgK_cbit d u v _ G S₄ v) i).trans (h₄ i hi)) b₁ b₂ b₃ b₄ hg
  rw [opTerm_K _ _ hc, opTerm_K _ _ hc, opTerm_K _ _ hc, opTerm_K _ _ hc,
    ← Matrix.sub_mulVec, ← Matrix.sub_mulVec, ← Matrix.add_mulVec] at h
  rw [h, Matrix.zero_mulVec]

theorem Vk_const (d : ℕ) (S : Finset ℕ) : PowerSeries.constantCoeff (Vk d S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Vk, PowerSeries.coeff_mk, rowSeries_zero]

theorem Hk_const : PowerSeries.constantCoeff Hk = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Hk, PowerSeries.coeff_mk]; simp [xK]

theorem Jk_mul : Jk * (1 - Hk) = 1 := sinv_mul (by simp [Hk_const])

/-- A constant column `g ∈ {0, 1}` gives `P = g M_J`. -/
theorem PK_const (m d : ℕ) (S : Finset ℕ) (t : ℕ) {g : K} (hg : ∀ j < m, colK d S t j = g)
    (h01 : g = 0 ∨ g = 1) : PK m d S t = g • toep (m := m) Jk := by
  unfold PK
  rcases h01 with rfl | rfl
  · rw [pconj_congr_col (m := m) (col' := fun _ => (0 : K)) _ _ hg, pconj_zero, zero_smul]
  · rw [pconj_congr_col (m := m) (col' := fun _ => (1 : K)) _ _ hg,
      pconj_one Hk_const (Vk_const d S) Jk_mul, one_smul]

/-- The bits `colBit` are `0` or `1`, as elements of `K`. -/
theorem colK_zero_or_one (d : ℕ) (S : Finset ℕ) (t j : ℕ) :
    colK d S t j = 0 ∨ colK d S t j = 1 := by
  unfold colK colBit; split_ifs <;> simp

/-- The difference `D_t = P_t^{(1)} - P_t^{(2)}`. -/
def DK (m d : ℕ) (S₁ S₂ : Finset ℕ) (t : ℕ) : Mat m K := PK m d S₁ t - PK m d S₂ t

/-- The difference `E_t = P_t^{(1)} - P_t^{(3)}`. -/
def EK (m d : ℕ) (S₁ S₃ : Finset ℕ) (t : ℕ) : Mat m K := PK m d S₁ t - PK m d S₃ t

/-- `D_t` and `E_t` are strictly lower triangular when the two columns agree. -/
theorem disp_DK {m d : ℕ} {S₁ S₂ : Finset ℕ} {t : ℕ} (h : ∀ j < m, colK d S₂ t j = colK d S₁ t j) :
    Disp 1 (DK m d S₁ S₂ t) := by
  unfold DK PK
  rw [pconj_congr_col (m := m) (V := Vk d S₂) (col' := colK d S₁ t) _ h]
  exact disp_pconj_sub_pconj Hk_const (Vk_const d S₁) (Vk_const d S₂) _

/-- `eq:first-diagonal`: if `V₁ = R V₂`, and `R_i (c_{j+i} - c_j) = 0` for `i < k`, then `D_t`
raises
the `w`-order by at least `k`, and its `k`th diagonal is `R_k (c_{j+k} - c_j)`. -/
theorem first_diagonal_K {m d : ℕ} {S₁ S₂ : Finset ℕ} {t : ℕ} (R : PowerSeries K)
    (hR : PowerSeries.constantCoeff R = 1) (hV : Vk d S₁ = R * Vk d S₂) {k : ℕ}
    (h : ∀ j < m, colK d S₂ t j = colK d S₁ t j)
    (hmin : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ t (j + i) - colK d S₁ t j) = 0) :
    Disp k (DK m d S₁ S₂ t) ∧ ∀ (i j : Fin m), i.val = j.val + k →
      DK m d S₁ S₂ t i j = PowerSeries.coeff k R * (colK d S₁ t i - colK d S₁ t j) := by
  have e : DK m d S₁ S₂ t = pconj (m := m) (R * Vk d S₂) (colK d S₁ t) Hk -
      pconj (Vk d S₂) (colK d S₁ t) Hk := by
    unfold DK PK
    rw [pconj_congr_col (m := m) (V := Vk d S₂) (col' := colK d S₁ t) _ h, hV]
  rw [e]
  exact first_diagonal Hk_const _ hR (Vk_const d S₂) (disp_commMat hmin)

theorem cross_algebra {R : Type*} [Ring R] {P₁r P₂r P₃r P₄r P₁u P₂u P₃u P₄u G : R}
    (hr : P₁r + P₄r = P₂r + P₃r) (hu : P₁u + P₄u = P₂u + P₃u) :
    P₁r * G * P₁u - P₂r * G * P₂u - P₃r * G * P₃u + P₄r * G * P₄u =
      (P₁r - P₂r) * G * (P₁u - P₃u) + (P₁r - P₃r) * G * (P₁u - P₂u) := by
  have h4r : P₄r = P₂r + P₃r - P₁r := by rw [eq_sub_iff_add_eq, add_comm]; exact hr.symm ▸ by abel
  have h4u : P₄u = P₂u + P₃u - P₁u := by rw [eq_sub_iff_add_eq, add_comm]; exact hu.symm ▸ by abel
  subst h4r h4u
  noncomm_ring

theorem scalar_comb {M : Type*} [AddCommGroup M] [Module K M] {a₁ a₂ a₃ a₄ : M}
    (h : a₁ + a₄ = a₂ + a₃) (g g' : K) :
    g • a₁ - g • a₂ - g' • a₃ + g' • a₄ = (g - g') • (a₁ - a₂) := by
  have h4 : a₄ = a₂ + a₃ - a₁ := by rw [eq_sub_iff_add_eq, add_comm]; exact h.symm ▸ by abel
  subst h4
  module

/-- `eq:cross` as a matrix identity: for a word-pair-constant column at the active residue `v`
(bits `γ` in the words `1, 2` and `γ'` in the words `3, 4`) and `r = u + v < d`, with
`β = γ - γ'`.

**Differs from the paper's route.**  The identity is stated for all `G` as an identity of matrices
(the paper's `F` is arbitrary), and `D_t`, `E_t` are the differences of the operators, without
assuming that the columns at `u` and `r` are neutral. -/
theorem cross_K (hd3 : 3 ≤ d) (hN : N = d * m) (hM : MarkedFour N S₁ S₂ S₃ S₄) {u v : ℕ}
    (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d) (huv : u ≠ v) (hr : u + v < d)
    (G : PowerSeries K) {γ γ' : K}
    (h₁ : ∀ j < m, colK d S₁ v j = γ) (h₂ : ∀ j < m, colK d S₂ v j = γ)
    (h₃ : ∀ j < m, colK d S₃ v j = γ') (h₄ : ∀ j < m, colK d S₄ v j = γ')
    (b : γ = 0 ∨ γ = 1) (b' : γ' = 0 ∨ γ' = 1) :
    (γ - γ') • (DK m d S₁ S₂ (u + v) * toep (Jk * G) - toep (Jk * G) * DK m d S₁ S₂ u) +
      EK m d S₁ S₃ (u + v) * toep G * DK m d S₁ S₂ u +
      DK m d S₁ S₂ (u + v) * toep G * EK m d S₁ S₃ u = 0 := by
  have hm := master_K (m := m) (by omega) hN hM hu0 hu hv0 hv huv hr G h₁ h₂ h₃ h₄ b b b' b' rfl
  have fr := four_K (m := m) hd3 hN hM (t := u + v) (by omega) hr
  have fu := four_K (m := m) hd3 hN hM hu0 hu
  unfold MopK at hm
  have hA := scalar_comb (g := γ) (g' := γ') (a₁ := PK m d S₁ (u + v) * toep (Jk * G))
    (a₂ := PK m d S₂ (u + v) * toep (Jk * G)) (a₃ := PK m d S₃ (u + v) * toep (Jk * G))
    (a₄ := PK m d S₄ (u + v) * toep (Jk * G)) (by simp only [← add_mul, fr])
  have hC := scalar_comb (g := γ) (g' := γ') (a₁ := toep (Jk * G) * PK m d S₁ u)
    (a₂ := toep (Jk * G) * PK m d S₂ u) (a₃ := toep (Jk * G) * PK m d S₃ u)
    (a₄ := toep (Jk * G) * PK m d S₄ u) (by simp only [← mul_add, fu])
  have hB := cross_algebra (G := toep (m := m) G) fr fu
  unfold DK EK
  rw [← mul_sub] at hC
  rw [← sub_mul] at hA
  rw [smul_sub, ← hA, ← hC]
  have hB' : (PK m d S₁ (u + v) - PK m d S₃ (u + v)) * toep G * (PK m d S₁ u - PK m d S₂ u) +
      (PK m d S₁ (u + v) - PK m d S₂ (u + v)) * toep G * (PK m d S₁ u - PK m d S₃ u) =
      PK m d S₁ (u + v) * toep G * PK m d S₁ u - PK m d S₂ (u + v) * toep G * PK m d S₂ u -
      PK m d S₃ (u + v) * toep G * PK m d S₃ u + PK m d S₄ (u + v) * toep G * PK m d S₄ u := by
    rw [hB, add_comm]
  rw [add_assoc, hB']
  convert hm using 1
  abel

theorem active_algebra {R : Type*} [Ring R] [Algebra K R] (J G JG P₁ P₂ P₃ : R)
    (e : J * G = JG) (γ γ' δ δ' : K) :
    (γ • ((δ • J) * JG) + (δ • J) * G * P₁ - γ • (JG * P₁)) -
        (γ • ((δ • J) * JG) + (δ • J) * G * P₂ - γ • (JG * P₂)) -
        (γ' • ((δ' • J) * JG) + (δ' • J) * G * P₃ - γ' • (JG * P₃)) +
        (γ' • ((δ' • J) * JG) + (δ' • J) * G * (P₂ + P₃ - P₁) -
          γ' • (JG * (P₂ + P₃ - P₁))) =
      ((δ - δ') - (γ - γ')) • (JG * (P₁ - P₂)) := by
  subst e
  simp only [smul_mul_assoc, mul_sub, mul_add, smul_sub, smul_add, mul_assoc]
  module

/-- The active case of `lem:column-comparison`: with the constant bits `γ, γ'` at `v` and `δ, δ'` at
`r = u + v` (words `1, 2` and `3, 4`), `(δ - δ' - (γ - γ')) M_{JG} D_u = 0`. -/
theorem active_K (hd3 : 3 ≤ d) (hN : N = d * m) (hM : MarkedFour N S₁ S₂ S₃ S₄) {u v : ℕ}
    (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d) (huv : u ≠ v) (hr : u + v < d)
    (G : PowerSeries K) {γ γ' δ δ' : K}
    (h₁ : ∀ j < m, colK d S₁ v j = γ) (h₂ : ∀ j < m, colK d S₂ v j = γ)
    (h₃ : ∀ j < m, colK d S₃ v j = γ') (h₄ : ∀ j < m, colK d S₄ v j = γ')
    (b : γ = 0 ∨ γ = 1) (b' : γ' = 0 ∨ γ' = 1)
    (k₁ : ∀ j < m, colK d S₁ (u + v) j = δ) (k₂ : ∀ j < m, colK d S₂ (u + v) j = δ)
    (k₃ : ∀ j < m, colK d S₃ (u + v) j = δ') (k₄ : ∀ j < m, colK d S₄ (u + v) j = δ')
    (c : δ = 0 ∨ δ = 1) (c' : δ' = 0 ∨ δ' = 1) :
    ((δ - δ') - (γ - γ')) • (toep (Jk * G) * DK m d S₁ S₂ u) = 0 := by
  have hm := master_K (m := m) (by omega) hN hM hu0 hu hv0 hv huv hr G h₁ h₂ h₃ h₄ b b b' b' rfl
  have fu := four_K (m := m) hd3 hN hM hu0 hu
  unfold MopK at hm
  rw [PK_const m d S₁ (u + v) k₁ c, PK_const m d S₂ (u + v) k₂ c, PK_const m d S₃ (u + v) k₃ c',
    PK_const m d S₄ (u + v) k₄ c'] at hm
  have h4 : PK m d S₄ u = PK m d S₂ u + PK m d S₃ u - PK m d S₁ u := by
    exact eq_sub_of_add_eq' fu
  have e : toep (m := m) Jk * toep G = toep (Jk * G) := (toep_mul _ _).symm
  rw [h4] at hm
  unfold DK
  rw [active_algebra (toep (m := m) Jk) (toep G) _ (PK m d S₁ u) (PK m d S₂ u) (PK m d S₃ u) e
    γ γ' δ δ'] at hm
  exact hm

/-! ### Reading the entries -/

theorem toep_X_pow_apply {m : ℕ} (l : ℕ) (x b : Fin m) :
    toep (m := m) ((PowerSeries.X : PowerSeries K) ^ l) x b =
      if x.val = b.val + l then 1 else 0 := by
  rw [toep_apply, PowerSeries.coeff_X_pow]
  by_cases h : b.val ≤ x.val
  · simp only [h, ↓reduceIte]
    by_cases h2 : x.val - b.val = l
    · simp [show x.val = b.val + l by omega]
    · simp [h2, show ¬ x.val = b.val + l by omega]
  · simp [h, show ¬ x.val = b.val + l by omega]

theorem mul_toep_X_pow_apply {m : ℕ} (M : Mat m K) (l : ℕ) (a b : Fin m) (hb : b.val + l < m) :
    (M * toep (m := m) ((PowerSeries.X : PowerSeries K) ^ l) : Mat m K) a b =
      M a ⟨b.val + l, hb⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨b.val + l, hb⟩ : Fin m)]
  · rw [toep_X_pow_apply]; simp
  · intro x _ hx
    have : ¬ x.val = b.val + l := fun h => hx (Fin.ext h)
    simp [toep_X_pow_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem toep_X_pow_mul_apply {m : ℕ} (M : Mat m K) (l : ℕ) (a b : Fin m) (ha : l ≤ a.val) :
    (toep (m := m) ((PowerSeries.X : PowerSeries K) ^ l) * M : Mat m K) a b =
      M ⟨a.val - l, by omega⟩ b := by
  have hm : a.val - l < m := by have := a.isLt; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨a.val - l, hm⟩ : Fin m)]
  · rw [toep_X_pow_apply]
    split_ifs with hh
    · exact one_mul _
    · exact absurd (by simp only; omega) hh
  · intro x _ hx
    have : ¬ a.val = x.val + l := by
      intro h; apply hx; apply Fin.ext; simp only; omega
    simp [toep_X_pow_apply, this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `E_t` is strictly lower triangular when the columns of the words `1` and `3` agree. -/
theorem disp_EK {m d : ℕ} {S₁ S₃ : Finset ℕ} {t : ℕ} (h : ∀ j < m, colK d S₃ t j = colK d S₁ t j) :
    Disp 1 (EK m d S₁ S₃ t) := by
  unfold EK PK
  rw [pconj_congr_col (m := m) (V := Vk d S₃) (col' := colK d S₁ t) _ h]
  exact disp_pconj_sub_pconj Hk_const (Vk_const d S₁) (Vk_const d S₃) _

theorem smul_mat_eq_zero {m : ℕ} {β : K} (hβ : β ≠ 0) {M : Mat m K} (h : β • M = 0) : M = 0 := by
  refine Matrix.ext fun a b => ?_
  have := congrFun (congrFun h a) b
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  exact (mul_eq_zero.mp this).resolve_left hβ

section Core

variable {m d N : ℕ} {S₁ S₂ S₃ S₄ : Finset ℕ} {R : PowerSeries K}

/-- If the destination `r = u + v` is active and `δ - δ' ≠ γ - γ'`, then `D_u = 0`, so the column
at `u` has no change at the shift `k`. -/
theorem diff_zero_of_active (hd3 : 3 ≤ d) (hN : N = d * m) (hM : MarkedFour N S₁ S₂ S₃ S₄)
    {u v : ℕ} (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d) (huv : u ≠ v)
    (hr : u + v < d) {γ γ' δ δ' : K}
    (h₁ : ∀ j < m, colK d S₁ v j = γ) (h₂ : ∀ j < m, colK d S₂ v j = γ)
    (h₃ : ∀ j < m, colK d S₃ v j = γ') (h₄ : ∀ j < m, colK d S₄ v j = γ')
    (b : γ = 0 ∨ γ = 1) (b' : γ' = 0 ∨ γ' = 1)
    (k₁ : ∀ j < m, colK d S₁ (u + v) j = δ) (k₂ : ∀ j < m, colK d S₂ (u + v) j = δ)
    (k₃ : ∀ j < m, colK d S₃ (u + v) j = δ') (k₄ : ∀ j < m, colK d S₄ (u + v) j = δ')
    (c : δ = 0 ∨ δ = 1) (c' : δ' = 0 ∨ δ' = 1) (hβ : (δ - δ') - (γ - γ') ≠ 0)
    (hR0 : PowerSeries.constantCoeff R = 1) (hV : Vk d S₁ = R * Vk d S₂) {k : ℕ}
    (hRk : PowerSeries.coeff k R ≠ 0)
    (hu12 : ∀ j < m, colK d S₂ u j = colK d S₁ u j)
    (hmin : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ u (j + i) - colK d S₁ u j) = 0) {j : ℕ} (hj : j + k < m) :
    colK d S₁ u (j + k) = colK d S₁ u j := by
  have h := active_K hd3 hN hM hu0 hu hv0 hv huv hr (1 - Hk) h₁ h₂ h₃ h₄ b b' k₁ k₂ k₃ k₄ c c'
  rw [Jk_mul, show (1 : PowerSeries K) = 1 from rfl] at h
  have h1 : toep (m := m) (1 : PowerSeries K) = 1 := toep_one
  rw [h1, one_mul] at h
  have hD := smul_mat_eq_zero hβ h
  obtain ⟨-, hdiag⟩ := first_diagonal_K (m := m) R hR0 hV hu12 hmin
  have := hdiag ⟨j + k, hj⟩ ⟨j, by omega⟩ rfl
  rw [hD, Matrix.zero_apply] at this
  have h2 := (mul_eq_zero.mp this.symm).resolve_left hRk
  exact sub_eq_zero.mp h2 |> fun e => e

/-- If the destination `r = u + v` is neutral, the `k`th diagonals of `D_r` and `D_u` agree
(`eq:cross`, row `j + l + k`), so the bit change at shift `k` in the column `u + v`, row `j + l`,
equals the one in the column `u`, row `j`. -/
theorem diff_transfer_of_neutral (hd3 : 3 ≤ d) (hN : N = d * m)
    (hM : MarkedFour N S₁ S₂ S₃ S₄) {u v : ℕ} (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d)
    (huv : u ≠ v) (hr : u + v < d) {γ γ' : K}
    (h₁ : ∀ j < m, colK d S₁ v j = γ) (h₂ : ∀ j < m, colK d S₂ v j = γ)
    (h₃ : ∀ j < m, colK d S₃ v j = γ') (h₄ : ∀ j < m, colK d S₄ v j = γ')
    (b : γ = 0 ∨ γ = 1) (b' : γ' = 0 ∨ γ' = 1) (hβ : γ - γ' ≠ 0)
    (hR0 : PowerSeries.constantCoeff R = 1) (hV : Vk d S₁ = R * Vk d S₂) {k : ℕ}
    (hRk : PowerSeries.coeff k R ≠ 0)
    (hu12 : ∀ j < m, colK d S₂ u j = colK d S₁ u j)
    (hu13 : ∀ j < m, colK d S₃ u j = colK d S₁ u j)
    (hr12 : ∀ j < m, colK d S₂ (u + v) j = colK d S₁ (u + v) j)
    (hr13 : ∀ j < m, colK d S₃ (u + v) j = colK d S₁ (u + v) j)
    (hminu : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ u (j + i) - colK d S₁ u j) = 0)
    (hminr : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ (u + v) (j + i) - colK d S₁ (u + v) j) = 0)
    {j l : ℕ} (hjl : j + l + k < m) :
    colK d S₁ (u + v) (j + l + k) - colK d S₁ (u + v) (j + l) =
      colK d S₁ u (j + k) - colK d S₁ u j := by
  set G : PowerSeries K := (1 - Hk) * PowerSeries.X ^ l with hG
  have hJG : Jk * G = PowerSeries.X ^ l := by rw [hG, ← mul_assoc, Jk_mul, one_mul]
  have hX := cross_K hd3 hN hM hu0 hu hv0 hv huv hr G h₁ h₂ h₃ h₄ b b'
  rw [hJG] at hX
  obtain ⟨hDu, hdu⟩ := first_diagonal_K (m := m) R hR0 hV hu12 hminu
  obtain ⟨hDr, hdr⟩ := first_diagonal_K (m := m) R hR0 hV hr12 hminr
  have hEu := disp_EK (m := m) hu13
  have hEr := disp_EK (m := m) hr13
  have hGl : Disp l (toep (m := m) G) := by
    refine disp_toep fun i hi => ?_
    rw [hG, PowerSeries.coeff_mul_X_pow']
    simp only [show ¬ l ≤ i by omega, ↓reduceIte]
  have ha : j + l + k < m := hjl
  have e := congrFun (congrFun hX ⟨j + l + k, ha⟩) ⟨j, by omega⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
    smul_eq_mul] at e
  rw [mul_toep_X_pow_apply _ _ _ _ (by simp only; omega),
    toep_X_pow_mul_apply _ _ _ _ (by simp only; omega)] at e
  have z1 : (EK m d S₁ S₃ (u + v) * toep G * DK m d S₁ S₂ u : Mat m K) ⟨j + l + k, ha⟩
      ⟨j, by omega⟩ = 0 :=
    (Disp.mul (Disp.mul hEr hGl) hDu) _ _ (by simp only; omega)
  have z2 : (DK m d S₁ S₂ (u + v) * toep G * EK m d S₁ S₃ u : Mat m K) ⟨j + l + k, ha⟩
      ⟨j, by omega⟩ = 0 :=
    (Disp.mul (Disp.mul hDr hGl) hEu) _ _ (by simp only; omega)
  rw [z1, z2, add_zero, add_zero] at e
  have e1 := (mul_eq_zero.mp e).resolve_left hβ
  have h1 := hdr ⟨j + l + k, ha⟩ ⟨j + l, by omega⟩ rfl
  have h2 := hdu ⟨j + k, by omega⟩ ⟨j, by omega⟩ rfl
  have eqD : DK m d S₁ S₂ u ⟨j + l + k - l, by omega⟩ ⟨j, by omega⟩ =
      DK m d S₁ S₂ u ⟨j + k, by omega⟩ ⟨j, by omega⟩ := by
    have hfin : (⟨j + l + k - l, by omega⟩ : Fin m) = ⟨j + k, by omega⟩ :=
      Fin.ext (show j + l + k - l = j + k by omega)
    rw [hfin]
  have e3 := sub_eq_zero.mp e1
  have e4 := h1.symm.trans (e3.trans (eqD.trans h2))
  exact mul_left_cancel₀ hRk e4

/-- If the destination `r = u + v` is neutral, the bit change at shift `k` in the column `u` is the
same in every row. -/
theorem diff_const_of_neutral (hd3 : 3 ≤ d) (hN : N = d * m)
    (hM : MarkedFour N S₁ S₂ S₃ S₄) {u v : ℕ} (hu0 : 0 < u) (hu : u < d) (hv0 : 0 < v) (hv : v < d)
    (huv : u ≠ v) (hr : u + v < d) {γ γ' : K}
    (h₁ : ∀ j < m, colK d S₁ v j = γ) (h₂ : ∀ j < m, colK d S₂ v j = γ)
    (h₃ : ∀ j < m, colK d S₃ v j = γ') (h₄ : ∀ j < m, colK d S₄ v j = γ')
    (b : γ = 0 ∨ γ = 1) (b' : γ' = 0 ∨ γ' = 1) (hβ : γ - γ' ≠ 0)
    (hR0 : PowerSeries.constantCoeff R = 1) (hV : Vk d S₁ = R * Vk d S₂) {k : ℕ}
    (hRk : PowerSeries.coeff k R ≠ 0)
    (hu12 : ∀ j < m, colK d S₂ u j = colK d S₁ u j)
    (hu13 : ∀ j < m, colK d S₃ u j = colK d S₁ u j)
    (hr12 : ∀ j < m, colK d S₂ (u + v) j = colK d S₁ (u + v) j)
    (hr13 : ∀ j < m, colK d S₃ (u + v) j = colK d S₁ (u + v) j)
    (hminu : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ u (j + i) - colK d S₁ u j) = 0)
    (hminr : ∀ i j : ℕ, i < k → j + i < m →
      PowerSeries.coeff i R * (colK d S₁ (u + v) (j + i) - colK d S₁ (u + v) j) = 0)
    {j : ℕ} (hj : j + k < m) :
    colK d S₁ u (j + k) - colK d S₁ u j = colK d S₁ u (0 + k) - colK d S₁ u 0 := by
  have t := fun j l (hjl : j + l + k < m) =>
    diff_transfer_of_neutral hd3 hN hM hu0 hu hv0 hv huv hr h₁ h₂ h₃ h₄ b b' hβ hR0 hV hRk hu12
      hu13 hr12 hr13 hminu hminr hjl
  have e1 := t j 0 (by omega)
  have e2 := t 0 j (by omega)
  rw [Nat.add_zero] at e1
  rw [Nat.zero_add, Nat.zero_add] at e2
  rw [← e1, e2]
  simp

end Core

end KLevel

end Grid

end SkewRibbonFourier
