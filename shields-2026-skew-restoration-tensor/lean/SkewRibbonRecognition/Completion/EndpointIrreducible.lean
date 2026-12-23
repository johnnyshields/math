-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EndpointIrreducible.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EndpointIrreducible.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EndpointIrreducible.lean (dependency closure of the cell admission)
import SkewGluing.Irreducibility
import SkewCofactorIndependence.ConnectedIrreducibility
import SkewCoframeRigidity.RowDegreeCoherent
import SkewRibbonRecognition.Endpoints.LambdaBridge

/-!
# Irreducibility of the endpoint polynomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint scalars and ordinary reflection"
(`app:endpoints`, `rt:endpoint-product`, the first assertion): for a connected diagram of at least
two rows the left endpoint polynomial `P_L(D; z) = ∑ᵢ C_{i,m} z^{N - xᵢ}` is irreducible over the
moment field.

The polynomial ring `Λ[z]` is `MvPolynomial (Option ℕ+) ℚ`, with `z` the variable `none`.  For
beta lists `a`, `b` of a connected diagram, `em a b` is the Jacobi--Trudi matrix with its last
column replaced by `z^{a₀ - aᵢ}`; its determinant is `P_L` (`ψ_det_genEM`).

* `coeff_ψ_det_genEM`: the coefficient of `z^{eᵢ}` is the cofactor `C_{i,last}`.
* `adj_last_ne_zero`: every cofactor `C_{i,last}` of a connected diagram is nonzero.
* `not_dvd_of_zfree`: no nonunit free of `z` divides `P_L` (primitivity): such a divisor would
  divide every `C_{i,m}`, hence `s_D`, and the corner `a = C_{1,m}`.
* `em_irreducible`: `P_L` is irreducible, by induction on the rows: `P_L` is linear in the letter
  `h_H`, `H = x₁ - y_{m-1}`, with coefficient the cofactor `C`; a common factor of `P_L` and `C`
  divides, by Desnanot--Jacobi on the first and last rows and the last two columns, the endpoint
  polynomial `T` of the prefix, which is irreducible by induction and involves a letter absent
  from `C`.

Sorry-free.
-/

namespace SkewRibbonRecognition.EndpointPoly

open SkewGluing MvPolynomial Matrix

/-- `Λ[z]`, with `z = X none`. -/
abbrev Rz : Type := MvPolynomial (Option ℕ+) ℚ

/-- The inclusion `Λ → Λ[z]`. -/
noncomputable def ι : Lambda →ₐ[ℚ] Rz := rename some

/-- The identification `Λ[z] ≃ Λ[X]`. -/
noncomputable def ψ : Rz ≃ₐ[ℚ] Polynomial Lambda := optionEquivLeft ℚ ℕ+

theorem ψ_ι (p : Lambda) : ψ (ι p) = Polynomial.C p := by
  have : (ψ : Rz →ₐ[ℚ] Polynomial Lambda).comp ι =
      (IsScalarTower.toAlgHom ℚ Lambda (Polynomial Lambda)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [ψ, ι, optionEquivLeft_X_some]
  exact congrArg (fun f : Lambda →ₐ[ℚ] Polynomial Lambda => f p) this

theorem ψ_z : ψ (X none) = Polynomial.X := optionEquivLeft_X_none ℚ ℕ+

theorem ι_injective : Function.Injective ι := rename_injective _ (Option.some_injective _)

variable {k : ℕ}

/-- The Jacobi--Trudi matrix with its last column replaced by `z^{eᵢ}`. -/
noncomputable def genEM (a b : Fin (k + 1) → ℤ) (e : Fin (k + 1) → ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) Rz :=
  ((jtMatrix a b).map ι).updateCol (Fin.last k) (fun i => X none ^ e i)

/-- The endpoint matrix: last column `z^{a₀ - aᵢ}`. -/
noncomputable def em (a b : Fin (k + 1) → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) Rz :=
  genEM a b fun i => (a 0 - a i).toNat

theorem det_genEM (a b : Fin (k + 1) → ℤ) (e : Fin (k + 1) → ℕ) :
    (genEM a b e).det = ∑ i, ι (adjugate (jtMatrix a b) (Fin.last k) i) * X none ^ e i := by
  unfold genEM
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
  have h := ι.map_adjugate (jtMatrix a b)
  have e1 : (jtMatrix a b).map ι = ι.mapMatrix (jtMatrix a b) := rfl
  rw [e1, ← h]
  rfl

theorem ψ_det_genEM (a b : Fin (k + 1) → ℤ) (e : Fin (k + 1) → ℕ) :
    ψ (genEM a b e).det =
      ∑ i, Polynomial.C (adjugate (jtMatrix a b) (Fin.last k) i) * Polynomial.X ^ e i := by
  rw [det_genEM, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, ψ_ι, ψ_z]

theorem coeff_ψ_det_genEM (a b : Fin (k + 1) → ℤ) {e : Fin (k + 1) → ℕ}
    (he : Function.Injective e) (i₁ : Fin (k + 1)) :
    (ψ (genEM a b e).det).coeff (e i₁) = adjugate (jtMatrix a b) (Fin.last k) i₁ := by
  rw [ψ_det_genEM, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₁]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hi (he h).symm)]
  · simp

theorem genEM_det_ne_zero (a b : Fin (k + 1) → ℤ) {e : Fin (k + 1) → ℕ}
    (he : Function.Injective e) {i₁ : Fin (k + 1)}
    (h : adjugate (jtMatrix a b) (Fin.last k) i₁ ≠ 0) : (genEM a b e).det ≠ 0 := by
  intro h0
  apply h
  rw [← coeff_ψ_det_genEM a b he i₁, h0, map_zero, Polynomial.coeff_zero]

/-! ### Admissible beta lists -/

/-- Beta lists of a connected diagram. -/
structure Adm (a b : Fin (k + 1) → ℤ) : Prop where
  a_anti : StrictAnti a
  b_anti : StrictAnti b
  lt : ∀ i, b i < a i
  conn : ∀ j : Fin k, b j.castSucc ≤ a j.succ

theorem Adm.e_injective {a b : Fin (k + 1) → ℤ} (h : Adm a b) :
    Function.Injective fun i => (a 0 - a i).toNat := by
  intro i j hij
  have hi := h.a_anti.antitone (Fin.zero_le i)
  have hj := h.a_anti.antitone (Fin.zero_le j)
  have : a i = a j := by simp only at hij; omega
  exact h.a_anti.injective this

/-- The beta diagram of admissible lists. -/
def Adm.beta {a b : Fin (k + 1) → ℤ} (h : Adm a b) : SkewCofactorIndependence.BetaDiagram (k + 1)
    where
  row := a
  col := b
  row_strictAnti := h.a_anti
  col_strictAnti := h.b_anti
  row_nonempty := h.lt

theorem Adm.beta_connected {a b : Fin (k + 1) → ℤ} (h : Adm a b) : h.beta.Connected := by
  refine ⟨Nat.succ_pos k, fun i hi => ?_⟩
  set j : Fin k := ⟨i.val, by omega⟩
  have e1 : (⟨i.val + 1, hi⟩ : Fin (k + 1)) = j.succ := rfl
  have e2 : i = j.castSucc := rfl
  change b i ≤ a ⟨i.val + 1, hi⟩
  rw [e1, e2]
  exact h.conn j

theorem Adm.beta_schur {a b : Fin (k + 1) → ℤ} (h : Adm a b) :
    h.beta.schur = (jtMatrix a b).det := by
  rw [← Endpoints.schurOf_lambda]
  rfl

theorem Adm.beta_corner {a b : Fin (k + 1) → ℤ} (h : Adm a b) :
    h.beta.cornerPolynomial = (jtMatrix (a ∘ Fin.succ) (b ∘ Fin.castSucc)).det := by
  unfold SkewCofactorIndependence.BetaDiagram.cornerPolynomial
    SkewCofactorIndependence.BetaDiagram.cornerBoard SkewCofactorIndependence.betaBoard
  congr 1
  ext i j
  simp only [Matrix.of_apply, jtMatrix, Function.comp_apply, Endpoints.complete_eq_hh]
  rfl

/-- **Every cofactor `C_{i,last}` of a connected diagram is nonzero.** -/
theorem adj_last_ne_zero {a b : Fin (k + 1) → ℤ} (h : Adm a b) (i : Fin (k + 1)) :
    adjugate (jtMatrix a b) (Fin.last k) i ≠ 0 := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, jtMatrix_submatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  refine det_jtMatrix_ne_zero (h.a_anti.comp_strictMono (Fin.strictMono_succAbove i))
    (h.b_anti.comp_strictMono Fin.strictMono_castSucc) fun j => ?_
  simp only [Function.comp_apply]
  by_cases hj : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]; exact (h.lt _).le
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hj)]; exact h.conn j

theorem adj_last_zero {a b : Fin (k + 1) → ℤ} :
    adjugate (jtMatrix a b) (Fin.last k) 0 =
      (-1) ^ (k : ℕ) * (jtMatrix (a ∘ Fin.succ) (b ∘ Fin.castSucc)).det := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, Fin.succAbove_zero,
    jtMatrix_submatrix, Fin.val_zero, Fin.val_last, zero_add]

/-- The determinant is the expansion along the last column. -/
theorem det_eq_sum_adj_last (a b : Fin (k + 1) → ℤ) :
    (jtMatrix a b).det = ∑ i, adjugate (jtMatrix a b) (Fin.last k) i * jtMatrix a b i (Fin.last k)
    := by
  have := congrFun (congrFun (adjugate_mul (jtMatrix a b)) (Fin.last k)) (Fin.last k)
  rw [Matrix.mul_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
  exact this.symm

/-! ### Primitivity -/

/-- **No nonunit of `Λ` divides every coefficient of `P_L`**: it would divide `s_D` and the corner,
which connected primality forbids. -/
theorem not_dvd_coeffs {a b : Fin (k + 1) → ℤ} (h : Adm a b) {g : Lambda} (hg : ¬ IsUnit g)
    (hdvd : ∀ i, g ∣ adjugate (jtMatrix a b) (Fin.last k) i) : False := by
  have hD : g ∣ (jtMatrix a b).det := by
    rw [det_eq_sum_adj_last]
    exact Finset.dvd_sum fun i _ => (hdvd i).mul_right _
  have hirr : Irreducible (jtMatrix a b).det := by
    rw [← h.beta_schur]; exact h.beta.schur_irreducible h.beta_connected
  obtain ⟨u, hu⟩ := hD
  have hu' : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hg
  have hdc : (jtMatrix a b).det ∣ adjugate (jtMatrix a b) (Fin.last k) 0 := by
    rw [hu]
    exact (hu'.mul_right_dvd).mpr (hdvd 0)
  rw [adj_last_zero] at hdc
  apply SkewCoframeRigidity.Coframe.schur_not_dvd_cornerPolynomial h.beta h.beta_connected
  rw [h.beta_schur, h.beta_corner]
  have hu1 : IsUnit ((-1 : Lambda) ^ (k : ℕ)) := (isUnit_one.neg).pow _
  exact (hu1.dvd_mul_left).mp hdc

/-- **Primitivity of `P_L`.**  A nonunit of `Λ[z]` free of `z` does not divide `P_L`. -/
theorem not_dvd_of_zfree {a b : Fin (k + 1) → ℤ} (h : Adm a b) {f : Rz} (hf : ¬ IsUnit f)
    (hz : none ∉ f.vars) (hdvd : f ∣ (em a b).det) : False := by
  obtain ⟨g, rfl⟩ : ∃ g, ι g = f := by
    refine exists_rename_eq_of_vars_subset_range f some (Option.some_injective _) ?_
    intro v hv
    rcases v with _ | v
    · exact absurd hv hz
    · exact ⟨v, rfl⟩
  have hg : ¬ IsUnit g := fun hu => hf (hu.map ι)
  have hC : Polynomial.C g ∣ ψ (em a b).det := by
    rw [← ψ_ι]; exact map_dvd ψ hdvd
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hC
  refine not_dvd_coeffs h hg fun i => ?_
  have := hC ((a 0 - a i).toNat)
  rwa [em, coeff_ψ_det_genEM a b h.e_injective i] at this

/-- `z` does not divide `P_L`: its constant term is the corner. -/
theorem z_not_dvd {a b : Fin (k + 1) → ℤ} (h : Adm a b) : ¬ X none ∣ (em a b).det := by
  intro hd
  have h1 : Polynomial.X ∣ ψ (em a b).det := by rw [← ψ_z]; exact map_dvd ψ hd
  rw [Polynomial.X_dvd_iff] at h1
  have h2 := coeff_ψ_det_genEM a b h.e_injective 0
  simp only [sub_self, Int.toNat_zero] at h2
  rw [em] at h1
  exact adj_last_ne_zero h 0 (h2 ▸ h1)

/-! ### Irreducibility of a polynomial linear in one letter -/

theorem notMem_vars_of_mem_supported' {p : Rz} {L : Option ℕ+}
    (hp : p ∈ supported ℚ {k : Option ℕ+ | k ≠ L}) : L ∉ p.vars := fun h => by
  have := (mem_supported.mp hp) (Finset.mem_coe.mpr h)
  exact this rfl

/-- `irreducible_of_linear` over `Λ[z]`. -/
theorem irreducible_of_linear' {L : Option ℕ+} {s r D : Rz}
    (hs : s ∈ supported ℚ {k : Option ℕ+ | k ≠ L}) (hr : r ∈ supported ℚ {k | k ≠ L})
    (hD : D = s * X L + r) (hD0 : D ≠ 0) (hDu : ¬ IsUnit D)
    (hkey : ∀ f : Rz, Irreducible f → L ∉ f.vars → f ∣ D → f ∣ s → False) :
    Irreducible D := by
  have hfree : ∀ b : Rz, b ∣ D → ¬ IsUnit b → b.degreeOf L = 0 → False := by
    intro b hbD hbu hb0
    obtain ⟨c, hc⟩ := hbD
    have hb : b ≠ 0 := left_ne_zero_of_mul (hc ▸ hD0)
    obtain ⟨f, hf, hfb⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
    obtain ⟨e, he⟩ := hfb
    have hf0 : f ≠ 0 := hf.ne_zero
    have he0 : e ≠ 0 := right_ne_zero_of_mul (he ▸ hb)
    have hfL : f.degreeOf L = 0 := by
      have := degreeOf_mul_eq (n := L) hf0 he0
      rw [← he, hb0] at this
      omega
    have hfvars : L ∉ f.vars := fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) hfL
    have hfD : f ∣ D := ⟨e * c, by rw [hc, he, mul_assoc]⟩
    refine hkey f hf hfvars hfD ?_
    obtain ⟨g, hg⟩ := hfD
    have hd := congrArg (pderiv L) hg
    rw [Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hfvars] at hd
    have hds : pderiv L D = s := by
      rw [hD, map_add, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars
        (notMem_vars_of_mem_supported' hs), pderiv_eq_zero_of_notMem_vars
        (notMem_vars_of_mem_supported' hr)]
      simp
    rw [hds] at hd
    refine ⟨pderiv L g, ?_⟩
    rw [hd]
    simp
  rw [irreducible_iff]
  refine ⟨hDu, fun a b hab => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hau, hbu⟩ := hcon
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hD0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hD0)
  have hsum := degreeOf_mul_eq (n := L) ha0 hb0
  rw [← hab] at hsum
  have hsL : s.degreeOf L = 0 := by
    by_contra h
    exact notMem_vars_of_mem_supported' hs (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hrL : r.degreeOf L = 0 := by
    by_contra h
    exact notMem_vars_of_mem_supported' hr (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hDdeg : D.degreeOf L ≤ 1 := by
    rw [hD]
    refine (degreeOf_add_le _ _ _).trans (max_le ?_ (by omega))
    refine (degreeOf_mul_le _ _ _).trans ?_
    simp [hsL]
  by_cases hbd : b.degreeOf L = 0
  · exact hfree b ⟨a, by rw [hab, mul_comm]⟩ hbu hbd
  · exact hfree a ⟨b, hab⟩ hau (by omega)

/-! ### Supports -/

theorem ι_mem_supported {p : Lambda} {H : ℕ+} (hp : p ∈ supported ℚ {k : ℕ+ | k ≠ H}) :
    ι p ∈ supported ℚ {k : Option ℕ+ | k ≠ some H} := by
  classical
  rw [mem_supported] at hp ⊢
  intro v hv
  have := vars_rename some p (Finset.mem_coe.mp hv)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp this
  have := hp (Finset.mem_coe.mpr hu)
  intro h
  exact this (Option.some_injective _ h)

theorem z_pow_mem_supported (e : ℕ) (H : ℕ+) :
    (X none : Rz) ^ e ∈ supported ℚ {k : Option ℕ+ | k ≠ some H} :=
  Subalgebra.pow_mem _ ((X_mem_supported (R := ℚ)).2 (by simp)) _

theorem det_mem_supported' {n : ℕ} (S : Subalgebra ℚ Rz) (M : Matrix (Fin n) (Fin n) Rz)
    (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact Subalgebra.prod_mem _ fun i _ => h _ _

/-- A divisor of a nonzero element free of `z` is free of `z`. -/
theorem zfree_of_dvd_ι {f : Rz} {g : Lambda} (hg : g ≠ 0) (hd : f ∣ ι g) : none ∉ f.vars := by
  obtain ⟨u, hu⟩ := hd
  have hg' : ι g ≠ 0 := fun h => hg (ι_injective (h.trans (map_zero ι).symm))
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hu ▸ hg')
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hg')
  have h1 := degreeOf_mul_eq (n := none) hf0 hu0
  rw [← hu] at h1
  have h2 : (ι g).degreeOf none = 0 := by
    by_contra h
    have := mem_vars_iff_degreeOf_ne_zero.mpr h
    have := vars_rename some g this
    simp at this
  intro hv
  have := mem_vars_iff_degreeOf_ne_zero.mp hv
  omega

/-! ### The rotation of the columns -/

/-- `rot 0 = last`, `rot (j + 1) = j`. -/
def rot (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm

theorem rot_zero (n : ℕ) : rot n 0 = Fin.last n := by
  rw [rot, Equiv.symm_apply_eq, finRotate_last]

theorem rot_succ {n : ℕ} (j : Fin n) : rot n j.succ = j.castSucc := by
  rw [rot, Equiv.symm_apply_eq, finRotate_succ_apply, Fin.coeSucc_eq_succ]

theorem em_apply (a b : Fin (k + 1) → ℤ) (i c : Fin (k + 1)) :
    em a b i c = if c = Fin.last k then X none ^ (a 0 - a i).toNat else ι (hh (a i - b c)) := by
  unfold em genEM
  rw [updateCol_apply]
  split_ifs <;> rfl

theorem det_em_one (a b : Fin (0 + 1) → ℤ) : (em a b).det = 1 := by
  rw [Matrix.det_fin_one, em_apply, if_pos (Fin.ext (by simp))]
  simp

/-! ### The rotated endpoint matrix and its four corner minors -/

section Corners

variable {m : ℕ} (a b : Fin (m + 2) → ℤ)

/-- The endpoint matrix with its last column moved to the front. -/
noncomputable def emR : Matrix (Fin (m + 2)) (Fin (m + 2)) Rz := (em a b).submatrix id (rot (m + 1))

theorem det_emR : (emR a b).det = Equiv.Perm.sign (rot (m + 1)) * (em a b).det :=
  det_permute' _ _

theorem rot_ne_last (j : Fin (m + 1)) : rot (m + 1) j.succ ≠ Fin.last (m + 1) := by
  rw [rot_succ]; exact Fin.castSucc_ne_last j

theorem emR_A00 : (emR a b).submatrix Fin.succ Fin.succ =
    (jtMatrix (a ∘ Fin.succ) (b ∘ Fin.castSucc)).map ι := by
  ext i j
  simp only [emR, submatrix_apply, id, em_apply, rot_succ, map_apply, jtMatrix, of_apply,
    Function.comp_apply, if_neg (Fin.castSucc_ne_last j)]

theorem emR_Al0 : (emR a b).submatrix Fin.castSucc Fin.succ =
    (jtMatrix (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).map ι := by
  ext i j
  simp only [emR, submatrix_apply, id, em_apply, rot_succ, map_apply, jtMatrix, of_apply,
    Function.comp_apply, if_neg (Fin.castSucc_ne_last j)]

theorem emR_All : (emR a b).submatrix Fin.castSucc Fin.castSucc =
    (em (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).submatrix id (rot m) := by
  ext i j
  simp only [emR, submatrix_apply, id]
  induction j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, rot_zero, rot_zero, em_apply, em_apply, if_pos rfl, if_pos rfl]
    simp
  | succ j =>
    rw [← Fin.succ_castSucc, rot_succ, rot_succ, em_apply, em_apply,
      if_neg (Fin.castSucc_ne_last _), if_neg (Fin.castSucc_ne_last _)]
    rfl

theorem emR_A0l : (emR a b).submatrix Fin.succ Fin.castSucc =
    (genEM (a ∘ Fin.succ) (b ∘ Fin.castSucc) fun i => (a 0 - a i.succ).toNat).submatrix id
      (rot m) := by
  ext i j
  simp only [emR, submatrix_apply, id]
  induction j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, rot_zero, rot_zero, em_apply, if_pos rfl]
    simp [genEM]
  | succ j =>
    rw [← Fin.succ_castSucc, rot_succ, rot_succ, em_apply, if_neg (Fin.castSucc_ne_last _)]
    simp only [genEM, updateCol_apply, if_neg (Fin.castSucc_ne_last j), map_apply, jtMatrix,
      of_apply, Function.comp_apply]

end Corners

/-! ### The letter `h_H` -/

section Decomp

variable {m : ℕ} {a b : Fin (m + 2) → ℤ}

theorem rot_last (n : ℕ) : rot (n + 1) (Fin.last (n + 1)) = (Fin.last n).castSucc := by
  rw [← Fin.succ_last, rot_succ]

/-- `H = a₀ - b_m`, the largest label off the last column. -/
noncomputable def topH (h : Adm a b) : ℕ+ :=
  ⟨(a 0 - b (Fin.last m).castSucc).toNat, by
    have h1 := h.lt (Fin.last m).castSucc
    have h2 := h.a_anti.antitone (Fin.zero_le (Fin.last m).castSucc)
    omega⟩

theorem topH_val (h : Adm a b) : (((topH h : ℕ+) : ℕ) : ℤ) = a 0 - b (Fin.last m).castSucc := by
  have h1 := h.lt (Fin.last m).castSucc
  have h2 := h.a_anti.antitone (Fin.zero_le (Fin.last m).castSucc)
  simp only [topH, PNat.mk_coe]
  omega

theorem emR_zero_last (h : Adm a b) : emR a b 0 (Fin.last (m + 1)) = X (some (topH h)) := by
  simp only [emR, submatrix_apply, id, rot_last, em_apply, if_neg (Fin.castSucc_ne_last _)]
  rw [← topH_val h, hh_pnat]
  exact rename_X _ _

theorem emR_free (h : Adm a b) (i c : Fin (m + 2)) (hic : i ≠ 0 ∨ c ≠ Fin.last (m + 1)) :
    emR a b i c ∈ supported ℚ {k : Option ℕ+ | k ≠ some (topH h)} := by
  simp only [emR, submatrix_apply, id, em_apply]
  split_ifs with hl
  · exact z_pow_mem_supported _ _
  · refine ι_mem_supported (hh_mem_supported _ _ ?_)
    rw [topH_val h]
    have hc' : rot (m + 1) c ≠ (Fin.last m).castSucc ∨ i ≠ 0 := by
      rcases hic with hi | hc
      · exact Or.inr hi
      · left; intro he; apply hc; rw [← rot_last] at he; exact (rot (m + 1)).injective he
    set c' := rot (m + 1) c with hc'def
    have hv : c'.val ≤ m := by
      have := c'.isLt
      have : c'.val ≠ m + 1 := fun h' => hl (Fin.ext h')
      omega
    have hb : b (Fin.last m).castSucc ≤ b c' :=
      h.b_anti.antitone (by rw [Fin.le_def]; simpa using hv)
    have ha : a i ≤ a 0 := h.a_anti.antitone (Fin.zero_le i)
    rcases hc' with hc | hi
    · have hlt : c' < (Fin.last m).castSucc := by
        rw [Fin.lt_def]
        have : c'.val ≠ m := fun h' => hc (Fin.ext (by simpa using h'))
        simp; omega
      have := h.b_anti hlt
      omega
    · have := h.a_anti (Fin.pos_iff_ne_zero.mpr hi)
      omega

/-- The corner `det A0l` of the rotated matrix. -/
noncomputable def coefA (a b : Fin (m + 2) → ℤ) : Rz :=
  ((emR a b).submatrix Fin.succ Fin.castSucc).det

theorem coefA_ne_zero (h : Adm a b) : coefA a b ≠ 0 := by
  unfold coefA
  rw [emR_A0l, det_permute']
  refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (rot m)) with h1 | h1 <;>
    simp [h1]) ?_
  have he : Function.Injective fun i : Fin (m + 1) => (a 0 - a i.succ).toNat := by
    intro i j hij
    have hi := h.a_anti.antitone (Fin.zero_le i.succ)
    have hj := h.a_anti.antitone (Fin.zero_le j.succ)
    have : a i.succ = a j.succ := by simp only at hij; omega
    exact Fin.succ_injective _ (h.a_anti.injective this)
  refine genEM_det_ne_zero _ _ he (i₁ := Fin.last m) ?_
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, jtMatrix_submatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  refine det_jtMatrix_ne_zero ((h.a_anti.comp_strictMono Fin.strictMono_succ).comp_strictMono
    Fin.strictMono_castSucc) ((h.b_anti.comp_strictMono Fin.strictMono_castSucc).comp_strictMono
    Fin.strictMono_castSucc) fun j => ?_
  simp only [Function.comp_apply]
  exact h.conn j.castSucc

/-- **`P_L` is linear in `h_H`**, with coefficient `± det A0l`. -/
theorem emR_decomp (h : Adm a b) :
    ∃ r ∈ supported ℚ {k : Option ℕ+ | k ≠ some (topH h)},
      (emR a b).det = (-1) ^ (m + 1) * coefA a b * X (some (topH h)) + r := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  refine ⟨∑ j : Fin (m + 1), (-1) ^ (j.castSucc : ℕ) * emR a b 0 j.castSucc *
    ((emR a b).submatrix Fin.succ j.castSucc.succAbove).det, ?_, ?_⟩
  · refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
    · exact emR_free h _ _ (Or.inr (Fin.castSucc_ne_last j))
    · exact det_mem_supported' _ _ fun i _ =>
        emR_free h _ _ (Or.inl (Fin.succ_ne_zero i))
  · rw [emR_zero_last h, Fin.succAbove_last, Fin.val_last, coefA]
    ring

theorem coefA_mem (h : Adm a b) :
    (-1) ^ (m + 1) * coefA a b ∈ supported ℚ {k : Option ℕ+ | k ≠ some (topH h)} :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
    (det_mem_supported' _ _ fun i j => emR_free h _ _ (Or.inl (Fin.succ_ne_zero i)))

theorem sign_isUnit (σ : Equiv.Perm (Fin (m + 2))) : IsUnit ((Equiv.Perm.sign σ : ℤ) : Rz) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]

/-- **`h_H` occurs in `P_L`.** -/
theorem topH_mem_vars (h : Adm a b) : some (topH h) ∈ (em a b).det.vars := by
  by_contra hn
  obtain ⟨r, hr, hD⟩ := emR_decomp h
  have h1 : pderiv (some (topH h)) (emR a b).det = 0 := by
    rw [det_emR, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hn, smul_zero, zero_add]
    have : pderiv (some (topH h)) ((Equiv.Perm.sign (rot (m + 1)) : ℤ) : Rz) = 0 := by
      rw [← map_intCast (C : ℚ →+* Rz)]; exact pderiv_C
    rw [this, smul_zero]
  rw [hD, map_add, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars
    (notMem_vars_of_mem_supported' hr), pderiv_eq_zero_of_notMem_vars
    (notMem_vars_of_mem_supported' (coefA_mem h)), pderiv_X_self] at h1
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (coefA_ne_zero h) h1

end Decomp

/-! ### The induction -/

theorem Adm.prefix {m : ℕ} {a b : Fin (m + 2) → ℤ} (h : Adm a b) :
    Adm (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) where
  a_anti := h.a_anti.comp_strictMono Fin.strictMono_castSucc
  b_anti := h.b_anti.comp_strictMono Fin.strictMono_castSucc
  lt i := h.lt _
  conn j := by simp only [Function.comp_apply, ← Fin.succ_castSucc]; exact h.conn j.castSucc

theorem em_ne_zero {m : ℕ} {a b : Fin (m + 1) → ℤ} (h : Adm a b) : (em a b).det ≠ 0 :=
  genEM_det_ne_zero a b h.e_injective (adj_last_ne_zero h 0)

theorem em_not_isUnit {m : ℕ} {a b : Fin (m + 2) → ℤ} (h : Adm a b) : ¬ IsUnit (em a b).det := by
  intro hu
  have hu' := hu.map ψ
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu'
  have h1 := coeff_ψ_det_genEM a b h.e_injective (Fin.last (m + 1))
  have hpos : 0 < (a 0 - a (Fin.last (m + 1))).toNat := by
    have := h.a_anti (show (0 : Fin (m + 2)) < Fin.last (m + 1) from Fin.last_pos); omega
  rw [em] at hr
  rw [← hr, Polynomial.coeff_C, if_neg hpos.ne'] at h1
  exact adj_last_ne_zero h _ h1.symm

/-- The entries of `A0l` are free of the letter `h_{H'}` of the prefix. -/
theorem coefA_mem_prefix {m : ℕ} {a b : Fin (m + 3) → ℤ} (h : Adm a b) :
    coefA a b ∈ supported ℚ {k : Option ℕ+ | k ≠ some (topH h.prefix)} := by
  refine det_mem_supported' _ _ fun i j => ?_
  simp only [emR, submatrix_apply, id, em_apply]
  split_ifs with hl
  · exact z_pow_mem_supported _ _
  · refine ι_mem_supported (hh_mem_supported _ _ ?_)
    rw [topH_val h.prefix]
    simp only [Function.comp_apply, Fin.castSucc_zero]
    set c := rot (m + 2) j.castSucc with hc
    have hcm : c ≠ (Fin.last (m + 1)).castSucc := by
      intro he; rw [hc, ← rot_last] at he
      exact Fin.castSucc_ne_last j ((rot (m + 2)).injective he)
    have hv : c.val ≤ m := by
      have := c.isLt
      have h1 : c.val ≠ m + 2 := fun h' => hl (Fin.ext h')
      have h2 : c.val ≠ m + 1 := fun h' => hcm (Fin.ext (by simpa using h'))
      omega
    have hb : b (Fin.last m).castSucc.castSucc ≤ b c :=
      h.b_anti.antitone (by rw [Fin.le_def]; simpa using hv)
    have ha := h.a_anti (Fin.succ_pos i)
    omega

theorem em_irreducible_step (m : ℕ)
    (ih : ∀ m', m = m' + 1 → ∀ a b : Fin (m' + 2) → ℤ, Adm a b → Irreducible (em a b).det)
    (a b : Fin (m + 2) → ℤ) (h : Adm a b) : Irreducible (em a b).det := by
  have hsU := sign_isUnit (rot (m + 1))
  rw [← irreducible_isUnit_mul hsU, ← det_emR]
  obtain ⟨r, hr, hD⟩ := emR_decomp h
  refine irreducible_of_linear' (coefA_mem h) hr hD ?_ ?_ ?_
  · rw [det_emR]; exact mul_ne_zero hsU.ne_zero (em_ne_zero h)
  · rw [det_emR]; intro hu; exact em_not_isUnit h (isUnit_of_mul_isUnit_right hu)
  intro f hf hfH hfD hfs
  have hfM : f ∣ (em a b).det := by rw [det_emR] at hfD; exact (hsU.dvd_mul_left).mp hfD
  have hfA : f ∣ coefA a b :=
    (((isUnit_one.neg).pow (m + 1) : IsUnit ((-1 : Rz) ^ (m + 1))).dvd_mul_left).mp hfs
  by_cases hz : none ∈ f.vars
  swap
  · exact not_dvd_of_zfree h hf.not_isUnit hz hfM
  have dj := Shields.desnanot_jacobi (emR a b)
  have hfp := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf)
  have h1 : f ∣ ((emR a b).submatrix Fin.succ Fin.succ).det *
      ((emR a b).submatrix Fin.castSucc Fin.castSucc).det := by
    have : ((emR a b).submatrix Fin.succ Fin.succ).det *
        ((emR a b).submatrix Fin.castSucc Fin.castSucc).det =
        (emR a b).det * ((emR a b).submatrix (fun i : Fin m => i.castSucc.succ)
          fun j : Fin m => j.castSucc.succ).det +
        coefA a b * ((emR a b).submatrix Fin.castSucc Fin.succ).det := by
      rw [coefA]; linear_combination -dj
    rw [this]
    exact dvd_add (hfD.mul_right _) (hfA.mul_right _)
  rcases hfp.dvd_or_dvd h1 with h2 | h2
  · rw [emR_A00, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det] at h2
    refine zfree_of_dvd_ι ?_ h2 hz
    exact det_jtMatrix_ne_zero (h.a_anti.comp_strictMono Fin.strictMono_succ)
      (h.b_anti.comp_strictMono Fin.strictMono_castSucc) fun j => h.conn j
  · rw [emR_All, det_permute'] at h2
    have hsu : IsUnit ((Equiv.Perm.sign (rot m) : ℤ) : Rz) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (rot m)) with h1 | h1 <;> simp [h1]
    have h3 : f ∣ (em (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det := (hsu.dvd_mul_left).mp h2
    cases m with
    | zero => rw [det_em_one] at h3; exact hf.not_isUnit (isUnit_of_dvd_one h3)
    | succ m' =>
      have hT := ih m' rfl _ _ h.prefix
      have hass := hf.associated_of_dvd hT h3
      have hTA : (em (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det ∣ coefA a b :=
        hass.symm.dvd.trans hfA
      have hvar := topH_mem_vars h.prefix
      have hnot := notMem_vars_of_mem_supported' (coefA_mem_prefix h)
      obtain ⟨u, hu⟩ := hTA
      have hA0 := coefA_ne_zero h
      have hT0 : (em (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)).det ≠ 0 :=
        left_ne_zero_of_mul (hu ▸ hA0)
      have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hA0)
      have hdeg := degreeOf_mul_eq (n := some (topH h.prefix)) hT0 hu0
      rw [← hu] at hdeg
      have e1 : (coefA a b).degreeOf (some (topH h.prefix)) = 0 := by
        by_contra hne; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      have e2 := mem_vars_iff_degreeOf_ne_zero.mp hvar
      omega

/-- **`rt:endpoint-product`, irreducibility.**  For a connected diagram of at least two rows the
endpoint polynomial `P_L` is irreducible. -/
theorem em_irreducible : ∀ (m : ℕ) (a b : Fin (m + 2) → ℤ), Adm a b → Irreducible (em a b).det
  | 0 => em_irreducible_step 0 (fun _ h => absurd h (by omega))
  | n + 1 => em_irreducible_step (n + 1) (fun m' h => by
      obtain rfl : m' = n := by omega
      exact em_irreducible m')

end SkewRibbonRecognition.EndpointPoly
