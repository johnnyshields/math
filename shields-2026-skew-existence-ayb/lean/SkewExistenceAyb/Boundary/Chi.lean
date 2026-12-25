/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.JacobiTrudi
import SkewGluing.Irreducibility

/-!
# The last letter and the monic `χ_A`

Formalizes `shields-2026-skew-existence-ayb.tex`, «The two boundary inputs», «Proper and whole
squares» (`sec:inputs`, `subsec:proper`): the last letter of `s_A` is `h_N` with coefficient
`± D_A`, `D_A` the proper determinant; coequal diagrams have the same span, area, label
populations and monic `χ_A = s_A / ∂_{h_N} s_A = h_N + γ_A`; and two such monics of the same
span determine the skew Schur function.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial

/-- The complete letters of index below `N`. -/
def lettersBelow (N : ℕ) : Set ℕ+ := {k | (k : ℕ) < N}

theorem hh_mem_supported {j : ℤ} {N : ℕ} (hj : j < N) :
    hh j ∈ supported ℚ (lettersBelow N) := by
  by_cases h0 : j < 0
  · rw [hh_of_neg h0]; exact zero_mem _
  rcases Nat.eq_zero_or_pos j.toNat with h | h
  · rw [show j = 0 by omega, hh_zero]; exact one_mem _
  · have e : hh j = X ⟨j.toNat, h⟩ := by
      rw [hh, ite_eq_right h0]; exact hPos_pnat ⟨j.toNat, h⟩
    rw [e]
    refine X_mem_supported.mpr ?_
    change j.toNat < N
    omega

theorem jtDet_mem_supported {m N : ℕ} {x y : Fin m → ℕ} (hx : ∀ i, x i < N) :
    jtDet x y ∈ supported ℚ (lettersBelow N) := by
  rw [jtDet, Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  exact hh_mem_supported (by have := hx (σ i); omega)

theorem pderiv_eq_zero_of_mem_supported {N : ℕ} {L : ℕ+} (hL : (L : ℕ) = N) {p : Lambda}
    (hp : p ∈ supported ℚ (lettersBelow N)) : pderiv L p = 0 := by
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  have := mem_supported.mp hp h
  simp [lettersBelow, hL] at this

theorem degreeOf_eq_zero_of_mem_supported {N : ℕ} {L : ℕ+} (hL : (L : ℕ) = N) {p : Lambda}
    (hp : p ∈ supported ℚ (lettersBelow N)) : p.degreeOf L = 0 := by
  by_contra h
  have := mem_supported.mp hp (mem_vars_iff_degreeOf_ne_zero.mpr h)
  simp [lettersBelow, hL] at this

/-- The index `N` of the last letter of a connected skew diagram. -/
def lastLetter {A : Diagram} (hA : IsConnectedSkew A) : ℕ+ := ⟨span A, span_pos hA⟩

namespace Seats

variable {A : Diagram}

theorem properX_lt (S : Seats A) (i : Fin S.rows) : S.properX i < span A := by
  rw [← S.x_last]; exact S.x_mono (Fin.castSucc_lt_last i)

theorem properDet_mem (S : Seats A) : S.properDet ∈ supported ℚ (lettersBelow (span A)) :=
  jtDet_mem_supported S.properX_lt

/-- Expansion along the last row: the last letter `h_N` occurs only in the corner, with
coefficient `(-1)^{a-1}` times the proper determinant. -/
theorem exists_expansion (S : Seats A) (hA : IsConnectedSkew A) :
    ∃ R ∈ supported ℚ (lettersBelow (span A)),
      cellSchur A = C ((-1 : ℚ) ^ S.rows) * X (lastLetter hA) * S.properDet + R := by
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) Lambda :=
    Matrix.of fun i j => hh ((S.x i : ℤ) - S.y j) with hM
  have hdet : cellSchur A = M.det := S.schur_eq
  have hcorner : M (Fin.last S.rows) 0 = X (lastLetter hA) := by
    have e : M (Fin.last S.rows) 0 = hh (span A : ℤ) := by
      simp only [hM, Matrix.of_apply, S.x_last, S.y_zero, Nat.cast_zero, sub_zero]
    rw [e, hh_natCast]
    exact hPos_pnat (lastLetter hA)
  have hminor0 : (M.submatrix (Fin.last S.rows).succAbove (0 : Fin (S.rows + 1)).succAbove).det
      = S.properDet := by
    have e : M.submatrix (Fin.last S.rows).succAbove (0 : Fin (S.rows + 1)).succAbove
        = Matrix.of fun i k => hh ((S.properX i : ℤ) - S.properY k) := by
      ext i k
      simp [hM, Fin.succAbove_last, properX, properY]
    rw [e]; rfl
  have hentry : ∀ j : Fin S.rows,
      M (Fin.last S.rows) j.succ ∈ supported ℚ (lettersBelow (span A)) := by
    intro j
    have hy : 0 < S.y j.succ := by
      have := S.y_mono (Fin.succ_pos j)
      omega
    refine hh_mem_supported ?_
    rw [S.x_last]; omega
  have hminor : ∀ j : Fin S.rows,
      (M.submatrix (Fin.last S.rows).succAbove j.succ.succAbove).det ∈
        supported ℚ (lettersBelow (span A)) := by
    intro j
    have e : M.submatrix (Fin.last S.rows).succAbove j.succ.succAbove
        = Matrix.of fun i k => hh ((S.properX i : ℤ) - S.y (j.succ.succAbove k)) := by
      ext i k
      simp [hM, Fin.succAbove_last, properX]
    rw [e]
    exact jtDet_mem_supported (y := fun k => S.y (j.succ.succAbove k)) (S.properX_lt)
  refine ⟨∑ j : Fin S.rows, (-1) ^ (S.rows + (j.succ : ℕ)) * M (Fin.last S.rows) j.succ *
    (M.submatrix (Fin.last S.rows).succAbove j.succ.succAbove).det,
    sum_mem fun j _ => mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (hentry j))
      (hminor j), ?_⟩
  rw [hdet, Matrix.det_succ_row M (Fin.last S.rows), Fin.sum_univ_succ, hcorner, hminor0]
  simp only [Fin.val_last, Fin.val_zero, add_zero, map_pow, map_neg, map_one]

/-- `∂_{h_N} s_A = (-1)^{a-1} D_A`. -/
theorem pderiv_cellSchur (S : Seats A) (hA : IsConnectedSkew A) :
    pderiv (lastLetter hA) (cellSchur A) = C ((-1 : ℚ) ^ S.rows) * S.properDet := by
  obtain ⟨R, hR, h⟩ := S.exists_expansion hA
  have hD : pderiv (lastLetter hA) S.properDet = 0 :=
    pderiv_eq_zero_of_mem_supported rfl S.properDet_mem
  have hR0 : pderiv (lastLetter hA) R = 0 := pderiv_eq_zero_of_mem_supported rfl hR
  generalize S.properDet = D at h hD ⊢
  rw [h, map_add, hR0, add_zero, pderiv_mul, pderiv_C_mul, pderiv_X_self, hD, mul_zero, add_zero,
    mul_one]

theorem pderiv_cellSchur_ne_zero (S : Seats A) (hA : IsConnectedSkew A) :
    pderiv (lastLetter hA) (cellSchur A) ≠ 0 := by
  rw [S.pderiv_cellSchur hA]
  refine mul_ne_zero ?_ S.properDet_ne_zero
  rw [Ne, C_eq_zero]
  exact pow_ne_zero _ (by norm_num)

/-- The last letter occurs in `s_A`. -/
theorem lastLetter_mem_vars (S : Seats A) (hA : IsConnectedSkew A) :
    lastLetter hA ∈ (cellSchur A).vars := by
  by_contra h
  exact S.pderiv_cellSchur_ne_zero hA (pderiv_eq_zero_of_notMem_vars h)

/-- No later letter occurs in `s_A`. -/
theorem vars_cellSchur_le (S : Seats A) (hA : IsConnectedSkew A) {k : ℕ+}
    (hk : k ∈ (cellSchur A).vars) :
    (k : ℕ) ≤ span A := by
  obtain ⟨R, hR, h⟩ := S.exists_expansion hA
  have hmem : cellSchur A ∈ supported ℚ (lettersBelow (span A + 1)) := by
    have mono : supported ℚ (lettersBelow (span A)) ≤ supported ℚ (lettersBelow (span A + 1)) :=
      supported_mono fun k (hk : (k : ℕ) < _) => Nat.lt_succ_of_lt hk
    rw [h]
    refine add_mem (mul_mem (mul_mem (Subalgebra.algebraMap_mem _ _)
      (X_mem_supported.mpr ?_)) (mono S.properDet_mem)) (mono hR)
    exact Nat.lt_succ_self (span A)
  have : (k : ℕ) < span A + 1 := mem_supported.mp hmem hk
  omega

/-- The number of letters of the sorted term is the number of rows. -/
theorem letterCount_sorted (S : Seats A) : letterCount (sortedExp S.x S.y) = S.rows + 1 :=
  letterCount_sortedExp S.y_lt_x

theorem coeff_sorted (S : Seats A) : (cellSchur A).coeff (sortedExp S.x S.y) = 1 := by
  rw [S.schur_eq]; exact coeff_sortedExp_jtDet S.x_mono S.y_mono S.sorted_le

theorem isWeightedHomogeneous_cellSchur (S : Seats A) :
    IsWeightedHomogeneous lambdaWeight (cellSchur A) A.card := by
  rw [S.schur_eq]
  refine det_jtMatrix_isWeightedHomogeneous (fun i => (S.x i : ℤ)) (fun i => (S.y i : ℤ))
    A.card ?_
  have := congrArg (Nat.cast : ℕ → ℤ) S.card_add
  push_cast at this
  linarith

end Seats

/-- **Coequal diagrams have the same span, area and label populations.**  The population of the
label `Y` is `|Y_A|`, that of `X` in the support labels is `N + 1 - |X_A|`. -/
theorem coequal_invariants {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) :
    span A = span B ∧ A.card = B.card ∧
      (boundaryX A).card = (boundaryX B).card ∧ (boundaryY A).card = (boundaryY B).card := by
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨T⟩ := nonempty_seats hB
  have hspan : span A = span B := by
    have h1 := T.vars_cellSchur_le hB (h ▸ S.lastLetter_mem_vars hA)
    have h2 := S.vars_cellSchur_le hA (h.symm ▸ T.lastLetter_mem_vars hB)
    exact le_antisymm h1 h2
  have hcard : A.card = B.card :=
    IsWeightedHomogeneous.inj_right S.cellSchur_ne_zero S.isWeightedHomogeneous_cellSchur
      (h ▸ T.isWeightedHomogeneous_cellSchur)
  have hrows : S.rows = T.rows := by
    have h1 : letterCount (sortedExp S.x S.y) ≤ T.rows + 1 := by
      refine letterCount_le_of_coeff_jtDet_ne_zero (x := T.x) (y := T.y) ?_
      rw [← T.schur_eq, ← h, S.coeff_sorted]; exact one_ne_zero
    have h2 : letterCount (sortedExp T.x T.y) ≤ S.rows + 1 := by
      refine letterCount_le_of_coeff_jtDet_ne_zero (x := S.x) (y := S.y) ?_
      rw [← S.schur_eq, h, T.coeff_sorted]; exact one_ne_zero
    rw [S.letterCount_sorted] at h1
    rw [T.letterCount_sorted] at h2
    omega
  refine ⟨hspan, hcard, ?_, ?_⟩
  · rw [← S.image_x, ← T.image_x, Finset.card_image_of_injective _ S.x_mono.injective,
      Finset.card_image_of_injective _ T.x_mono.injective, Finset.card_fin, Finset.card_fin, hrows]
  · rw [← S.image_y, ← T.image_y, Finset.card_image_of_injective _ S.y_mono.injective,
      Finset.card_image_of_injective _ T.y_mono.injective, Finset.card_fin, Finset.card_fin, hrows]

/-! ## The monic -/

/-- The field `ℚ(h_1, h_2, …)`. -/
abbrev HField : Type := FractionRing Lambda

/-- `χ_A = s_A / ∂_{h_N} s_A`. -/
noncomputable def chi {A : Diagram} (hA : IsConnectedSkew A) : HField :=
  algebraMap Lambda HField (cellSchur A) /
    algebraMap Lambda HField (pderiv (lastLetter hA) (cellSchur A))

private theorem algebraMap_ne_zero {p : Lambda} (hp : p ≠ 0) : algebraMap Lambda HField p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr hp

/-- **`χ_A = h_N + γ_A`** with `γ_A` a quotient of polynomials in `h_1, …, h_{N-1}`. -/
theorem chi_eq_add {A : Diagram} (hA : IsConnectedSkew A) :
    ∃ num ∈ supported ℚ (lettersBelow (span A)),
      ∃ den ∈ supported ℚ (lettersBelow (span A)), den ≠ 0 ∧
        chi hA = algebraMap Lambda HField (X (lastLetter hA)) +
          algebraMap Lambda HField num / algebraMap Lambda HField den := by
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨R, hR, h⟩ := S.exists_expansion hA
  have hd := S.pderiv_cellSchur hA
  have hd0 := S.pderiv_cellSchur_ne_zero hA
  refine ⟨R, hR, _, ?_, hd0, ?_⟩
  · rw [hd]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) S.properDet_mem
  · have key : cellSchur A
        = X (lastLetter hA) * pderiv (lastLetter hA) (cellSchur A) + R := by
      rw [hd]; conv_lhs => rw [h]
      ring
    have := algebraMap_ne_zero hd0
    unfold chi
    rw [eq_comm, ← sub_eq_zero]
    conv_lhs => arg 2; arg 1; rw [key]
    rw [map_add, map_mul]
    field_simp
    ring

/-- **Two monics of the same span determine the skew Schur function.** -/
theorem cellSchur_eq_of_chi_eq {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hspan : span A = span B) (h : chi hA = chi hB) : cellSchur A = cellSchur B := by
  obtain ⟨S⟩ := nonempty_seats hA
  obtain ⟨T⟩ := nonempty_seats hB
  have hL : lastLetter hB = lastLetter hA := Subtype.ext hspan.symm
  have hdA := S.pderiv_cellSchur_ne_zero hA
  have hdB := T.pderiv_cellSchur_ne_zero hB
  have hirr : ∀ {D : Diagram}, IsConnectedSkew D → Irreducible (cellSchur D) := fun hD => by
    rw [cellSchur_of_isConnectedSkew hD]; exact irreducible_schur _ _
  have hcross : cellSchur A * pderiv (lastLetter hB) (cellSchur B)
      = cellSchur B * pderiv (lastLetter hA) (cellSchur A) := by
    unfold chi at h
    rw [div_eq_div_iff (algebraMap_ne_zero hdA) (algebraMap_ne_zero hdB), ← map_mul,
      ← map_mul] at h
    exact IsFractionRing.injective Lambda HField h
  have hdvd : cellSchur A ∣ cellSchur B := by
    rcases (hirr hA).prime.dvd_or_dvd (Dvd.intro _ hcross) with hd | hd
    · exact hd
    · exfalso
      obtain ⟨u, hu⟩ := hd
      have hu0 : u ≠ 0 := by rintro rfl; exact hdA (by simpa using hu)
      have h0 : (pderiv (lastLetter hA) (cellSchur A)).degreeOf (lastLetter hA) = 0 := by
        refine degreeOf_eq_zero_of_mem_supported (N := span A) rfl ?_
        rw [S.pderiv_cellSchur hA]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) S.properDet_mem
      rw [hu, degreeOf_mul_eq S.cellSchur_ne_zero hu0] at h0
      exact mem_vars_iff_degreeOf_ne_zero.mp (S.lastLetter_mem_vars hA) (by omega)
  obtain ⟨u, hu⟩ := (hirr hA).associated_of_dvd (hirr hB) hdvd
  obtain ⟨r, hr, hur⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hur] at hu
  have hB' : cellSchur B = C r * cellSchur A := by rw [← hu, mul_comm]
  -- the sorted term fixes the scalar
  have hcoeff : ∀ d, (cellSchur B).coeff d = r * (cellSchur A).coeff d := fun d => by
    rw [hB', coeff_C_mul]
  have hr0 : r ≠ 0 := hr.ne_zero
  have hAB : sqWeight (sortedExp T.x T.y) ≤ sqWeight (sortedExp S.x S.y) := by
    refine (sqWeight_min_jtDet T.x_mono T.y_mono T.sorted_le ?_).1
    rw [← T.schur_eq, hcoeff, S.coeff_sorted, mul_one]; exact hr0
  have hBA := sqWeight_min_jtDet S.x_mono S.y_mono S.sorted_le (d := sortedExp T.x T.y) (by
    rw [← S.schur_eq]
    intro h0
    have := T.coeff_sorted
    rw [hcoeff, h0, mul_zero] at this
    exact zero_ne_one this)
  have hd : sortedExp T.x T.y = sortedExp S.x S.y := hBA.2 (le_antisymm hAB hBA.1)
  have h1 := hcoeff (sortedExp S.x S.y)
  rw [S.coeff_sorted, mul_one] at h1
  have h2 := T.coeff_sorted
  rw [hd, h1] at h2
  rw [hB', h2, map_one, one_mul]

end SkewExistenceAyb
