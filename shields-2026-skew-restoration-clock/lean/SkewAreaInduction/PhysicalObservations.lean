-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/PhysicalObservations.lean (imported by the absorbed window-exit modules)
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama.Determinant
import SkewGluing.RowInvariants
import SkewAreaInduction.OwnerPartition

/-!
# Physical Jacobi–Trudi observations on connected diagrams

The native board is the existing profile board in `Λ`. Partial differentiation is with respect
to one complete generator, not a power-sum shift, so all its physical occurrences contribute.
-/

namespace SkewAreaInduction

open SkewGluing MvPolynomial
open scoped BigOperators

/-- The occupied area of a connected diagram is the sum of its native diagonal indices. -/
theorem card_eq_sum_diagonal_raw {F : Diagram} (hF : IsConnectedSkew F) :
    (F.card : ℤ) = ∑ i, rawIndex (cellProfile F).2 i i := by
  have hcard : F.card = ∑ i, (cellProfile F).2.r i := by
    obtain ⟨v, hv⟩ := hF.exists_translate_cells
    calc
      F.card = (translate v (cellProfile F).2.cells).card := congrArg Finset.card hv
      _ = (cellProfile F).2.cells.card :=
        Finset.card_image_of_injective _ (add_left_injective _)
      _ = _ := (cellProfile F).2.card_cells
  simp only [rawIndex, Profile.xi_sub_zeta]
  exact_mod_cast hcard

/-- All actual row flags of the normalized profile, including the terminal row. -/
noncomputable def nativeRows (D : Diagram) : Finset ℤ :=
  Finset.univ.image (cellProfile D).2.xi

/-- All actual column flags of the normalized profile, including the initial column. -/
noncomputable def nativeColumns (D : Diagram) : Finset ℤ :=
  Finset.univ.image (cellProfile D).2.zeta

/-- Occupied area is the difference of the two complete flag sums. -/
theorem area_of_native_flags {D : Diagram} (hD : IsConnectedSkew D) :
    (D.card : ℤ) = ∑ x ∈ nativeRows D, x - ∑ y ∈ nativeColumns D, y := by
  rw [card_eq_sum_diagonal_raw hD, nativeRows, nativeColumns,
    Finset.sum_image (fun _ _ _ _ h => (cellProfile D).2.xi_strictAnti.injective h),
    Finset.sum_image (fun _ _ _ _ h => (cellProfile D).2.zeta_strictAnti.injective h)]
  simp only [rawIndex, Finset.sum_sub_distrib]

/-- Deleting a positioned row and column lowers area by their difference if the surviving
flags are actually realized without an endpoint shift. In a common unit deletion that
difference is zero: this operation alone does not yield a lower induction call. -/
theorem area_of_native_flag_deletion {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) {x y : ℤ} (hx : x ∈ nativeRows F) (hy : y ∈ nativeColumns F)
    (hX : nativeRows H = (nativeRows F).erase x)
    (hY : nativeColumns H = (nativeColumns F).erase y) :
    (F.card : ℤ) = H.card + (x - y) := by
  have hrows := Finset.sum_erase_add (s := nativeRows F) (f := id) hx
  have hcols := Finset.sum_erase_add (s := nativeColumns F) (f := id) hy
  simp only [id_eq] at hrows hcols
  have ha := area_of_native_flags hH
  rw [hX, hY] at ha
  rw [area_of_native_flags hF]
  linarith

/-- Differentiation at a single complete generator gives every signed physical minor at that
index. The minor is an algebraic observation; connected realizability is a separate assertion. -/
theorem pderiv_profile_schur {n : ℕ} (P : Profile n) (k : ℕ+) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
      Matrix.of fun i j => hh (rawIndex P i j)
    pderiv k P.schur = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
      if rawIndex P i j = ((k : ℕ) : ℤ) then
        (-1) ^ (i + j : ℕ) * (A.submatrix i.succAbove j.succAbove).det else 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
    Matrix.of fun i j => hh (rawIndex P i j)
  change pderiv k A.det = _
  rw [Plan.MN.derivation_det]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_succ_column _ j]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hminor : (A.updateCol j fun i => pderiv k (A i j)).submatrix i.succAbove j.succAbove =
      A.submatrix i.succAbove j.succAbove := by
    ext x y
    simp
  rw [hminor, Matrix.updateCol_self]
  change (-1 : Lambda) ^ (i + j : ℕ) * pderiv k (hh (rawIndex P i j)) * _ = _
  rw [pderiv_hh]
  split_ifs <;> simp [A]

/-- A genuinely unique physical site yields one signed minor. This does not select a summand
from an observation in which more than one site attains the same index. -/
theorem pderiv_profile_schur_of_unique_site {n : ℕ} (P : Profile n) (k : ℕ+)
    (a b : Fin (n + 1)) (hab : rawIndex P a b = ((k : ℕ) : ℤ))
    (hu : ∀ i j, rawIndex P i j = ((k : ℕ) : ℤ) → i = a ∧ j = b) :
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
      Matrix.of fun i j => hh (rawIndex P i j)
    pderiv k P.schur = (-1) ^ (a + b : ℕ) * (A.submatrix a.succAbove b.succAbove).det := by
  rw [pderiv_profile_schur]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · simp [hab]
    · intro i _ hi
      exact ite_eq_right (fun h => hi (hu i b h).1)
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => hj (hu i j h).2)

/-- The complete generator observations on any connected mates are genuinely equal,
without assuming a chart on either operand. -/
theorem pderiv_profile_schur_eq_of_cellSchur_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (k : ℕ+) :
    pderiv k (cellProfile F).2.schur = pderiv k (cellProfile H).2.schur := by
  rw [← cellSchur_of_isConnectedSkew hF, ← cellSchur_of_isConnectedSkew hH, hs]

end SkewAreaInduction
