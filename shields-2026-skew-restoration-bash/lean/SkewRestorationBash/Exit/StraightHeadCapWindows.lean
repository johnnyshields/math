/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/IndividualMiddle.lean (private `weak_cap_reflect_det`)
import SkewRestorationBash.Exit.StraightHeadMiddleWindow
import SkewRestorationBash.Exit.StraightHeadCutSet

/-!
# The true caps of the proper square are windows

The lower cap of a proper weak cap at precision `p` is the window `[0, p)` of the proper physical
square, and the upper cap above `w`, reflected in the top `p + w`, is the window `[w + 1, p + w)`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (betaBoard complete)
open SkewCoframeRigidity.Coframe (CohField letterOf)
open SkewCoframeRigidity.CapRecognition (WeakCap)

theorem weak_cap_reflect_detA {r : ℕ} (B : WeakCap r) (S : ℤ) (hS : ∀ i, B.X i < S) :
    (weakCapReflect B S hS).detA = B.detA := by
  have hmat : betaBoard (weakCapReflect B S hS).X (weakCapReflect B S hS).Y =
      (betaBoard B.X B.Y).transpose.submatrix Fin.revPerm Fin.revPerm := by
    apply Matrix.ext
    intro i j
    change complete ((S - B.Y i.rev) - (S - B.X j.rev)) = complete (B.X j.rev - B.Y i.rev)
    congr 1
    ring
  rw [WeakCap.detA, hmat, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  rfl

/-- The window of the proper square on the rows of a slot set is the physical image of the
determinant of the restricted proper cap. -/
theorem properWindowDet_eq_restrict {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : ℕ) (s : Finset (Fin r)) (hb : b ≤ n + 1)
    (hmem : ∀ i, i ∈ s ↔ (a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b)) :
    properWindowDet P hT a b =
      completeIntoCohField (weakCapRestrict (profileProperCap P) s).detA := by
  classical
  set mid := weakCapRestrict (profileProperCap P) s with hmid
  have hb' : ∀ i, mid.X i < ((n + 1 : ℕ) : ℤ) := by
    intro i
    have hi := (hmem _).mp (Finset.orderEmbOfFin_mem s rfl i)
    have h1 := whole_proper_row_int P hT (s.orderEmbOfFin rfl i)
    have h2 : mid.X i = wholeProperRowFlags P (s.orderEmbOfFin rfl i) := rfl
    omega
  rw [← weakCapRawSubmatrix_det_eq mid hb']
  let e : Fin s.card ≃
      {i : Fin r // a ≤ (wholeProperRows P hT i).val ∧ (wholeProperRows P hT i).val < b} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun i => hmem i))
  unfold properWindowDet blockDet
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.toSquareBlockProp,
    weakCapRawSubmatrix, physical_raw_matrix_apply, weak_cap_row_embedding_int,
    weak_cap_col_embedding_int]
  have h1 := whole_proper_row_int P hT (e i).1
  have h2 := whole_proper_col_int P hT (e j).1
  change letterOf physicalLetters (((wholeProperRows P hT (e i).1).val : ℤ) -
    ((wholeProperCols P hT (e j).1).val : ℤ)) = _
  rw [h1, h2]
  rfl

theorem properWindowDet_lower_cap {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p : ℕ) (hp : p ≤ n + 1) :
    properWindowDet P hT 0 p =
      completeIntoCohField (lowerWeakCap (profileProperCap P) p).detA := by
  apply properWindowDet_eq_restrict P hT 0 p _ hp
  intro i
  have h1 := whole_proper_row_int P hT i
  simp only [lowerCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  have hX : (profileProperCap P).X i = wholeProperRowFlags P i := rfl
  rw [hX]
  omega

theorem properWindowDet_upper_cap {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w : ℕ) (hS : ∀ i, (profileProperCap P).X i < ((p + w : ℕ) : ℤ)) (hp : p + w ≤ n + 1) :
    properWindowDet P hT (w + 1) (p + w) =
      completeIntoCohField (upperWeakCap (profileProperCap P) p w hS).detA := by
  have h := properWindowDet_eq_restrict P hT (w + 1) (p + w)
    (upperCapSlots (profileProperCap P) w) hp (by
      intro i
      have h1 := whole_proper_row_int P hT i
      have h3 := hS i
      simp only [upperCapSlots, Finset.mem_filter, Finset.mem_univ, true_and]
      have hX : (profileProperCap P).X i = wholeProperRowFlags P i := rfl
      rw [hX] at h3 ⊢
      omega)
  rw [h]
  congr 1
  exact (weak_cap_reflect_detA _ _ _).symm

/-- A window of the proper square with a square cut inside it is the product of the two sub-windows. -/
theorem properWindowDet_split {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (ha : ∀ i, (wholeProperRows P hT i).val < a ↔ (wholeProperCols P hT i).val < a)
    (hb : ∀ i, (wholeProperRows P hT i).val < b ↔ (wholeProperCols P hT i).val < b)
    (hc : ∀ i, (wholeProperRows P hT i).val < c ↔ (wholeProperCols P hT i).val < c) :
    properWindowDet P hT a c = properWindowDet P hT a b * properWindowDet P hT b c := by
  classical
  let seq : ℕ → ℕ := fun t => if t = 0 then a else if t = 1 then b else c
  have hmono : Monotone seq := by
    apply monotone_nat_of_le_succ
    intro t
    rcases t with _ | _ | t
    · simpa [seq] using hab
    · simpa [seq] using hbc
    · simp [seq]
  have hcut : ∀ t i, (wholeProperRows P hT i).val < seq t ↔ (wholeProperCols P hT i).val < seq t := by
    intro t i
    simp only [seq]
    split_ifs
    · exact ha i
    · exact hb i
    · exact hc i
  have h := blockDet_toeplitz_windows physicalLetters (fun i => (wholeProperRows P hT i).val)
    (fun i => (wholeProperCols P hT i).val) seq hmono hcut 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, seq] at h
  simpa [properWindowDet] using h

end SkewRestorationBash
