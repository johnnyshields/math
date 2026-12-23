/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UpperWitnesses.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsInclude
import SkewRestorationClock.Ribbon.ExtremeValue
import SkewRestorationClock.Ribbon.SortedSquare

/-!
# The upper witnesses of an order-paired weak square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "We also use individual entries of the bare inverse.  A selected column
in a positive component has a nonzero inverse entry against its last row: deleting the two seats
leaves a feasible sorted minor by strict internal height.  A selected row has the corresponding
witness against the first column.  A unit is visible on the diagonal."

For strictly increasing lists `r`, `c` with `c_t ≤ r_t` and `c_{t+1} ≤ r_t`, every minor of the
Jacobi--Trudi matrix `(h_{r_i - c_j})` obtained by deleting one row and one column is nonzero
(`jtInc_minor_ne_zero_all`): the deleted lists remain feasible.  Hence every entry of the inverse of
a component block is nonzero (`inv_entry_ne_zero`), and for an order-paired weak square over
`Frac Λ` every selected column has a nonzero entry against the last row of its component and every
selected row against the first column (`upperWitnessCol_of_sorted`, `upperWitnessRow_of_sorted`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing PowerSeries Matrix SkewRestorationClock.Ribbon

section Minors

/-- A Jacobi--Trudi determinant of strictly increasing feasible lists is nonzero. -/
theorem jt_det_ne_zero_of_feasible {n : ℕ} (r c : Fin n → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hfe : ∀ t, c t ≤ r t) :
    (Matrix.of fun i j : Fin n => hh (r i - c j) : Matrix (Fin n) (Fin n) Lambda).det ≠ 0 := by
  have h := det_jtMatrix_ne_zero (k := n) (ξ := fun i : Fin n => r i.rev)
    (ζ := fun i : Fin n => c i.rev)
    (fun i j hij => hr (Fin.rev_lt_rev.mpr hij)) (fun i j hij => hc (Fin.rev_lt_rev.mpr hij))
    (fun i => hfe i.rev)
  have e : jtMatrix (fun i : Fin n => r i.rev) (fun i : Fin n => c i.rev) =
      (Matrix.of fun i j : Fin n => hh (r i - c j)).submatrix Fin.revPerm Fin.revPerm := by
    ext i j; rfl
  rw [e, Matrix.det_submatrix_equiv_self] at h
  exact h

/-- **Every deleted-seat minor is nonzero.**  For strictly increasing `r`, `c` with
`c_t ≤ r_t` and `c_{t+1} ≤ r_t`, deleting any row and any column leaves a feasible sorted minor. -/
theorem jtInc_minor_ne_zero_all {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r)
    (hc : StrictMono c) (hle : ∀ t, c t ≤ r t) (hint : ∀ t : Fin n, c t.succ ≤ r t.castSucc)
    (i0 j0 : Fin (n + 1)) :
    ((jtInc r c).submatrix i0.succAbove j0.succAbove).det ≠ 0 := by
  have e : (jtInc r c).submatrix i0.succAbove j0.succAbove =
      Matrix.of fun a b : Fin n => hh ((r ∘ i0.succAbove) a - (c ∘ j0.succAbove) b) := rfl
  rw [e]
  refine jt_det_ne_zero_of_feasible _ _ (hr.comp (Fin.strictMono_succAbove i0))
    (hc.comp (Fin.strictMono_succAbove j0)) fun t => ?_
  simp only [Function.comp_apply]
  have hrm : Monotone r := hr.monotone
  have hcr : ∀ a b : Fin (n + 1), a ≤ b → c a ≤ r b := fun a b hab => (hle a).trans (hrm hab)
  by_cases h1 : t.castSucc < j0
  · rw [Fin.succAbove_of_castSucc_lt _ _ h1]
    by_cases h2 : t.castSucc < i0
    · rw [Fin.succAbove_of_castSucc_lt _ _ h2]; exact hle _
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2)]
      exact hcr _ _ (Fin.castSucc_lt_succ.le)
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1)]
    by_cases h2 : t.castSucc < i0
    · rw [Fin.succAbove_of_castSucc_lt _ _ h2]; exact hint t
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h2)]; exact hle _

end Minors

section Entries

variable {K : Type*} [Field K]

/-- **An inverse entry by cofactors.** -/
theorem inv_entry_general {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h : B * A = 1)
    (i j : Fin (n + 1)) :
    B i j = (-1) ^ ((j : ℕ) + i) * (A.submatrix j.succAbove i.succAbove).det / A.det := by
  have hdet : A.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse h
  have hB : A⁻¹ = B := Matrix.inv_eq_left_inv h
  rw [← hB, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix, smul_eq_mul]
  field_simp

end Entries

section Padded

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}

/-- **Every entry of the inverse of a component block is nonzero**: the entry
`L[c_i, r_j]` of the padded inverse of `M_H`, `H = jtSeries`, for the columns `c_i = φ i` and rows
`r_j = e (φ j)` of one component (increasing, `c_{t+1} ≤ r_t`, `c_t ≤ r_t`). -/
theorem inv_entry_ne_zero (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (b : C → ℕ) (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin (n + 1) ≃ {c : C // b c = k})
    (hr : StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
    (hc : StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))
    (hle : ∀ t, ((((φ t).1 : C) : Fin (m + 1)).val : ℤ) ≤ (((e (φ t).1 : Fin (m + 1)) : ℕ) : ℤ))
    (hint : ∀ t : Fin n, ((((φ t.succ).1 : C) : Fin (m + 1)).val : ℤ) ≤
      (((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) : ℤ)) (i j : Fin (n + 1)) :
    L (φ i).1 (e (φ j).1) ≠ 0 := by
  set r : Fin (n + 1) → ℤ := fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) with hrdef
  set c : Fin (n + 1) → ℤ := fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) with hcdef
  have hmul := fiber_inv_mul hL e b hcut k (n + 1) φ
  have hS : (Matrix.of fun i j : Fin (n + 1) => mulMat m jtSeries (e (φ i).1) (φ j).1) =
      (jtInc r c).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, jtInc, mulMat_jt_apply]
    rfl
  have hv := inv_entry_general _ _ hmul i j
  rw [hS] at hv
  simp only [Matrix.of_apply] at hv
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
  have hdet : (Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
      mulMat m jtSeries (e (φ i).1) (φ j).1)) ≠ 0 := Matrix.det_ne_zero_of_left_inverse hmul
  rw [hS, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  have hmin := jtInc_minor_ne_zero_all r c hr hc hle hint j i
  have hinj := IsFractionRing.injective Lambda LambdaField
  rw [hv]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_) hdet
  exact fun h => hmin (hinj (h.trans (map_zero _).symm))

/-- Data of the component of a column: its enumeration and the hypotheses of `inv_entry_ne_zero`. -/
theorem component_data (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (c0 : C) :
    ∃ (n : ℕ) (φ : Fin (n + 1) ≃o {c : C // compIdx e c = compIdx e c0}),
      (StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ)) ∧
      (StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ)) ∧
      (∀ t, ((((φ t).1 : C) : Fin (m + 1)).val : ℤ) ≤ (((e (φ t).1 : Fin (m + 1)) : ℕ) : ℤ)) ∧
      (∀ t : Fin n, ((((φ t.succ).1 : C) : Fin (m + 1)).val : ℤ) ≤
        (((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) : ℤ)) := by
  obtain ⟨n, φ, hint⟩ := component_enum he c0
  refine ⟨n, φ, ?_, ?_, fun t => by exact_mod_cast hweak _, fun t => by exact_mod_cast hint t⟩
  · intro a b hab
    have h2 : ((e (φ a).1 : Fin (m + 1)) : ℕ) < ((e (φ b).1 : Fin (m + 1)) : ℕ) :=
      he _ _ (φ.strictMono hab)
    show (((e (φ a).1 : Fin (m + 1)) : ℕ) : ℤ) < (((e (φ b).1 : Fin (m + 1)) : ℕ) : ℤ)
    exact_mod_cast h2
  · intro a b hab
    have := φ.strictMono hab
    have h2 : (((φ a).1 : C) : Fin (m + 1)).val < (((φ b).1 : C) : Fin (m + 1)).val := this
    show ((((φ a).1 : C) : Fin (m + 1)).val : ℤ) < ((((φ b).1 : C) : Fin (m + 1)).val : ℤ)
    exact_mod_cast h2

/-- **Every selected column has a nonzero entry against the last row of its component.** -/
theorem upperWitnessCol_of_sorted (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    UpperWitnessCol L C := by
  intro c hc
  obtain ⟨n, φ, hr, hc', hle, hint⟩ := component_data e he hweak ⟨c, hc⟩
  obtain ⟨i, hi⟩ := φ.surjective ⟨⟨c, hc⟩, rfl⟩
  refine ⟨(e (φ (Fin.last n)).1 : Fin (m + 1)), ?_, ?_⟩
  · have h1 : (φ i).1 ≤ (φ (Fin.last n)).1 := (φ.monotone (Fin.le_last i))
    have h2 := hweak (φ (Fin.last n)).1
    have h3 : ((φ i).1 : C) = ⟨c, hc⟩ := by rw [hi]
    rw [Fin.le_def]
    have h4 : (((φ i).1 : C) : Fin (m + 1)) = c := by rw [h3]
    have h5 : (((φ i).1 : C) : Fin (m + 1)).val ≤ (((φ (Fin.last n)).1 : C) : Fin (m + 1)).val :=
      h1
    rw [h4] at h5
    omega
  · have := inv_entry_ne_zero hL e (compIdx e) (fun c c' h => sorted_cut c c' h) (compIdx e ⟨c, hc⟩)
      n φ.toEquiv hr hc' hle hint i (Fin.last n)
    have hi' : φ.toEquiv i = ⟨⟨c, hc⟩, rfl⟩ := hi
    rw [hi'] at this
    exact this

/-- **Every selected row has a nonzero entry against the first column of its component.** -/
theorem upperWitnessRow_of_sorted (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) :
    UpperWitnessRow L I := by
  intro r hr
  set c' : C := e.symm ⟨r, hr⟩ with hc'def
  have hec : ((e c' : Fin (m + 1))) = r := by
    have := e.apply_symm_apply ⟨r, hr⟩
    rw [← hc'def] at this
    exact congrArg Subtype.val this
  obtain ⟨n, φ, hrs, hcs, hle, hint⟩ := component_data e he hweak c'
  obtain ⟨j, hj⟩ := φ.surjective ⟨c', rfl⟩
  refine ⟨(((φ 0).1 : C) : Fin (m + 1)), ?_, ?_⟩
  · have h1 : (φ 0).1 ≤ (φ j).1 := (φ.monotone (Fin.zero_le j))
    have h2 := hweak c'
    have h3 : ((φ j).1 : C) = c' := by rw [hj]
    rw [Fin.le_def]
    have h5 : (((φ 0).1 : C) : Fin (m + 1)).val ≤ (((φ j).1 : C) : Fin (m + 1)).val := h1
    rw [h3] at h5
    rw [← hec]
    omega
  · have := inv_entry_ne_zero hL e (compIdx e) (fun c c' h => sorted_cut c c' h) (compIdx e c')
      n φ.toEquiv hrs hcs hle hint 0 j
    have hj' : φ.toEquiv j = ⟨c', rfl⟩ := hj
    rw [hj'] at this
    simpa [hec] using this

end Padded

/-- **The converse of `lem:include` for order-paired weak squares over `Frac Λ`**: the upper
witnesses are supplied by the sorted structure of the two selections. -/
theorem converse_include_sorted {w : ℕ}
    {LA LB : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {CA IA CB IB : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w jtSeries) LA CA IA)
    (hB : IsPaddedInverse (mulMat w jtSeries) LB CB IB)
    (h0 : (0 : Fin (w + 1)) ∉ CA)
    (eA : CA ≃ IA)
    (heA : ∀ c d : CA, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eA c : Fin (w + 1)) : ℕ) < ((eA d : Fin (w + 1)) : ℕ))
    (hwA : ∀ c : CA, ((c : Fin (w + 1)) : ℕ) ≤ ((eA c : Fin (w + 1)) : ℕ))
    (eB : CB ≃ IB)
    (heB : ∀ c d : CB, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eB c : Fin (w + 1)) : ℕ) < ((eB d : Fin (w + 1)) : ℕ))
    (hwB : ∀ c : CB, ((c : Fin (w + 1)) : ℕ) ≤ ((eB c : Fin (w + 1)) : ℕ))
    (hlow : ∀ x y, x ≤ y →
      (projOpOf LB jtSeries (unitU w LA jtSeries) - projOpOf LA jtSeries (unitU w LA jtSeries) -
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (projOpOf LB jtSeries (unitU w LA jtSeries) 0)) x y = 0) :
    IA ⊆ IB ∧ CB ⊆ insert 0 CA :=
  converse_include constantCoeff_jtSeries hA hB h0
    (upperWitnessRow_of_sorted eA heA hwA hA) (upperWitnessCol_of_sorted eB heB hwB hB) hlow

end SkewRestorationClock.Operators
