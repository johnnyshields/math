/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ExtremeExpansion.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.ExtremeValue
import SkewRestorationClock.Ribbon.Expansion

/-!
# The extreme entry of a component in the expansion at its pole coordinate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, `eq:border`, and `sec:ribbon-outer`, `lem:threshold`): the
extreme entry of a positive component is `1/χ_C`, with `χ_C` the pole coordinate.

The block determinant `s` of a positive component is linear in its top letter `h_ℓ`,
`s = a h_ℓ + R` with `a = (-1)^n s'` the signed corner minor (`det_jtInc_decomp`).  In the expansion
of `Expansion.exists_expansion` at the prime `s`, `ι(s) = ι(a) T`, and the extreme entry
`L[c_0, r_n] = a / s` has expansion `T⁻¹` (`extreme_expansion`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators SkewGluing MvPolynomial

theorem negOnePow_mem (ℓ : ℕ+) (k : ℕ) :
    ((-1 : Lambda) ^ k) ∈ supported ℚ {k : ℕ+ | k ≠ ℓ} :=
  Subalgebra.pow_mem _ (by simp [Subalgebra.neg_mem _ (Subalgebra.one_mem _)]) k

/-- **The block determinant is linear in its top letter.** -/
theorem det_jtInc_decomp {n : ℕ} (r c : Fin (n + 1) → ℤ) (hr : StrictMono r) (hc : StrictMono c)
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = r (Fin.last n) - c 0) :
    ∃ R : Lambda, ℓ ∉ R.vars ∧ (jtInc r c).det =
      (-1) ^ n * ((jtInc r c).submatrix (Fin.last n).succAbove
        (0 : Fin (n + 1)).succAbove).det * MvPolynomial.X ℓ + R := by
  set S : Subalgebra ℚ Lambda := supported ℚ {k : ℕ+ | k ≠ ℓ} with hS
  have hsign : ∀ k : ℕ, ((-1 : Lambda) ^ k) ∈ S := negOnePow_mem ℓ
  have hmin : ∀ j : Fin (n + 1),
      ((jtInc r c).submatrix (Fin.last n).succAbove j.succAbove).det ∈ S := fun j => by
    refine det_mem_subalgebra _ _ fun a b => jtInc_entry_mem r c hr hc ℓ hℓ _ _ ?_
    rintro ⟨h1, -⟩
    exact absurd h1 (Fin.succAbove_ne _ a)
  refine ⟨∑ j ∈ Finset.univ.erase (0 : Fin (n + 1)), (-1) ^ ((Fin.last n : Fin (n + 1)).val +
      j.val) * jtInc r c (Fin.last n) j *
        ((jtInc r c).submatrix (Fin.last n).succAbove j.succAbove).det, ?_, ?_⟩
  · refine notMem_vars_of_mem_supported (Subalgebra.sum_mem _ fun j hj => ?_)
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hsign _)
      (jtInc_entry_mem r c hr hc ℓ hℓ _ _ (fun h => hj0 h.2))) (hmin j)
  · rw [Matrix.det_succ_row _ (Fin.last n), ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
    simp only [Fin.val_last, Fin.val_zero, add_zero]
    have : jtInc r c (Fin.last n) 0 = MvPolynomial.X ℓ := by
      simp only [jtInc, Matrix.of_apply]
      have : r (Fin.last n) - c 0 = ((ℓ : ℕ) : ℤ) := hℓ.symm
      rw [this, hh_natCast, hPos_pnat]
    rw [this]
    ring

/-- **The extreme entry as a quotient of block determinants.**  With `r_i = e c_i`, the entry
`L[c_0, r_n]` of the padded inverse is `(-1)^n s' / s`, `s` the block determinant and `s'` the
corner minor. -/
theorem extreme_entry_formula {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (b : C → ℕ) (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin (n + 1) ≃ {c : C // b c = k}) :
    L (φ 0).1 (e (φ (Fin.last n)).1) =
      (-1) ^ n * algebraMap Lambda LambdaField
        ((jtInc (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))).submatrix (Fin.last n).succAbove
          (0 : Fin (n + 1)).succAbove).det /
        algebraMap Lambda LambdaField
          (jtInc (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
            (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))).det ∧
      algebraMap Lambda LambdaField
        (jtInc (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))).det ≠ 0 := by
  set r : Fin (n + 1) → ℤ := fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) with hrdef
  set c : Fin (n + 1) → ℤ := fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) with hcdef
  have hmul := fiber_inv_mul hL e b hcut k (n + 1) φ
  have hv := inv_entry_extreme _ _ hmul
  have hS : (Matrix.of fun i j : Fin (n + 1) => mulMat m jtSeries (e (φ i).1) (φ j).1) =
      (jtInc r c).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, jtInc, mulMat_jt_apply]
    rfl
  rw [hS] at hv
  simp only [Matrix.of_apply] at hv
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
  have hdet : (Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
      mulMat m jtSeries (e (φ i).1) (φ j).1)) ≠ 0 := Matrix.det_ne_zero_of_left_inverse hmul
  rw [hS, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
  refine ⟨?_, hdet⟩
  rw [hv]

/-- **`ι(Φ) = T⁻¹`.**  Let a positive component have increasing rows and columns with
`c_{t+1} ≤ r_t`, and `ℓ = r_n - c_0`.  There is a field map `ι` from `Frac Λ` to Laurent series
over the ordered field `KK`, with `ι(p) = C(image of p)` for every `p` free of `h_ℓ`, in which the
extreme entry `Φ = L[c_0, r_n]` has `ι(Φ) = T⁻¹`: a simple pole with leading coefficient one at the
prime `s`, the block determinant. -/
theorem extreme_expansion {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (b : C → ℕ) (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin (n + 1) ≃ {c : C // b c = k})
    (hr : StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
    (hc : StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))
    (hint : ∀ t : Fin n, ((((φ t.succ).1 : C) : Fin (m + 1)).val : ℤ) ≤
      (((e (φ t.castSucc).1 : Fin (m + 1)) : ℕ) : ℤ))
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = (((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) : ℤ) -
      ((((φ 0).1 : C) : Fin (m + 1)).val : ℤ)) :
    ∃ ι : LambdaField →+* LaurentSeries KK,
      (∀ p : Lambda, ℓ ∉ p.vars → ι (algebraMap Lambda LambdaField p) =
        HahnSeries.C (toLexHom (letterHom p))) ∧
      ι (L (φ 0).1 (e (φ (Fin.last n)).1)) = HahnSeries.single (-1 : ℤ) (1 : KK) := by
  set r : Fin (n + 1) → ℤ := fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) with hrdef
  set c : Fin (n + 1) → ℤ := fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) with hcdef
  obtain ⟨hform, hs0⟩ := extreme_entry_formula hL e b hcut k n φ
  obtain ⟨R, hR, hdecomp⟩ := det_jtInc_decomp r c hr hc ℓ hℓ
  set s' := ((jtInc r c).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove).det
    with hs'
  have hs1 : s' ≠ 0 := jtInc_minor_det_ne_zero r c hr hc hint
  have ha0 : ((-1 : Lambda) ^ n * s') ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hs1
  have hav : ℓ ∉ ((-1 : Lambda) ^ n * s').vars := by
    have hsub : ((-1 : Lambda) ^ n * s') ∈ supported ℚ {k : ℕ+ | k ≠ ℓ} := by
      refine Subalgebra.mul_mem _ (negOnePow_mem ℓ n) ?_
      refine det_mem_subalgebra _ _ fun a b' => jtInc_entry_mem r c hr hc ℓ hℓ _ _ ?_
      rintro ⟨h1, -⟩
      exact absurd h1 (Fin.succAbove_ne _ a)
    exact notMem_vars_of_mem_supported hsub
  obtain ⟨ι, h1, h2⟩ := exists_expansion (F := LambdaField) ℓ ((-1 : Lambda) ^ n * s') R hav hR ha0
  refine ⟨ι, h1, ?_⟩
  rw [hdecomp] at hform hs0
  have ha' : (-1 : LambdaField) ^ n * algebraMap Lambda LambdaField s' =
      algebraMap Lambda LambdaField ((-1 : Lambda) ^ n * s') := by
    simp [map_mul, map_pow, map_neg]
  rw [hform, ha', map_div₀, h1 _ hav, h2]
  have hla : (HahnSeries.C (toLexHom (letterHom ((-1 : Lambda) ^ n * s'))) :
      LaurentSeries KK) ≠ 0 := by
    intro h0
    have hn : toLexHom (letterHom ((-1 : Lambda) ^ n * s')) ≠ 0 :=
      (map_ne_zero_iff _ toLexHom_injective).mpr ((map_ne_zero_iff _ letterHom_injective).mpr ha0)
    generalize toLexHom (letterHom ((-1 : Lambda) ^ n * s')) = u at h0 hn
    have := congrArg (fun x : LaurentSeries KK => x.coeff 0) h0
    simp at this
    exact hn this
  have hT : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) *
      HahnSeries.single (-1 : ℤ) (1 : KK) = 1 := by
    rw [HahnSeries.single_mul_single]; simp
  have hT0 : (HahnSeries.single (1 : ℤ) (1 : KK) : LaurentSeries KK) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hT; exact zero_ne_one hT
  rw [div_eq_iff (mul_ne_zero hla hT0)]
  linear_combination (-(HahnSeries.C (toLexHom (letterHom ((-1 : Lambda) ^ n * s'))) :
    LaurentSeries KK)) * hT

end SkewRestorationClock.Ribbon
