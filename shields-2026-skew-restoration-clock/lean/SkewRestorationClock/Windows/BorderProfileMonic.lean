/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BorderLocalMonic
import SkewRestorationClock.Windows.BordersMatch

/-!
# The signed border product of an actual profile

`eq:borders` in «Whole components and the two end windows»: the cleared regular
numerator of the normalized parent reduces to the signed product of the border monics.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators Finset Matrix PowerSeries MvPolynomial

namespace MateData

variable {f : Lambda} {s : ℕ} (D : MateData f s)

/-- The retained Schur matrix with the common denominator `q` cleared. -/
noncomputable def retainedNumerators : Matrix (Fin (D.r + 1)) (Fin (D.r + 1)) Lambda :=
  borderNumerators D.data.card_eq (fun i => D.e i) (fun j => D.a j) toep

private theorem q_ne_zero : D.q ≠ 0 := by
  intro h
  apply D.q_ne
  change D.q ∈ Ideal.span {f}
  rw [h]
  exact Ideal.zero_mem _

private theorem numerator_zero {i j : Fin (D.r + 1)} (hij : (i : ℕ) + 1 < j) :
    D.retainedNumerators i j = 0 := by
  obtain ⟨u, hu⟩ := bd_append_sign (R := Lambda) D.Qr D.Qc D.data.card_eq
    (D.data.e_not_mem i (by omega)) (D.data.a_not_mem j (by omega))
  have h := D.data.phi_zero (i := (i : ℕ)) (j := (j : ℕ)) (by omega) (by omega)
  unfold phiMinor at h
  rw [hu toep] at h
  change (u : Lambda) * D.retainedNumerators i j = 0 at h
  rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h

private theorem numerator_diag (i : Fin (D.r + 1)) :
    D.retainedNumerators i i * D.cof i = D.q * zMinor toep D.Qr D.Qc D.a D.e i := by
  have hi : (i : ℕ) ≤ D.r := by omega
  have h := appended_local_monic toep toep_lower D.data.card_eq D.q_ne_zero
    (D.a_lt_e hi).le (D.data.e_not_mem i hi) (D.data.a_not_mem i hi)
    (D.data.bal_a i hi) (D.data.bal_e i hi)
  change D.retainedNumerators i i * D.cof i = D.q * _ at h
  rw [D.zMinor_eq hi]
  exact h

private theorem numerator_next (i : Fin D.r) (hs : 0 < s)
    (hocc : ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e i = ((ε : ℤ) : Lambda) * f) :
    D.retainedNumerators i.castSucc i.succ * pderiv s.toPNat' f = D.q * f := by
  classical
  have hi : (i : ℕ) < D.r := i.isLt
  have hlt := D.data.open_lt i hi
  have hei := D.data.e_not_mem i (by omega)
  have haj := D.data.a_not_mem (i + 1) (by omega)
  let W := window D.Qr (D.a (i + 1)) (D.e i + 1)
  let V := window D.Qc (D.a (i + 1)) (D.e i + 1)
  have he : ∀ x ∈ W, x < D.e i := by
    intro x hx
    simp only [W, window, above, mem_filter] at hx
    have hne : x ≠ D.e i := fun h => hei (h ▸ hx.1.1)
    omega
  have ha : ∀ x ∈ V, D.a (i + 1) < x := by
    intro x hx
    simp only [V, window, above, mem_filter] at hx
    have hne : x ≠ D.a (i + 1) := fun h => haj (h ▸ hx.1.1)
    omega
  obtain ⟨ε, hε⟩ := hocc
  have hZ : bd toep (insert (D.e i) W) (insert (D.a (i + 1)) V) = ((ε : ℤ) : Lambda) * f := by
    rw [← hε, occMinor, window_insert_row hlt.le, window_insert_col hlt.le]
  have hℓ : (s.toPNat' : ℕ) = D.e i - D.a (i + 1) := by
    rw [D.e_eq i hi, Nat.toPNat'_coe, ite_eq_left hs]
    omega
  have hC := corner_coeff rfl (D.occ_window_card hi).symm he ha hlt s.toPNat' hℓ
    (free_unit _ ε) hZ
  have h := appended_local_monic toep toep_lower D.data.card_eq D.q_ne_zero hlt.le hei haj
    (D.data.bal_a (i + 1) (by omega)) (D.data.bal_e i (by omega))
  change D.retainedNumerators i.castSucc i.succ * ((-1) ^ W.card * bd toep W V) = D.q * _ at h
  rw [hC, hZ] at h
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using h

/-- The determinant of the cleared retained matrix reduces to the product of the actual
border monics after multiplying by their nonzero cofactors. -/
theorem retained_reduction (hf : Prime f) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (hocc : ∀ i, i < D.r → ∃ ε : ℤˣ, occMinor D.Qr D.Qc D.a D.e i = ((ε : ℤ) : Lambda) * f) :
    D.retainedNumerators.det * (∏ i : Fin (D.r + 1), D.cof i) -
      D.q ^ (D.r + 1) * D.zProd ∈ Ideal.span {f} := by
  classical
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have htri := hessenberg_det_sub_prod_mem f D.retainedNumerators
    (fun i j hij => D.numerator_zero hij) (fun i j hij => by
      have hi : (i : ℕ) < D.r := by have := j.isLt; omega
      let k : Fin D.r := ⟨i, hi⟩
      have h1 : k.castSucc = i := rfl
      have h2 : k.succ = j := Fin.ext hij
      have hn := D.numerator_next k hs (hocc k hi)
      rw [h1, h2] at hn
      have : D.retainedNumerators i j * pderiv s.toPNat' f ∈ Ideal.span {f} := by
        rw [hn]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f)
      exact (hprime.mem_or_mem this).resolve_right hd)
  have hprod : (∏ i : Fin (D.r + 1), D.retainedNumerators i i) *
        (∏ i : Fin (D.r + 1), D.cof i) = D.q ^ (D.r + 1) * D.zProd := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun i _ => D.numerator_diag i),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fin.prod_univ_eq_prod_range]
    rfl
  rw [← hprod, ← sub_mul]
  exact Ideal.mul_mem_right _ _ htri

end MateData

namespace ProfileOcc

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)

/-- The signed common-denominator numerator representing the parent after clearing all
selected occurrences. -/
noncomputable def borderNumerator : Lambda := (-1) ^ O.r * O.mate.retainedNumerators.det

/-- The exact signed border identity, with nonzero denominators on the normal.
The first equality identifies the regular representative of `f_monic^r χ_parent`.
The congruence gives its residue as `(-1)^r` times the product of the reduced monics. -/
theorem signed_border_identity (hf : Prime f) (hs : 0 < s)
    (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    let α := algebraMap Lambda LambdaField
    let d := pderiv s.toPNat' f
    let q := O.mate.q
    let C := ∏ i : Fin (O.r + 1), O.mate.cof i
    let χ := coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    (α f / α d) ^ O.r * χ = α O.borderNumerator / α (q ^ (O.r + 1)) ∧
      O.borderNumerator * C - (-1) ^ O.r * q ^ (O.r + 1) * O.mate.zProd ∈ Ideal.span {f} ∧
      q ^ (O.r + 1) ∉ Ideal.span {f} ∧ C ∉ Ideal.span {f} := by
  classical
  let D := O.mate
  let α := algebraMap Lambda LambdaField
  let d := pderiv s.toPNat' f
  let q := D.q
  let χ := coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
  let W := borderSchur D.data.card_eq (fun i : Fin (O.r + 1) => D.e i) (fun i => D.a i) α toep
  have hα := IsFractionRing.injective Lambda LambdaField
  have hq : α q ≠ 0 := fun h => D.q_ne_zero (hα (by rwa [map_zero]))
  have hd0 : α d ≠ 0 := by
    intro h
    have hz : d = 0 := hα (by rwa [map_zero] : α d = α 0)
    apply hd
    change d ∈ Ideal.span {f}
    rw [hz]
    exact Ideal.zero_mem _
  have hr : D.r = O.r := rfl
  have hz (i j : Fin (O.r + 1)) (hij : (i : ℕ) + 1 < j) : W i j = 0 := by
    change (α q)⁻¹ * α (D.retainedNumerators i j) = 0
    rw [D.numerator_zero hij, map_zero, mul_zero]
  have hnext (i : Fin O.r) : W i.castSucc i.succ = α f / α d := by
    have h := congrArg α (D.numerator_next i hs (O.mate_occ_eq i.isLt))
    simp only [map_mul] at h
    change α (D.retainedNumerators i.castSucc i.succ) * α d = α q * α f at h
    change (α q)⁻¹ * α (D.retainedNumerators i.castSucc i.succ) = α f / α d
    apply (eq_div_iff hd0).2
    rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have hE : Function.Injective (fun i : Fin (O.r + 1) => D.e i) := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (ne_of_lt (D.data.e_lt h' (by omega)) h).elim
    · exact h'
    · exact (ne_of_lt (D.data.e_lt h' (by omega)) h.symm).elim
  have hA : Function.Injective (fun i : Fin (O.r + 1) => D.a i) := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (ne_of_lt (D.data.a_lt h' (by omega)) h).elim
    · exact h'
    · exact (ne_of_lt (D.data.a_lt h' (by omega)) h.symm).elim
  have hparent := border_parent_cleared D.data.card_eq (b := fun i : Fin (O.r + 1) => D.e i)
    (a := fun i => D.a i) α toep hq hE hA (fun i => D.data.e_not_mem i (by omega))
    (fun i => D.data.a_not_mem i (by omega)) (α f / α d) hz hnext
  dsimp only at hparent
  rw [univ_image_fin_eq_range_image, univ_image_fin_eq_range_image] at hparent
  change (-1 : LambdaField) ^ O.r * W.det *
      α (bd (bump toep (O.e O.r) (O.a 0)) (D.Qr ∪ (range (O.r + 1)).image D.e)
        (D.Qc ∪ (range (O.r + 1)).image D.a) - D.fullMinor) =
    (α f / α d) ^ O.r * α D.fullMinor at hparent
  have hchange : bd (bump toep (O.e O.r) (O.a 0)) (D.Qr ∪ (range (O.r + 1)).image D.e)
        (D.Qc ∪ (range (O.r + 1)).image D.a) - D.fullMinor = (-1) ^ n * D.properMinor := by
    change bd _ (OccFlags.Qr (profRows P) O.r O.e ∪ (range (O.r + 1)).image O.e)
      (OccFlags.Qc (profCols P) O.r O.a ∪ (range (O.r + 1)).image O.a) - D.fullMinor = _
    rw [O.flags.full_eq.1, O.flags.full_eq.2, O.flags.e_last, O.flags.a_zero]
    rw [bd_bump_extreme toep (profRows_card P) (profCols_card P) O.flags.rows_lt O.flags.cols_pos,
      bd_profile_proper, O.mate_full, O.mate_proper, ← profRows_full, ← profCols_full,
      bd_profile_full]
    ring
  rw [hchange, O.mate_proper, O.mate_full, Prof.det_full_eq P, map_mul, map_pow, map_neg, map_one]
    at hparent
  have hpn : α (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 := by
    rw [← Prof.det_properSquare P]
    exact Prof.det_properSquare_ne_zero P
  have hair : (α f / α d) ^ O.r * χ = (-1 : LambdaField) ^ O.r * W.det := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) hpn)
    linear_combination -hparent
  have hwdet : W.det = α D.retainedNumerators.det / α (q ^ (O.r + 1)) := by
    unfold W borderSchur
    rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_pow, inv_pow, div_eq_mul_inv, mul_comm]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change _ = α ((-1) ^ O.r * D.retainedNumerators.det) / α (q ^ (O.r + 1))
    rw [hair, hwdet, map_mul, map_pow α (-1 : Lambda), map_neg, map_one, mul_div_assoc]
  · have h := D.retained_reduction hf hs hd (fun _ hi => O.mate_occ_eq hi)
    have h' := Ideal.mul_mem_left _ ((-1 : Lambda) ^ O.r) h
    rw [mul_sub] at h'
    change ((-1 : Lambda) ^ O.r * D.retainedNumerators.det) *
        (∏ i : Fin (D.r + 1), D.cof i) -
      (-1 : Lambda) ^ O.r * D.q ^ (D.r + 1) * D.zProd ∈ Ideal.span {f}
    simpa only [mul_assoc] using h'
  · exact fun h => D.q_ne ((Ideal.span_singleton_prime hf.ne_zero).2 hf |>.mem_of_pow_mem _ h)
  · intro h
    have hP := (Ideal.span_singleton_prime hf.ne_zero).2 hf
    rw [Finset.prod_eq_multiset_prod, hP.multiset_prod_mem_iff_exists_mem] at h
    obtain ⟨x, hx, hxf⟩ := h
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (D.valid_border hfs (show (i : ℕ) ≤ D.r by omega)).c_ne hxf

/-- Reduction of the normalized parent is the signed product of the actual border monics. -/
theorem signed_border_reduction (hf : Prime f) (hs : 0 < s)
    (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    let α := algebraMap Lambda LambdaField
    let d := pderiv s.toPNat' f
    let χ := coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
    FSmall f ((α f / α d) ^ O.r * χ - (-1) ^ O.r *
      ∏ i : Fin (O.r + 1),
        α (zMinor toep O.mate.Qr O.mate.Qc O.mate.a O.mate.e i) / α (O.mate.cof i)) := by
  classical
  let D := O.mate
  let α := algebraMap Lambda LambdaField
  let Q := D.q ^ (O.r + 1)
  let C := ∏ i : Fin (O.r + 1), D.cof i
  obtain ⟨h, hred, hQ, hC⟩ := O.signed_border_identity hf hs hfs hd
  have hprime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  have hden (x : Lambda) (hn : x ∉ Ideal.span {f}) : α x ≠ 0 := by
    intro hz
    have hx : x = 0 := IsFractionRing.injective Lambda LambdaField (by rwa [map_zero])
    exact hn (hx ▸ Ideal.zero_mem _)
  have hdenA := hden Q hQ
  have hdenB := hden C hC
  have hprod :
      (∏ i : Fin (O.r + 1),
        α (zMinor toep D.Qr D.Qc D.a D.e i) / α (D.cof i)) = α D.zProd / α C := by
    rw [Finset.prod_div_distrib, show α C = ∏ i : Fin (O.r + 1), α (D.cof i) from map_prod ..,
      ← map_prod, Fin.prod_univ_eq_prod_range]
    rfl
  have hS : α ((-1 : Lambda) ^ O.r) = (-1 : LambdaField) ^ O.r := by simp [α]
  dsimp only
  rw [h, hprod]
  refine ⟨O.borderNumerator * C - (-1) ^ O.r * Q * D.zProd, Q * C, hred, ?_, ?_⟩
  · exact fun hm => (hprime.mem_or_mem hm).elim hQ hC
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, hS]
    change (α O.borderNumerator / α Q -
      (-1) ^ O.r * (α D.zProd / α C)) * (α Q * α C) =
        α O.borderNumerator * α C - (-1) ^ O.r * α Q * α D.zProd
    field_simp [hdenA, hdenB]

end ProfileOcc

end SkewRestorationClock.Windows
