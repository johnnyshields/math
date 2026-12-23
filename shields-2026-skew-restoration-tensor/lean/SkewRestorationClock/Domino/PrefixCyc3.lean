/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrefixCyc3.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.PrefixCyc2
import SkewRestorationClock.Domino.Equivariant

/-!
# The cyclic strip projection on a balanced prefix (seat at the origin)

Formalizes `shields-2026-skew-restoration-clock.tex`, `sec:private-period`.  For the cyclic padded
inverse `L` with `0 ∉ C`, a balanced prefix `[0, m]` and the restriction `prefL` of `L` to it:

* `trunc_apply`: `[z^a] (L f) = [z^a] (prefL (f mod z^{m+1}))` for `a ≤ m` and every series `f`;
* `cyc_spec_seat0`: the cyclic entries `[z^i] (cycProj L H û z^j)` with `û = 1 - L H` are the entries
  of `projOpOf prefL H u`, `u = unitU m prefL H`, on `[0, m]²`: `CycPrefixSpec`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem posEntry_zero_of_ge (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) {a j : ℕ}
    (h : a + p ≤ j) : posEntry L a j = 0 := by
  rw [posEntry_pos hp, if_neg]
  intro hle
  have h1 := Nat.div_add_mod j p
  have h2 := Nat.mod_lt j hp
  omega

theorem sLevel_eq_posEntry (hp : 0 < p) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a j : ℕ) :
    sLevel L ((a : ℤ) - ((0 + j : ℕ) : ℤ)) (0 + j) = posEntry L a j := by
  unfold posEntry
  rw [coeff_cycApply_monomial hp]
  simp

/-- **Truncation**: for `a ≤ m` the output `a` of `L f` only reads the coefficients of `f` of
degree `≤ m`, and agrees with the prefix padded inverse. -/
theorem trunc_apply (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {C I : Finset (Fin p)}
    (hL : IsPaddedInverse (phaseMat p jtSeries) L C I) (h0 : (⟨0, hp⟩ : Fin p) ∉ C) {m : ℕ}
    (hbal : (selC p C m).card = (selI p I m).card) {a : ℕ} (ha : a ≤ m) (f : LambdaField⟦X⟧) :
    coeff a (ofVec m (prefL L C I m *ᵥ coeffVec m f)) = coeff a (cycApply L f) := by
  have hI0 := zero_notMem_I hp hL h0
  obtain ⟨-, hvan⟩ := prefix_paddedInverse hp hL h0 hbal
  have ha' : a < m + 1 := by omega
  rw [coeff_ofVec_mulVec _ _ ha']
  have hpe : ∀ j : ℕ, posEntry L a j = coeff a (cycApply L (X ^ j)) := fun j => rfl
  have e1 : ∀ j ∈ Finset.range (m + 1), natEntry m (prefL L C I m) a j * coeff j f =
      coeff j f * posEntry L a j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_comm, natEntry, dif_pos ⟨ha', hj⟩]
    congr 1
    simp only [prefL, Matrix.of_apply]
    by_cases hc : (⟨a, ha'⟩ : Fin (m + 1)) ∈ selC p C m
    · by_cases hi : (⟨j, hj⟩ : Fin (m + 1)) ∈ selI p I m
      · rw [if_pos ⟨hc, hi⟩]
      · rw [if_neg (fun h => hi h.2)]
        exact (posEntry_col_zero hp hL a j (fun h => hi ((mem_selI hp hI0 _).mpr h))).symm
    · rw [if_neg (fun h => hc h.1)]
      exact (posEntry_row_zero hp hL a j (fun h => hc ((mem_selC hp h0 _).mpr h))).symm
  rw [Finset.sum_congr rfl e1]
  rw [show cycApply L f = cycApply L (X ^ 0 * f) by simp, coeff_cycApply_series hp]
  have e2 : ∀ j : ℕ, sLevel L ((a : ℤ) - ((0 + j : ℕ) : ℤ)) (0 + j) = posEntry L a j := fun j => by
    rw [hpe, coeff_cycApply_monomial hp]
    simp
  simp only [e2]
  have hz : ∀ j : ℕ, (m < j ∨ a + p ≤ j) → coeff j f * posEntry L a j = 0 := by
    intro j hj
    rcases hj with hj | hj
    · rw [hvan a j ha hj, mul_zero]
    · rw [posEntry_zero_of_ge hp L hj, mul_zero]
  have hN : (m + 1) + (a + p) = (m + 1) + (a + p) := rfl
  rw [Finset.sum_subset (Finset.range_subset_range.mpr (by omega : m + 1 ≤ (m + 1) + (a + p)))
      (fun j hj hn => hz j (by rw [Finset.mem_range] at hj hn; omega)),
    Finset.sum_subset (Finset.range_subset_range.mpr (by omega : a + p ≤ (m + 1) + (a + p)))
      (fun j hj hn => hz j (by rw [Finset.mem_range] at hj hn; omega))]

theorem coeff_mul_congr_le {f f' g g' : LambdaField⟦X⟧} {N : ℕ}
    (hf : ∀ n ≤ N, coeff n f = coeff n f') (hg : ∀ n ≤ N, coeff n g = coeff n g') {i : ℕ}
    (hi : i ≤ N) : coeff i (f * g) = coeff i (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

theorem coeff_inv_congr_le {u v : LambdaField⟦X⟧} (hu : constantCoeff u ≠ 0)
    (hv : constantCoeff v ≠ 0) {N : ℕ} (h : ∀ n ≤ N, coeff n u = coeff n v) :
    ∀ n ≤ N, coeff n u⁻¹ = coeff n v⁻¹ := by
  have hd : (X : LambdaField⟦X⟧) ^ (N + 1) ∣ v - u := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, h n (by omega), sub_self]
  obtain ⟨r, hr⟩ := hd
  have e : u⁻¹ - v⁻¹ = u⁻¹ * v⁻¹ * (v - u) := by
    have h1 : u⁻¹ * u = 1 := PowerSeries.inv_mul_cancel _ hu
    have h2 : v⁻¹ * v = 1 := PowerSeries.inv_mul_cancel _ hv
    linear_combination (-u⁻¹) * h2 + v⁻¹ * h1
  intro n hn
  have : coeff n (u⁻¹ - v⁻¹) = 0 := by
    rw [e, hr, show u⁻¹ * v⁻¹ * (X ^ (N + 1) * r) = X ^ (N + 1) * (u⁻¹ * v⁻¹ * r) by ring,
      coeff_X_pow_mul', if_neg (by omega)]
  rwa [map_sub, sub_eq_zero] at this

/-- The vector of the monomial `z^j` on the prefix. -/
theorem coeffVec_X_pow (m : ℕ) (j : Fin (m + 1)) :
    coeffVec m ((X : LambdaField⟦X⟧) ^ (j : ℕ)) = Pi.single j 1 := by
  ext k
  rw [coeffVec_apply, coeff_X_pow]
  by_cases h : (k : ℕ) = j
  · have : k = j := Fin.ext h
    subst this; simp
  · have : k ≠ j := fun hh => h (by rw [hh])
    rw [if_neg h, Pi.single_eq_of_ne this]

/-- **The cyclic strip projection is the prefix projection** (seat at the origin): the cyclic
entries `[z^i] (cycProj L H û z^j)`, `û = 1 - L H`, are the entries of `projOpOf prefL H u` on
`[0, m]²` for every balanced prefix.  This is `CycPrefixSpec` for the periodic masks of `L`. -/
theorem cyc_spec_seat0 (hp : 0 < p) {L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {C I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p jtSeries) L C I)
    (h0 : (⟨0, hp⟩ : Fin p) ∉ C) {û : LambdaField⟦X⟧}
    (hû : û = 1 - cycApply L (jtSeries : LambdaField⟦X⟧)) :
    CycPrefixSpec p (C.image Fin.val) (I.image Fin.val)
      (fun i j => sLevel (cycProj L jtSeries û) ((i : ℤ) - j) j) := by
  intro m hbal
  have hbal' : (selC p C m).card = (selI p I m).card := hbal
  obtain ⟨hpad, hvan⟩ := prefix_paddedInverse hp hL h0 hbal'
  set Lm := prefL L C I m with hLm
  have h00 : (0 : Fin (m + 1)) ∉ selC p C m := by simp [selC]
  refine ⟨Lm, unitU m Lm jtSeries, hpad, ?_, ?_⟩
  · have h := isStripSignal_smul_unitU hpad h00 (a := (1 : LambdaField)) one_ne_zero
    rw [show (PowerSeries.C (1 : LambdaField) * unitU m Lm jtSeries) = unitU m Lm jtSeries by simp]
      at h
    exact h
  · intro i j
    dsimp only
    set U := unitU m Lm jtSeries with hU
    have hag : ∀ n ≤ m, coeff n û = coeff n U := by
      intro n hn
      rw [hû, hU, unitU, map_sub, map_sub, trunc_apply hp hL h0 hbal' hn]
    have hz : coeff 0 (cycApply L (jtSeries : LambdaField⟦X⟧)) = 0 := by
      rw [show cycApply L (jtSeries : LambdaField⟦X⟧) = cycApply L (X ^ 0 * jtSeries) by simp,
        coeff_cycApply_series hp]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [sLevel_eq_posEntry hp, posEntry_row_zero hp hL 0 k (by simpa using h0), mul_zero]
    have hc0 : constantCoeff û = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hû, map_sub, coeff_zero_one, hz, sub_zero]
    have hu0 : constantCoeff U ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, ← hag 0 (Nat.zero_le _),
        coeff_zero_eq_constantCoeff_apply, hc0]
      exact one_ne_zero
    have hinv := coeff_inv_congr_le (by rw [hc0]; exact one_ne_zero) hu0 hag
    have hcyc : sLevel (cycProj L jtSeries û) ((i : ℤ) - j) j =
        coeff i (û⁻¹ * cycApply L (jtSeries * û * X ^ (j : ℕ))) := by
      rw [← coeff_cycApply_monomial hp]
      unfold cycProj
      rw [cycApply_mulMat, cycApply_mulMat, cycApply_phaseMat hp, cycApply_phaseMat hp]
    have e1 : mulMat m (jtSeries * U) *ᵥ coeffVec m (X ^ (j : ℕ)) =
        coeffVec m (jtSeries * U * X ^ (j : ℕ)) := mulMat_mulVec _ _
    have e2 : mulMat m U⁻¹ *ᵥ (Lm *ᵥ coeffVec m (jtSeries * U * X ^ (j : ℕ))) =
        coeffVec m (U⁻¹ * ofVec m (Lm *ᵥ coeffVec m (jtSeries * U * X ^ (j : ℕ)))) := by
      have h := mulMat_mulVec (m := m) U⁻¹
        (ofVec m (Lm *ᵥ coeffVec m (jtSeries * U * X ^ (j : ℕ))))
      rwa [coeffVec_ofVec] at h
    have hfin : projOpOf Lm jtSeries U i j =
        coeff i (U⁻¹ * ofVec m (Lm *ᵥ coeffVec m (jtSeries * U * X ^ (j : ℕ)))) := by
      have h1 : projOpOf Lm jtSeries U i j =
          ((projOpOf Lm jtSeries U) *ᵥ coeffVec m (X ^ (j : ℕ))) i := by
        rw [coeffVec_X_pow, Matrix.mulVec_single_one]
        rfl
      rw [h1]
      have h2 : ((projOpOf Lm jtSeries U) *ᵥ coeffVec m (X ^ (j : ℕ))) =
          coeffVec m (U⁻¹ * ofVec m (Lm *ᵥ coeffVec m (jtSeries * U * X ^ (j : ℕ)))) := by
        unfold projOpOf
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, e2]
      rw [h2, coeffVec_apply]
    rw [hcyc, hfin]
    refine coeff_mul_congr_le (N := m) hinv (fun a ha => ?_) (Nat.lt_succ_iff.mp i.2)
    have hHu : coeffVec m (jtSeries * û * X ^ (j : ℕ)) =
        coeffVec m (jtSeries * U * X ^ (j : ℕ)) := by
      ext k
      rw [coeffVec_apply, coeffVec_apply]
      exact coeff_mul_congr_le (N := m) (f := jtSeries * û) (f' := jtSeries * U)
        (fun n hn => coeff_mul_congr_le (N := m) (fun _ _ => rfl) hag hn) (fun _ _ => rfl)
        (Nat.lt_succ_iff.mp k.2)
    rw [← trunc_apply hp hL h0 hbal' ha, hHu]

end SkewRestorationClock.Domino
