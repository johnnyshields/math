/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Principal

/-!
# The post-switch inputs at a switch above the grid

Formalizes the argument of `shields-2026-skew-existence-ayb.tex`, `subsec:physical-growth`, for
`q > p`: at each positive `s < p` with the carrier cleared, `beta[s] = -(N-q) α`,
`∂_{h_q} (chi_P rho[s]) = -q α`, so `rho[s] = -q α`, and `lem:first-coefficient` gives `α = 0`.

* `pderiv_properDet_eq_zero`: the proper determinant is free of a letter which every pair of
  boundary positions at that distance separates by a cut.
* `eq_zero_of_nil`: the integration at the root of `chi_P`.
* `ratio_test`: two first differences in a rational ratio other than `±1` vanish.
* `post_agree`: the normalizing substitution is trivial through the cleared grades.

**Differs from the paper's route.**  The integration is replaced by differentiating
`τ + chi τ' = 0` repeatedly, which needs only that some derivative of `τ` vanishes.
-/

namespace SkewExistenceAyb.FullDiagonal

open SkewGluing SkewRestorationClock.Words Function Finset
open MvPolynomial (pderiv monomial supported)
open PowerSeries (coeff X)

/-! ## The letters of the proper determinant -/

/-- **A letter which cuts separate.**  If every proper column `y` and proper row `x = y + ℓ` of a
connected word are separated by a cut, then the proper determinant does not involve `h_ℓ`. -/
theorem pderiv_properDet_eq_zero {E : Diagram} (hE : IsConnectedSkew E) (S : Seats E) (ℓ : ℕ+)
    (hcut : ∀ y ∈ boundaryY E, ∀ x ∈ boundaryX E, 1 ≤ y → x < span E → y + (ℓ : ℕ) = x →
      ∃ m, y ≤ m ∧ m < x ∧ heightB E m = 1) :
    pderiv ℓ S.properDet = 0 := by
  classical
  have term : ∀ σ : Equiv.Perm (Fin S.rows),
      pderiv ℓ (∏ i, S.properMatrix (σ i) i) = 0 := by
    intro σ
    by_cases h0 : ∃ i, S.properMatrix (σ i) i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [prod_eq_zero (f := fun i => S.properMatrix (σ i) i) (mem_univ i) hi, map_zero]
    have le : ∀ i, S.properY i ≤ S.properX (σ i) := fun i => by
      by_contra c
      refine h0 ⟨i, ?_⟩
      rw [Seats.properMatrix, Matrix.of_apply]
      exact hh_of_neg (by omega)
    have ne : ∀ i, (S.properX (σ i) : ℤ) - S.properY i ≠ (ℓ : ℕ) := by
      intro i0 e
      have hx : S.properX (σ i0) ∈ boundaryX E := S.mem_boundaryX.mpr ⟨_, rfl⟩
      have hy : S.properY i0 ∈ boundaryY E := S.mem_boundaryY.mpr ⟨_, rfl⟩
      obtain ⟨m, hym, hmx, hm⟩ := hcut _ hy _ hx (S.y_succ_pos i0) (S.properX_lt _) (by omega)
      have hxlt := S.properX_lt (σ i0)
      -- at a cut there are as many proper rows as proper columns
      have cardX : ((boundaryX E).filter (· ≤ m)).card
          = (univ.filter fun i => S.properX i ≤ m).card := by
        symm
        refine card_bij (fun i _ => S.properX i) (fun i hi => ?_) (fun i _ j _ e => ?_)
          (fun k hk => ?_)
        · exact mem_filter.2 ⟨S.mem_boundaryX.mpr ⟨_, rfl⟩, (mem_filter.1 hi).2⟩
        · exact S.properX_mono.injective e
        · obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
          obtain ⟨j, hj⟩ := S.mem_boundaryX.mp hk1
          have : j ≠ Fin.last S.rows := fun c => by
            rw [c, S.x_last] at hj
            omega
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr this
          exact ⟨j', mem_filter.2 ⟨mem_univ _, hj.le.trans hk2⟩, hj⟩
      have cardY : ((boundaryY E).filter (· ≤ m)).card
          = (univ.filter fun i => S.properY i ≤ m).card + 1 := by
        have h1 : (boundaryY E).filter (· ≤ m)
            = insert 0 ((univ.filter fun i => S.properY i ≤ m).image S.properY) := by
          ext k
          rw [mem_filter, mem_insert, mem_image]
          constructor
          · rintro ⟨hk1, hk2⟩
            obtain ⟨j, hj⟩ := S.mem_boundaryY.mp hk1
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact Or.inl (by rw [← hj, S.y_zero])
            · exact Or.inr ⟨j', mem_filter.2 ⟨mem_univ _, hj.le.trans hk2⟩, hj⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨S.mem_boundaryY.mpr ⟨0, S.y_zero⟩, Nat.zero_le _⟩
            · exact ⟨S.mem_boundaryY.mpr ⟨_, rfl⟩, (mem_filter.1 hj).2⟩
        rw [h1, card_insert_of_notMem, card_image_of_injective _ S.properY_mono.injective]
        rw [mem_image]
        rintro ⟨j, -, hj⟩
        have : 0 < S.properY j := S.y_succ_pos j
        omega
      have count : (univ.filter fun i => S.properY i ≤ m).card
          = (univ.filter fun i => S.properX i ≤ m).card := by
        have h1 := heightB_eq_card hE (c := m) (by omega)
        rw [hm] at h1
        omega
      have sub : (univ.filter fun i => S.properX (σ i) ≤ m)
          = univ.filter fun i => S.properY i ≤ m := by
        refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
        · exact mem_filter.2 ⟨mem_univ _, (le i).trans (mem_filter.1 hi).2⟩
        · rw [count]
          refine le_of_eq (card_bij (fun i _ => σ i) (fun i hi => ?_) (fun i _ j _ e => ?_)
            (fun k hk => ?_)).symm
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2⟩
          · exact σ.injective e
          · exact ⟨σ.symm k, mem_filter.2 ⟨mem_univ _, by simpa using (mem_filter.1 hk).2⟩,
              by simp⟩
      have : i0 ∈ univ.filter fun i => S.properX (σ i) ≤ m := by
        rw [sub]
        exact mem_filter.2 ⟨mem_univ _, hym⟩
      have := (mem_filter.1 this).2
      omega
    have : (∏ i, S.properMatrix (σ i) i) ∈ supported ℚ {k : ℕ+ | k ≠ ℓ} := by
      refine prod_mem fun i _ => ?_
      rw [Seats.properMatrix, Matrix.of_apply]
      exact SkewGluing.hh_mem_supported _ ℓ (ne i)
    exact MvPolynomial.pderiv_eq_zero_of_notMem_vars fun c => (MvPolynomial.mem_supported.mp this c) rfl
  rw [← Seats.det_properMatrix, Matrix.det_apply, map_sum]
  refine sum_eq_zero fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, term, smul_zero]

/-! ## The integration at the root of the monic -/

/-- Some iterate of `∂_{h_ℓ}` kills `τ`. -/
def Nil (ℓ : ℕ+) (τ : HField) : Prop := ∃ K : ℕ, (dh ℓ)^[K] τ = 0

section

variable (ℓ : ℕ+)

theorem iterate_dh_zero (K : ℕ) : (dh ℓ)^[K] (0 : HField) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => rw [iterate_succ_apply, dh_zero, ih]

theorem iterate_dh_add (K : ℕ) (a b : HField) :
    (dh ℓ)^[K] (a + b) = (dh ℓ)^[K] a + (dh ℓ)^[K] b := by
  induction K generalizing a b with
  | zero => rfl
  | succ K ih => rw [iterate_succ_apply, iterate_succ_apply, iterate_succ_apply, dh_add, ih]

theorem iterate_dh_mul_const {w : HField} (hw : dh ℓ w = 0) (K : ℕ) (a : HField) :
    (dh ℓ)^[K] (a * w) = (dh ℓ)^[K] a * w := by
  induction K generalizing a with
  | zero => rfl
  | succ K ih =>
    rw [iterate_succ_apply, iterate_succ_apply, dh_mul, hw, mul_zero, add_zero, ih]

theorem Nil.add {a b : HField} (ha : Nil ℓ a) (hb : Nil ℓ b) : Nil ℓ (a + b) := by
  obtain ⟨K, hK⟩ := ha
  obtain ⟨L, hL⟩ := hb
  have more : ∀ (c : HField) (m n : ℕ), (dh ℓ)^[m] c = 0 → (dh ℓ)^[n + m] c = 0 :=
    fun c m n h => by rw [iterate_add_apply, h, iterate_dh_zero]
  refine ⟨L + K, ?_⟩
  rw [iterate_dh_add, more a K L hK, add_comm L K, more b L K hL, add_zero]

theorem Nil.zero : Nil ℓ 0 := ⟨0, rfl⟩

theorem Nil.sum {ι : Type*} (s : Finset ι) (f : ι → HField) (h : ∀ i ∈ s, Nil ℓ (f i)) :
    Nil ℓ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Nil.zero ℓ
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add ℓ (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Nil.mul_const {a w : HField} (ha : Nil ℓ a) (hw : dh ℓ w = 0) : Nil ℓ (a * w) := by
  obtain ⟨K, hK⟩ := ha
  exact ⟨K, by rw [iterate_dh_mul_const ℓ hw, hK, zero_mul]⟩

theorem Nil.const {w : HField} (hw : dh ℓ w = 0) : Nil ℓ w := ⟨1, hw⟩

/-- A polynomial in the letters is killed by some iterate of `∂_{h_ℓ}`. -/
theorem Nil.poly (p : Lambda) : Nil ℓ (algebraMap Lambda HField p) := by
  have iter : ∀ (K : ℕ) (p : Lambda),
      (dh ℓ)^[K] (algebraMap Lambda HField p) = algebraMap Lambda HField ((pderiv ℓ)^[K] p) := by
    intro K
    induction K with
    | zero => intro p; rfl
    | succ K ih =>
      intro p
      rw [iterate_succ_apply, iterate_succ_apply, dh_algebraMap, ih]
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    have key : ∀ (n : ℕ) (s : ℕ+ →₀ ℕ) (a : ℚ), s ℓ = n →
        (pderiv ℓ)^[n + 1] (monomial s a) = 0 := by
      intro n
      induction n with
      | zero =>
        intro s a hs
        rw [zero_add, iterate_one, MvPolynomial.pderiv_monomial, hs, Nat.cast_zero, mul_zero, map_zero]
      | succ n ih =>
        intro s a hs
        rw [iterate_succ_apply, MvPolynomial.pderiv_monomial]
        refine ih _ _ ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hs, Nat.add_sub_cancel]
    exact ⟨s ℓ + 1, by rw [iter, key _ s a rfl, map_zero]⟩
  | add p q hp hq =>
    rw [map_add]
    exact hp.add ℓ hq

/-- **Integration at the root.**  If `χ` has unit slope in `h_ℓ`, some derivative of `τ` vanishes
and `τ + χ ∂τ = 0`, then `τ = 0`. -/
theorem eq_zero_of_nil {χ τ : HField} (hχ : dh ℓ χ = 1) (hτ : Nil ℓ τ)
    (h : τ + χ * dh ℓ τ = 0) : τ = 0 := by
  obtain ⟨K, hK⟩ := hτ
  set g : ℕ → HField := fun k => (dh ℓ)^[k] τ with hg
  have hsucc : ∀ k, g (k + 1) = dh ℓ (g k) := fun k => by
    simp only [hg]
    rw [iterate_succ_apply']
  have nat : ∀ k : ℕ, dh ℓ (k : HField) = 0 := fun k => by
    have := dh_algebraMap ℓ (k : Lambda)
    simpa using this
  have rel : ∀ k : ℕ, ((k + 1 : ℕ) : HField) * g k + χ * g (k + 1) = 0 := by
    intro k
    induction k with
    | zero => simpa [hg] using h
    | succ k ih =>
      have := congrArg (dh ℓ) ih
      rw [dh_add, dh_mul, dh_mul, nat, hχ, ← hsucc, ← hsucc, zero_mul, zero_add, one_mul,
        dh_zero] at this
      rw [← this]
      push_cast
      ring
  have down : ∀ j, g (K - j) = 0 := by
    intro j
    induction j with
    | zero => exact hK
    | succ j ih =>
      rcases Nat.lt_or_ge j K with hj | hj
      swap
      · rwa [show K - (j + 1) = K - j by omega]
      have := rel (K - (j + 1))
      rw [show K - (j + 1) + 1 = K - j by omega, ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have := down K
  rwa [Nat.sub_self] at this

end

/-! ## The ratio test -/

/-- **Two first differences in a rational ratio other than `±1` vanish**
(`lem:first-coefficient`). -/
theorem ratio_test {A B A' B' : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B') {s : ℕ} (sA : s < span A)
    (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t) {x : HField}
    {r : ℚ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ -1) (e : uA hB s - uA hA s = x)
    (e' : uA hB' s - uA hA' s = algebraMap ℚ HField r * x) : x = 0 := by
  by_contra hx
  have first : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      s < span A → s < span B → (∀ t < s, uA hA t = uA hB t) → uA hB s - uA hA s ≠ 0 →
        Coefficient.GaussUnit (uA hB s - uA hA s) := by
    intro A B hA hB sA sB low ne
    set L := span A + span B with hL
    have pA := SkewRestorationClock.Words.span_pos hA
    have pB := SkewRestorationClock.Words.span_pos hB
    obtain ⟨J, hJ, Js, Ju⟩ := exists_pad hA (L := L) (by omega)
    obtain ⟨K, hK', Ks, Ku⟩ := exists_pad hB (L := L) (by omega)
    have ds : uA hK' s - uA hJ s = uA hB s - uA hA s := by rw [Ju s sA, Ku s sB]
    have nt : ¬ IsTranslate J K := by
      intro t
      have w : uA hJ = uA hK' := uA_congr hJ hK' (Js.trans Ks.symm) fun k hk =>
        words_of_isTranslate hJ t hk
      rw [w, sub_self] at ds
      exact ne ds.symm
    obtain ⟨l, -, -, -, -, lu, -, gu⟩ := Coefficient.first_coefficient hJ hK' Js Ks nt
    have ls : l = s := by
      rcases lt_trichotomy l s with q | q | q
      · exact absurd (by rw [Ju l (by omega), Ku l (by omega), low l q, sub_self]) gu.ne_zero
      · exact q
      · rw [lu s q, sub_self] at ds
        exact absurd ds.symm ne
    rw [ls, ds] at gu
    exact gu
  have hr : algebraMap ℚ HField r ≠ 0 := by
    rwa [Ne, map_eq_zero]
  have g1 := first hA hB sA sB low (e ▸ hx)
  have g2 := first hA' hB' sA' sB' low' (e' ▸ mul_ne_zero hr hx)
  rw [e] at g1
  rw [e'] at g2
  rcases Coefficient.GaussUnit.ratio_eq_one_or g1 g2 r rfl with h | h
  · exact hr1 h
  · exact hr2 h

/-! ## The post-switch inputs -/

/-- Series of constant term `1` with `A / B = 1` below `z^s` agree below `z^s`, and at `z^s` their
difference is the coefficient of `A / B`. -/
theorem coeff_of_quot {K : Type*} [Field K] {A B : PowerSeries K}
    (hB : PowerSeries.constantCoeff B = 1) {s : ℕ} (hs : 0 < s)
    (h : ∀ t < s, coeff t (A * B⁻¹) = if t = 0 then 1 else 0) :
    (∀ t < s, coeff t A = coeff t B) ∧ coeff s A - coeff s B = coeff s (A * B⁻¹) := by
  have hB0 : PowerSeries.constantCoeff B ≠ 0 := by
    rw [hB]
    exact one_ne_zero
  have d : (X : PowerSeries K) ^ s ∣ A * B⁻¹ - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun t ht => ?_
    rw [map_sub, h t ht, PowerSeries.coeff_one, sub_self]
  obtain ⟨c, hc⟩ := d
  have e : A - B = X ^ s * (c * B) := by
    have h1 : A * B⁻¹ * B = A := by
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ hB0, mul_one]
    calc A - B = (A * B⁻¹ - 1) * B := by rw [sub_mul, one_mul, h1]
      _ = X ^ s * (c * B) := by rw [hc, mul_assoc]
  have low : ∀ t < s, coeff t A = coeff t B := fun t ht => by
    rw [← sub_eq_zero, ← map_sub, e, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  refine ⟨low, ?_⟩
  have h2 : coeff s (A * B⁻¹) = coeff 0 c := by
    have h3 := congrArg (coeff s) hc
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right hs.ne', sub_zero,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at h3
    exact h3
  rw [h2, ← map_sub, e, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hB, mul_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]

section
variable {K : Type*} [Field K]

/-- A substitution `z + O(z^{g+1})` does not change the entries below total `m + g` of an array
which vanishes below total `m`. -/
theorem substXY_eq_self {φ : PowerSeries K} {g : ℕ} (hg : 1 ≤ g)
    (hφ : ∀ k ≤ g, coeff k φ = coeff k X) {M : ℕ → ℕ → K} {m a b : ℕ}
    (hM : ∀ i j, i ≤ a → j ≤ b → i + j < m → M i j = 0) (hab : a + b < m + g) :
    substXY φ M a b = M a b := by
  have hd : (X : PowerSeries K) ^ (g + 1) ∣ φ - X := by
    refine PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_
    rw [map_sub, hφ k (by omega), sub_self]
  obtain ⟨c, hc⟩ := hd
  have e : φ = X * (1 + X ^ g * c) := by
    rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', ← hc]
    ring
  have pw : ∀ i j : ℕ, i < j + g → powC φ i j = if i = j then 1 else 0 := by
    intro i j hij
    have h1 : (X : PowerSeries K) ^ g ∣ (1 + X ^ g * c) ^ j - 1 := by
      have := sub_dvd_pow_sub_pow (1 + X ^ g * c) 1 j
      rw [one_pow, add_sub_cancel_left] at this
      exact (dvd_mul_right _ _).trans this
    obtain ⟨c', hc'⟩ := h1
    have h2 : φ ^ j = X ^ j + X ^ (j + g) * c' := by
      rw [e, mul_pow, pow_add, mul_assoc, ← hc']
      ring
    rw [powC, h2, map_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (show ¬j + g ≤ i by omega), add_zero]
  rw [substXY]
  have term : ∀ i ∈ range (a + 1), ∀ j ∈ range (b + 1),
      powC φ a i * powC φ b j * M i j = if i = a then if j = b then M i j else 0 else 0 := by
    intro i hi j hj
    rw [mem_range] at hi hj
    by_cases h : i + j < m
    · rw [hM i j (by omega) (by omega) h, mul_zero]
      split_ifs <;> rfl
    rw [pw a i (by omega), pw b j (by omega)]
    by_cases h1 : i = a
    · by_cases h2 : j = b
      · rw [ite_eq_left h1.symm, ite_eq_left h2.symm, ite_eq_left h1, ite_eq_left h2, one_mul,
          one_mul]
      · rw [ite_eq_right (Ne.symm h2), ite_eq_left h1, ite_eq_right h2, mul_zero, zero_mul]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, zero_mul, zero_mul]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => term i hi j hj,
    sum_eq_single_of_mem a (self_mem_range_succ a) fun i _ h => by simp [h]]
  rw [sum_eq_single_of_mem b (self_mem_range_succ b) fun j _ h => by simp [h]]
  simp

end

variable {F G : Diagram} {N : ℕ} {h : Coequal F G N} {q : ℕ}

/-- **The post-switch inputs agree**, with the vanishing of the signal: `φ = z + O(z^{c+2})` and
`R[q+s] = 0` for `0 < s ≤ c`. -/
theorem post_agree_ratio (H : ActiveFirst h q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (hroom : 2 * q < N) {c : ℕ} (hc : c < P)
    {φ : PowerSeries HField} (hφ0 : PowerSeries.constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1)
    (hvan : ∀ a ≤ N, ∀ b ≤ N, N < a + b → a + b ≤ N + c → substXY φ (ent h.xM) a b = 0) :
    (∀ k ≤ c + 1, coeff k φ = coeff k X) ∧ ∀ s, 0 < s → s ≤ c → coeff (q + s) h.ratio = 0 := by
  classical
  have hq := H.pos
  have hPle : P ≤ q := Nat.le_of_dvd hq hPq
  have vM : ∀ i j, i + j < N → ent h.xM i j = 0 := fun i j hij =>
    (Coequal.Lower.vanishesBelow H.lower) i j (by omega) (by omega) hij
  obtain ⟨P0, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := H.exists_caps
  have cap := (H.cap_row hP hZ hPs hZs hPu hZu).2
  have sw := H.switch hP hPs hPu
  set k := h.diagK q with hk
  have k0 : k ≠ 0 := H.active
  have cP : PowerSeries.constantCoeff (uS hP) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  have lead : ent h.xM (N - q) q = -k := by
    rw [h.ent_skew]
    rfl
  -- a diagonal entry off the grid vanishes
  have off : ∀ i ≤ N, ∀ s, 0 < s → s < P → P ∣ i → i + s ≤ N → h.diagK (i + s) = 0 := by
    intro i _ s hs0 hsP hPi his
    by_contra ne
    have := (Nat.dvd_add_right hPi).mp (grid _ his ne)
    exact absurd (Nat.le_of_dvd hs0 this) (by omega)
  suffices main : ∀ s ≤ c, (∀ k ≤ s + 1, coeff k φ = coeff k X)
      ∧ (0 < s → coeff (q + s) h.ratio = 0) from
    ⟨(main c le_rfl).1, fun s h0 hs => (main s hs).2 h0⟩
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hsc
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · refine ⟨fun k hk => ?_, fun h => absurd h (lt_irrefl _)⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0, PowerSeries.coeff_zero_X]
      · rw [hφ1, PowerSeries.coeff_one_X]
    have hsP : s < P := by omega
    have hsq : s < q := by omega
    have triv : ∀ k ≤ s, coeff k φ = coeff k X := fun k hk => by
      have := (ih (s - 1) (by omega) (by omega)).1
      exact this k (by omega)
    set α := coeff (s + 1) φ with hα
    have hX : ∀ a b, substXY (X : PowerSeries HField) (ent h.xM) a b = ent h.xM a b :=
      fun a b => substXY_eq_self (g := a + b + 1) (by omega) (fun _ _ => rfl) (m := 0)
        (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)) (by omega)
    have low : ∀ a b, a + b < N + s → substXY φ (ent h.xM) a b = ent h.xM a b :=
      fun a b hab => substXY_eq_self (by omega) triv (fun i j _ _ hij => vM i j hij) hab
    have fresh : ∀ Q ≤ N, (s ≤ N - Q → ent h.xM (N - Q - s) (Q + s) = 0) →
        substXY φ (ent h.xM) (N - Q) (Q + s) - ent h.xM (N - Q) (Q + s)
          = α * Q * ent h.xM (N - Q) Q := by
      intro Q hQ hsrc
      have := substXY_fresh (φ := φ) (ψ := X) hφ0 PowerSeries.constantCoeff_X hφ1
        PowerSeries.coeff_one_X (r := s) hs0 (δ := α) triv
        (by rw [PowerSeries.coeff_X, ite_eq_right (by omega), zero_add]) (M := ent h.xM) (m := N)
        (Q := Q) hQ vM hsrc
      rwa [hX] at this
    -- the two entries
    have E1 : ent h.xM (N - q) (q + s) = α * q * k := by
      have h1 := fresh q (by omega) fun _ => by
        have h2 := off q (by omega) s hs0 hsP hPq (by omega)
        unfold Coequal.diagK at h2
        rwa [show N - (q + s) = N - q - s by omega, h.ent_skew, neg_eq_zero] at h2
      rw [hvan (N - q) (by omega) (q + s) (by omega) (by omega) (by omega), zero_sub, lead] at h1
      linear_combination -h1
    have E2 : ent h.xM q (N - q + s) = -(α * (N - q : ℕ) * k) := by
      have h1 := fresh (N - q) (by omega) fun _ => by
        rw [show N - (N - q) - s = q - s by omega]
        have h2 := H.first (q - s) (by omega)
        unfold Coequal.diagK at h2
        rwa [show N - (q - s) = N - q + s by omega] at h2
      rw [show N - (N - q) = q by omega, hvan q (by omega) (N - q + s) (by omega) (by omega)
        (by omega), zero_sub, show ent h.xM q (N - q) = k from rfl] at h1
      linear_combination -h1
    -- `beta`
    have hβ : coeff s (uS hZ * (uS hP)⁻¹) = -(α * (N - q : ℕ)) := by
      have h1 := cap s hsq
      rw [E2] at h1
      exact mul_left_cancel₀ k0 (by linear_combination -h1)
    have hβlow : ∀ t < s, coeff t (uS hZ * (uS hP)⁻¹) = if t = 0 then 1 else 0 := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, cP, inv_one, mul_one, uS, PowerSeries.constantCoeff_mk,
          uA_zero]
      rw [ite_eq_right ht0.ne']
      have h1 := cap t (by omega)
      rw [← low q (N - q + t) (by omega), hvan q (by omega) (N - q + t) (by omega) (by omega)
        (by omega)] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left k0
    -- the derivative of the signal
    set ℓ : ℕ+ := ⟨q, hq⟩ with hℓ
    have ℓv : (ℓ : ℕ) = q := rfl
    have hD : dh ℓ (coeff (q + s) h.ratio) = -(α * q * k) := by
      have qd : coeff (q + s) (qS h.right ℓ) - coeff (q + s) (qS h.left ℓ)
          = dh ℓ (coeff (q + s) h.ratio) := by
        have hi' : ((q + s : ℕ) : HField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have e := congrArg (dh ℓ) (H.coeff_zlog_sub (i := q + s) (by omega))
        have dn : dh ℓ ((q + s : ℕ) : HField) = 0 := by
          have := dh_algebraMap ℓ ((q + s : ℕ) : Lambda)
          simpa only [map_natCast, Derivation.map_natCast, map_zero] using this
        rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, dh_mul, dn, zero_mul, zero_add] at e
        exact mul_left_cancel₀ hi' e
      rw [← qd, h.log_row ℓ (by omega) (by omega)]
      have w0 : coeff 0 (wS h.left) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, wS, map_mul, uS, uS,
          PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, mul_one]
      rw [ℓv, sum_eq_single_of_mem (N - q) (self_mem_range_succ _) fun a ha ne => ?_]
      · rw [Nat.sub_self, w0, mul_one, h.ent_skew, E1]
      rw [mem_range] at ha
      refine mul_eq_zero_of_left ?_ _
      rcases Nat.lt_or_ge (q + s + a) N with h1 | h1
      · exact vM _ _ h1
      rcases eq_or_lt_of_le h1 with h1 | h1
      · have h2 := off q (by omega) s hs0 hsP hPq (by omega)
        unfold Coequal.diagK at h2
        rwa [show a = N - (q + s) by omega]
      rw [← low _ _ (by omega)]
      exact hvan _ (by omega) _ (by omega) h1 (by omega)
    -- the word after the switch, cut at its first cut
    obtain ⟨n, E, hE, sn, qnN, cut, Es, Ew, -, hR⟩ :=
      H.post_word_above hPq grid (c := s) hsP (by omega)
    have cq : heightB F q = 1 := H.lag.2.2.2.2.2.1.2
    have ex : ∃ m, s ≤ m ∧ heightB F (q + m) = 1 := ⟨n, sn, cut⟩
    obtain ⟨sm, cutm⟩ := Nat.find_spec ex
    have mn : Nat.find ex ≤ n := Nat.find_min' ex ⟨sn, cut⟩
    set m := Nat.find ex with hm
    have first : ∀ j, s ≤ j → j < m → heightB F (q + j) ≠ 1 := fun j h1 h2 e =>
      Nat.find_min ex (hm ▸ h2) ⟨h1, e⟩
    have heights : ∀ j ≤ n, heightB E j = heightB F (q + j) := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [Nat.add_zero, cq]
        unfold heightB
        rw [wordHeight, Finset.sum_range_one, wordY_zero, wordX_zero, sub_zero]
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        unfold heightB at h1 ⊢
        rw [show q + (j + 1) = q + j + 1 by omega, wordHeight_succ, wordHeight_succ, h1,
          (Ew (j + 1) (by omega) hj).1, (Ew (j + 1) (by omega) hj).2,
          show q + (j + 1) = q + j + 1 by omega]
    have cutE : IsCut E m := ⟨by omega, by rw [heights m mn]; exact cutm⟩
    obtain ⟨E0, hE0, E0s, E0w, E0u⟩ := exists_prefix hE cutE
    have E0F : ∀ j, 1 ≤ j → j ≤ m → wordX E0 j = wordX F (q + j) ∧ wordY E0 j = wordY F (q + j) :=
      fun j h1 h2 => ⟨(E0w j h2).1.trans (Ew j h1 (by omega)).1,
        (E0w j h2).2.trans (Ew j h1 (by omega)).2⟩
    have E0h : ∀ j ≤ m, heightB E0 j = heightB F (q + j) := fun j hj => by
      rw [← heights j (by omega)]
      simp only [heightB, wordHeight]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [(E0w i (by omega)).1, (E0w i (by omega)).2]
    -- the proper determinant of that word does not involve `h_q`
    obtain ⟨S⟩ := nonempty_seats hE0
    have det0 : pderiv ℓ S.properDet = 0 := by
      refine pderiv_properDet_eq_zero hE0 S ℓ fun y _ x hx hy1 hxs hyx => ?_
      rw [ℓv] at hyx
      by_contra hcon
      have nocut : ∀ j, y ≤ j → j < x → heightB F (q + j) ≠ 1 := fun j h1 h2 e =>
        hcon ⟨j, h1, h2, by rw [E0h j (by omega)]; exact e⟩
      have span_F := h.span_left
      obtain ⟨t, l, D, hD, hpos, ty, tl⟩ := exists_item_cover h.left (m := q + y) (by omega)
        (nocut y le_rfl (by omega))
      have far : q + x ≤ t + l := by
        by_contra c'
        refine nocut (t + l - q) (by omega) (by omega) ?_
        rw [show q + (t + l - q) = t + l by omega]
        exact hD.cut_right.2
      have qt : q < t := by
        by_contra c'
        have := hpos.above q (by omega) (by omega)
        unfold heightB at cq
        omega
      have ql : q ≤ l := by omega
      obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
      have Mt : Matched (D := D) (D' := D') h t l := ⟨hD, hD', chi_eq⟩
      have lt := Mt.lt_top
      have Pt : P ∣ t := by
        rcases eq_or_lt_of_le ql with e | e
        · have ne : h.diagK t ≠ 0 := by
            subst e
            obtain ⟨v, hv⟩ := H.item_literal Mt hq le_rfl
            have hu : uS Mt.right.connected = uS Mt.left.connected := by
              have : uA Mt.right.connected = uA Mt.left.connected := by
                refine uA_congr Mt.right.connected Mt.left.connected
                  (Mt.right.span_eq.trans Mt.left.span_eq.symm) fun j hj => ?_
                have hj' : j ≤ span D := by
                  rw [Mt.left.span_eq, ← Mt.right.span_eq]
                  exact hj
                have := words_of_isTranslate Mt.left.connected ⟨v, hv⟩ hj'
                exact ⟨this.1.symm, this.2.symm⟩
              rw [uS, uS, this]
            have beta : coeff q Mt.beta = 0 := by
              rw [Matched.beta, hu, uS_mul_inv, PowerSeries.coeff_one, ite_eq_right hq.ne']
            have e1 := (Mt.lower_beta H.lower hq).2
            rw [beta, zero_sub] at e1
            intro c'
            rw [c', mul_zero] at e1
            exact H.coeff_ratio_lag (neg_eq_zero.mp e1.symm)
          exact grid t (by omega) ne
        · have := H.diag_inside Mt e
          exact (Nat.dvd_add_left hPq).mp (grid (t + q) (by omega) this)
      have Pr : P ∣ t - q := Nat.dvd_sub Pt hPq
      have hr : P ≤ t - q := Nat.le_of_dvd (by omega) Pr
      refine first (t - q - 1) (by omega) (by omega) ?_
      rw [show q + (t - q - 1) = t - 1 by omega]
      exact hD.cut_left.2
    -- `rho` and its derivative
    set ρ := coeff s (uS hE0 * (uS hP)⁻¹) with hρ
    have invP : ∀ j, dh ℓ (coeff j (uS hP)⁻¹) = 0 := fun j => by
      have h1 := dS_inv_zero (f := uS hP) (by rw [cP]; exact one_ne_zero) ℓ
        (dS_uS_zero hP ℓ (by rw [hPs, ℓv]))
      have h2 := congrArg (coeff j) h1
      rwa [dS, PowerSeries.coeff_mk, map_zero] at h2
    have invF : ∀ t ≤ s, coeff t (uS h.left)⁻¹ = coeff t (uS hP)⁻¹ := by
      have agr : Agree s (uS h.left) (uS hP) := fun j hj => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hPu j (by omega)]
      have c1 : PowerSeries.constantCoeff (uS h.left) ≠ 0 := by
        rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
        exact one_ne_zero
      exact fun t ht => agr.inv c1 (by rw [cP]; exact one_ne_zero) t ht
    have same : ∀ t ≤ s, coeff t (uS hE * (uS h.left)⁻¹) = coeff t (uS hE0 * (uS hP)⁻¹) := by
      intro t ht
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine sum_congr rfl fun pr hpr => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hpr
      have e1 : coeff pr.1 (uS hE) = coeff pr.1 (uS hE0) := by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, E0u pr.1 (by omega)]
      rw [e1, invF pr.2 (by omega)]
    set κ := uA h.right q - uA h.left q with hκ
    have hκv : κ = k * chi hP := sw.2
    have sig : ∀ t, 0 < t → t ≤ s → coeff (q + t) h.ratio = κ * coeff t (uS hE0 * (uS hP)⁻¹) := by
      intro t ht0 ht
      rw [hR t (by omega), ite_eq_right (by omega), zero_add, same t ht]
    have dk : dh ℓ k = 0 := by
      rcases sw.1 with e | e <;> rw [e]
      · exact dh_one ℓ
      · rw [dh_neg, dh_one, neg_zero]
    have dχ : dh ℓ (chi hP) = 1 := by
      rw [dh_chi hP (by rw [hPs, ℓv]), ite_eq_left (by rw [hPs, ℓv])]
    have dnat : ∀ n : ℕ, dh ℓ (n : HField) = 0 := fun n => by
      have := dh_algebraMap ℓ (n : Lambda)
      simpa only [map_natCast, Derivation.map_natCast, map_zero] using this
    have hNq : ((N - q : ℕ) : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have dβ : dh ℓ (coeff s (uS hZ * (uS hP)⁻¹)) = 0 := by
      rw [PowerSeries.coeff_mul]
      have : ∀ pr ∈ HasAntidiagonal.antidiagonal s,
          dh ℓ (coeff pr.1 (uS hZ) * coeff pr.2 (uS hP)⁻¹) = 0 := fun pr _ => by
        rw [dh_mul, invP, mul_zero, add_zero, uS, PowerSeries.coeff_mk,
          dh_uA hZ (by rw [hZs, ℓv]), zero_mul]
      have sum0 : ∀ (t : Finset (ℕ × ℕ)) (f : ℕ × ℕ → HField), (∀ i ∈ t, dh ℓ (f i) = 0) →
          dh ℓ (∑ i ∈ t, f i) = 0 := by
        intro t f hf
        induction t using Finset.induction with
        | empty => rw [sum_empty, dh_zero]
        | insert a t ha ih' =>
          rw [sum_insert ha, dh_add, hf a (mem_insert_self _ _),
            ih' fun i hi => hf i (mem_insert_of_mem hi), add_zero]
      exact sum0 _ _ this
    have dα : dh ℓ α = 0 := by
      rw [hβ, dh_neg, dh_mul, dnat, mul_zero, add_zero, neg_eq_zero] at dβ
      exact (mul_eq_zero.1 dβ).resolve_right hNq
    -- integrate
    set τ := ρ + q * α with hτ
    have dτ : dh ℓ τ = dh ℓ ρ := by
      rw [hτ, dh_add, dh_mul, dnat, dα, zero_mul, mul_zero, add_zero, add_zero]
    have eqτ : τ + chi hP * dh ℓ τ = 0 := by
      have h1 := hD
      rw [sig s hs0 le_rfl, ← hρ, hκv, dh_mul, dh_mul, dk, zero_mul, zero_add, dχ, mul_one] at h1
      rw [dτ, hτ]
      refine mul_left_cancel₀ k0 ?_
      rw [mul_zero]
      linear_combination h1
    have nilτ : Nil ℓ τ := by
      refine Nil.add ℓ ?_ (Nil.const ℓ (by rw [dh_mul, dnat, dα, zero_mul, mul_zero, add_zero]))
      rw [hρ, PowerSeries.coeff_mul]
      refine Nil.sum ℓ _ _ fun pr _ => Nil.mul_const ℓ ?_ (invP _)
      rw [uS, PowerSeries.coeff_mk, uA_eq_cleared hE0 S, div_eq_mul_inv]
      refine Nil.mul_const ℓ (Nil.poly ℓ _) ?_
      have d0 : dh ℓ (algebraMap Lambda HField S.properDet) = 0 := by
        rw [dh_algebraMap, det0, map_zero]
      rw [← one_div, dh_quot ℓ S.properDet_map_ne_zero, dh_one, d0, zero_mul, mul_zero, sub_zero,
        zero_div]
    have ρv : ρ = -(q * α) := by
      have := eq_zero_of_nil ℓ dχ nilτ eqτ
      rw [hτ] at this
      linear_combination this
    -- the ratio test
    have cE0 : PowerSeries.constantCoeff (uS hE0) = 1 := by
      rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    have hρlow : ∀ t < s, coeff t (uS hE0 * (uS hP)⁻¹) = if t = 0 then 1 else 0 := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          PowerSeries.constantCoeff_inv, cP, cE0, inv_one, mul_one]
      rw [ite_eq_right ht0.ne']
      have h1 := (ih t ht (by omega)).2 ht0
      rw [sig t ht0 ht.le, hκv] at h1
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero k0 (chi_ne_zero hP))
    have qZ := coeff_of_quot (A := uS hZ) cP hs0 hβlow
    have qE := coeff_of_quot (A := uS hE0) cP hs0 hρlow
    have lowZ : ∀ t < s, uA hP t = uA hZ t := fun t ht => by
      have := qZ.1 t ht
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
      exact this.symm
    have lowE : ∀ t < s, uA hP t = uA hE0 t := fun t ht => by
      have := qE.1 t ht
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
      exact this.symm
    have dZ : uA hZ s - uA hP s = -(α * (N - q : ℕ)) := by
      have := qZ.2
      rwa [hβ, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    have dE : uA hE0 s - uA hP s = -(q * α) := by
      have := qE.2
      rwa [← hρ, ρv, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at this
    have hNqQ : ((N - q : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    set r : ℚ := q / (N - q : ℕ) with hr
    have hr0 : r ≠ 0 := div_ne_zero (Nat.cast_ne_zero.2 hq.ne') hNqQ
    have hr1 : r ≠ 1 := fun c => by
      rw [hr, div_eq_one_iff_eq hNqQ, Nat.cast_inj] at c
      omega
    have hr2 : r ≠ -1 := fun c => by
      have : (0 : ℚ) ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [c] at this
      linarith
    have ratio : uA hE0 s - uA hP s = algebraMap ℚ HField r * (-(α * (N - q : ℕ))) := by
      rw [dE, hr, map_div₀, map_natCast, map_natCast]
      field_simp
    have zero := ratio_test hP hZ hP hE0 (s := s) (by omega) (by omega) (by omega) (by omega)
      lowZ lowE hr0 hr1 hr2 dZ ratio
    have α0 : α = 0 := by
      rw [neg_eq_zero] at zero
      exact (mul_eq_zero.1 zero).resolve_right hNq
    refine ⟨fun j hj => ?_, fun _ => by
      rw [sig s hs0 le_rfl, ← hρ, ρv, α0, mul_zero, neg_zero, mul_zero]⟩
    rcases eq_or_lt_of_le hj with rfl | hj
    · rw [← hα, α0, PowerSeries.coeff_X, ite_eq_right (by omega)]
    · exact triv j (by omega)

/-- **The post-switch inputs agree**: the normalizing substitution is trivial through the cleared
grades. -/
theorem post_agree (H : ActiveFirst h q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (hroom : 2 * q < N) {c : ℕ} (hc : c < P)
    {φ : PowerSeries HField} (hφ0 : PowerSeries.constantCoeff φ = 0) (hφ1 : coeff 1 φ = 1)
    (hvan : ∀ a ≤ N, ∀ b ≤ N, N < a + b → a + b ≤ N + c → substXY φ (ent h.xM) a b = 0) :
    ∀ k ≤ c + 1, coeff k φ = coeff k X :=
  (post_agree_ratio H hPq grid hroom hc hφ0 hφ1 hvan).1

end SkewExistenceAyb.FullDiagonal
