/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SignOpposite

/-!
# The first insertion: the erasure data

The truncated strict output `Q̂ = H U_E`, the series `c = U_{E^*}/U_E` and the board of an erasure
`E`, uniqueness for its proper square over an arbitrary commutative ring, and the lift of the
complete letters to a one-parameter family of heats.

* `proper_unique`: an input series with zero head and vanishing proper tests is zero.
* `exists_jet`: a family of letters through the given ones extends to the field `K`.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-! ### Uniqueness on the proper square -/

/-- **The proper solve.**  Over any commutative ring in which the proper square of the heat `H` is
invertible, an input supported on `Y_E` with zero head and vanishing proper tests vanishes. -/
theorem proper_unique {E : Diagram} (T : Seats E) {N : ℕ} (hN : span E = N) {B : Type*}
    [CommRing B] (H V : PowerSeries B)
    (hdet : IsUnit (Matrix.of fun i j : Fin T.rows => if T.properY j ≤ T.properX i then
      coeff (T.properX i - T.properY j) H else 0).det)
    (hsupp : ∀ k, k ≤ N → k ∉ boundaryY E → coeff k V = 0) (h0 : coeff 0 V = 0)
    (htest : ∀ x ∈ boundaryX E, x ≠ N → coeff x (H * V) = 0) :
    ∀ k, k ≤ N → coeff k V = 0 := by
  set M := Matrix.of fun i j : Fin T.rows => if T.properY j ≤ T.properX i then
    coeff (T.properX i - T.properY j) H else 0 with hM
  have hker : M *ᵥ (fun j : Fin T.rows => coeff (T.y j.succ) V) = 0 := by
    funext i
    have hx : T.properX i ∈ boundaryX E := T.mem_boundaryX.2 ⟨_, rfl⟩
    have hxN : T.properX i < N := hN ▸ T.properX_lt i
    have h := htest _ hx hxN.ne
    set x := T.properX i with hxdef
    rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have term : ∀ j : Fin T.rows, M i j
        = if T.y j.succ ≤ x then coeff (x - T.y j.succ) H else 0 := fun _ => rfl
    change ∑ j : Fin T.rows, M i j * coeff (T.y j.succ) V = 0
    simp only [term, ite_mul, zero_mul]
    rw [← sum_filter, ← h]
    have inj : Function.Injective fun j : Fin T.rows => T.y j.succ :=
      T.y_mono.injective.comp (Fin.succ_injective _)
    rw [sum_congr rfl fun j _ => mul_comm (coeff (x - T.y j.succ) H) (coeff (T.y j.succ) V),
      ← sum_image (f := fun j => coeff j V * coeff (x - j) H)
        (g := fun j : Fin T.rows => T.y j.succ)
        (s := univ.filter fun j => T.y j.succ ≤ x) inj.injOn]
    refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
      exact mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 ha).2)
    · have hjx := mem_range.1 hj
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [h0, zero_mul]
      rw [hsupp j (by omega) fun hjY => ?_, zero_mul]
      obtain ⟨a, ha⟩ := T.mem_boundaryY.1 hjY
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 from fun e =>
        hj0 (by rw [← ha, e, T.y_zero]))
      exact hj' (mem_image.2 ⟨b, mem_filter.2 ⟨mem_univ _, by omega⟩, ha⟩)
  have hzero : (fun j : Fin T.rows => coeff (T.y j.succ) V) = 0 := by
    have h := congrArg (M⁻¹ *ᵥ ·) hker
    simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using h
  intro k hk
  by_cases hkY : k ∈ boundaryY E
  · obtain ⟨a, ha⟩ := T.mem_boundaryY.1 hkY
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [← ha, T.y_zero, h0]
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 ha0
    rw [← ha]
    exact congrFun hzero b
  · exact hsupp k hk hkY

/-- The proper square of a heat whose letters below `N` reduce to those of the base heat along
`π` is invertible. -/
theorem isUnit_properDet {E : Diagram} (T : Seats E) {N : ℕ} (hN : span E = N) {B : Type*}
    [CommRing B] (H : PowerSeries B) (π : B →+* HField) (hπ : ∀ a : B, π a ≠ 0 → IsUnit a)
    (hH : ∀ m, m < N → π (coeff m H) = hK m) :
    IsUnit (Matrix.of fun i j : Fin T.rows => if T.properY j ≤ T.properX i then
      coeff (T.properX i - T.properY j) H else 0).det := by
  refine hπ _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have e : (Matrix.of fun i j : Fin T.rows => if T.properY j ≤ T.properX i then
      coeff (T.properX i - T.properY j) H else 0).map π
      = (Matrix.of fun i j : Fin T.rows => hh ((T.properX i : ℤ) - T.properY j)).map
        (algebraMap Lambda HField) := by
    refine Matrix.ext fun i j => ?_
    have hx : T.properX i < N := hN ▸ T.properX_lt i
    simp only [map_apply, of_apply]
    split_ifs with h
    · rw [hH _ (by omega), ← Nat.cast_sub h, hh_natCast, hK]
    · rw [map_zero, hh_of_neg (by omega), map_zero]
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Ne,
    map_eq_zero_iff _ (IsFractionRing.injective Lambda HField)]
  exact T.properDet_ne_zero

/-! ### Jets of the letters -/

/-- A family of series through the complete letters extends to the field `K`. -/
theorem exists_jet (l : ℕ+ → PowerSeries HField)
    (hl : ∀ k : ℕ+, PowerSeries.constantCoeff (l k) = hK k) :
    ∃ θ : HField →+* PowerSeries HField,
      (∀ k : ℕ+, θ (hK k) = l k) ∧ ∀ a, PowerSeries.constantCoeff (θ a) = a := by
  set g : Lambda →+* PowerSeries HField :=
    MvPolynomial.eval₂Hom (algebraMap ℚ (PowerSeries HField)) l with hg
  have hcomp : (PowerSeries.constantCoeff.comp g) = algebraMap Lambda HField := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun k => ?_
    · exact RingHom.congr_fun (Subsingleton.elim
        ((PowerSeries.constantCoeff.comp g).comp MvPolynomial.C)
        ((algebraMap Lambda HField).comp MvPolynomial.C)) r
    · rw [RingHom.comp_apply, hg, MvPolynomial.eval₂Hom_X', hl, hK, hPos, dite_eq_left k.pos]
      rfl
  have hunit : ∀ y : nonZeroDivisors Lambda, IsUnit (g y) := by
    intro y
    refine PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ?_)
    rw [← RingHom.comp_apply, hcomp, Ne,
      map_eq_zero_iff _ (IsFractionRing.injective Lambda HField)]
    exact nonZeroDivisors.coe_ne_zero y
  refine ⟨IsLocalization.lift (S := HField) hunit, fun k => ?_, fun a => ?_⟩
  · rw [hK, IsLocalization.lift_eq, hPos, dite_eq_left k.pos, hg]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  · have : PowerSeries.constantCoeff.comp (IsLocalization.lift (S := HField) hunit)
        = RingHom.id HField := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors Lambda) (RingHom.ext fun p => ?_)
      rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq,
        ← RingHom.comp_apply, hcomp]
      rfl
    exact RingHom.congr_fun this a

/-- **The jet of a heat.**  A head-one heat over `K⟦s⟧` through the base heat below `N` is the
image of the base letters below `N` under a ring map of `K`. -/
theorem exists_jet_heat (N : ℕ) (H : PowerSeries (PowerSeries HField))
    (h0 : coeff 0 H = 1) (hH : ∀ m, m < N → PowerSeries.constantCoeff (coeff m H) = hK m) :
    ∃ θ : HField →+* PowerSeries HField,
      (∀ m, m < N → θ (hK m) = coeff m H) ∧ ∀ a, PowerSeries.constantCoeff (θ a) = a := by
  obtain ⟨θ, h1, h2⟩ := exists_jet
    (fun k => if (k : ℕ) < N then coeff k H else PowerSeries.C (hK k)) (fun k => by
      split_ifs with h
      exacts [hH _ h, PowerSeries.constantCoeff_C _])
  refine ⟨θ, fun m hm => ?_, h2⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [h0, hK, hPos, dite_eq_right (lt_irrefl 0), map_one, map_one]
  · exact (h1 ⟨m, hm0⟩).trans (ite_eq_left (show ((⟨m, hm0⟩ : ℕ+) : ℕ) < N from hm))

/-- A jet of a heat carries the input of `E` to any solution of the input equations at that
heat. -/
theorem jet_uA {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ} (hN : span E = N)
    (H V : PowerSeries (PowerSeries HField)) (θ : HField →+* PowerSeries HField)
    (hθ : ∀ m, m < N → θ (hK m) = coeff m H) (hθ0 : ∀ a, PowerSeries.constantCoeff (θ a) = a)
    (hsupp : ∀ k, k ≤ N → k ∉ boundaryY E → coeff k V = 0) (h0 : coeff 0 V = 1)
    (htest : ∀ x ∈ boundaryX E, x ≠ N → coeff x (H * V) = 0) :
    ∀ k, k ≤ N → θ (uA hE k) = coeff k V := by
  obtain ⟨T⟩ := nonempty_seats hE
  set W : PowerSeries (PowerSeries HField) :=
    PowerSeries.mk (fun k => θ (uA hE k)) - V with hW
  have hWc : ∀ k, coeff k W = θ (uA hE k) - coeff k V := fun k => by
    rw [hW, map_sub, PowerSeries.coeff_mk]
  have hdet : IsUnit (Matrix.of fun i j : Fin T.rows => if T.properY j ≤ T.properX i then
      coeff (T.properX i - T.properY j) H else 0).det := by
    refine isUnit_properDet T hN H PowerSeries.constantCoeff (fun a ha => ?_) fun m hm => ?_
    · exact PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 ha)
    · rw [← hθ m hm, hθ0]
  have key := proper_unique T hN H W hdet (fun k hk hkY => by
      rw [hWc, (isInput_uA hE).support k hkY, map_zero, hsupp k hk hkY, sub_zero])
    (by rw [hWc, uA_zero, map_one, h0, sub_self]) (fun x hx hxN => by
      have hxlt : x < N := by
        obtain ⟨i, rfl⟩ := T.mem_boundaryX.1 hx
        exact lt_of_le_of_ne (hN ▸ T.x_le i) hxN
      have h1 := congrArg θ ((isInput_uA hE).test x hx (hN.symm ▸ hxN))
      rw [heat, map_sum, map_zero] at h1
      have h2 : coeff x (H * PowerSeries.mk (fun k => θ (uA hE k))) = 0 := by
        rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← h1]
        refine sum_congr rfl fun j _ => ?_
        rw [PowerSeries.coeff_mk, map_mul, hθ _ (by omega), mul_comm]
      rw [hW, mul_sub, map_sub, h2, htest x hx hxN, sub_zero])
  intro k hk
  have := key k hk
  rwa [hWc, sub_eq_zero] at this

/-! ### The erasure -/

/-- The strict output `Q̂ = H U_E`, truncated before the last age. -/
noncomputable def strictHead {E : Diagram} (hE : IsConnectedSkew E) (N : ℕ) :
    PowerSeries HField :=
  PowerSeries.mk fun k => if k < N then vA hE k else 0

theorem coeff_strictHead {E : Diagram} (hE : IsConnectedSkew E) (N k : ℕ) :
    coeff k (strictHead hE N) = if k < N then vA hE k else 0 := PowerSeries.coeff_mk _ _

theorem coeff_uS {E : Diagram} (hE : IsConnectedSkew E) (k : ℕ) : coeff k (uS hE) = uA hE k :=
  PowerSeries.coeff_mk _ _

theorem coeff_strictHead_zero {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ} (hN : 0 < N) :
    coeff 0 (strictHead hE N) = 1 := by
  rw [coeff_strictHead, ite_eq_left hN, vA, heat, sum_range_one, uA_zero, mul_one, Nat.sub_zero,
    hK, hPos, dite_eq_right (lt_irrefl 0), map_one]

/-- `Q̂` vanishes on the falls. -/
theorem coeff_strictHead_fall {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ} (hN : span E = N)
    {k : ℕ} (hk : k ∈ boundaryX E) : coeff k (strictHead hE N) = 0 := by
  rw [coeff_strictHead]
  split_ifs with h
  · exact vA_test hE hk (hN.symm ▸ h.ne)
  · rfl

theorem coeff_hS_uS {E : Diagram} (hE : IsConnectedSkew E) {N k : ℕ} (hk : k < N) :
    coeff k (hS * uS hE) = coeff k (strictHead hE N) := by
  rw [coeff_hS_mul_uS, coeff_strictHead, ite_eq_left hk]

theorem reflectedRatio_mul {E : Diagram} (hE : IsConnectedSkew E) :
    reflectedRatio hE * uS hE = uS (isConnectedSkew_rotate hE) := by
  rw [reflectedRatio, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hE), mul_one]

theorem coeff_zero_reflectedRatio {E : Diagram} (hE : IsConnectedSkew E) :
    coeff 0 (reflectedRatio hE) = 1 := by
  have h := congrArg (coeff 0) (reflectedRatio_mul hE)
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] at h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simpa [uS, uA_zero] using h

/-- `(M v)_i = [z^{N-i}] c v`. -/
theorem antiBoard_mulVec_series (N : ℕ) (c V : PowerSeries HField) (i : Fin (N + 1)) :
    (antiBoard N c *ᵥ fun j => coeff j.val V) i = coeff (N - i.val) (c * V) := by
  rw [antiBoard_mulVec N c (fun k => coeff k V) i]
  congr 2
  ext k
  rw [PowerSeries.coeff_mk]

/-- `(M P)_i = 0` off the falls, `P = U_E`. -/
theorem coeff_reflected_uS {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ} (hN : span E = N)
    {i : ℕ} (hi : i ≤ N) (hiX : i ∉ boundaryX E) :
    coeff (N - i) (reflectedRatio hE * uS hE) = 0 := by
  rw [reflectedRatio_mul, coeff_uS]
  refine (isInput_uA (isConnectedSkew_rotate hE)).support _ fun h => ?_
  rw [mem_boundaryY_rotate hE, hN, show N - (N - i) = i by omega] at h
  exact hiX h.2

/-- `(M Q̂)_i = 0` on the rises. -/
theorem coeff_reflected_strictHead {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ}
    (hN : span E = N) (hN0 : 0 < N) (hAB : Disjoint (boundaryY E) (boundaryX E)) {i : ℕ}
    (hi : i ≤ N) (hiY : i ∈ boundaryY E) :
    coeff (N - i) (reflectedRatio hE * strictHead hE N) = 0 := by
  set hE' := isConnectedSkew_rotate hE
  have hspan' : span (rotate E) = N := span_rotate.trans hN
  set c := reflectedRatio hE with hc
  have htrunc : (PowerSeries.X : PowerSeries HField) ^ (N + 1) ∣
      strictHead hE N - (hS * uS hE - PowerSeries.monomial N (chi hE)) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, map_sub, coeff_hS_mul_uS, PowerSeries.coeff_monomial, coeff_strictHead]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hn) with h | h
    · rw [ite_eq_left h, ite_eq_right h.ne, sub_zero, sub_self]
    · have hv : vA hE N = chi hE := hN ▸ vA_span hE
      rw [ite_eq_right (by omega), ite_eq_left h, h, hv, sub_self, sub_zero]
  have h1 : coeff (N - i) (c * strictHead hE N)
      = coeff (N - i) (c * (hS * uS hE - PowerSeries.monomial N (chi hE))) := by
    have h2 := dvd_mul_of_dvd_right htrunc c
    rw [PowerSeries.X_pow_dvd_iff] at h2
    have h3 := h2 (N - i) (by omega)
    rwa [mul_sub, map_sub, sub_eq_zero] at h3
  have h4 : c * (hS * uS hE - PowerSeries.monomial N (chi hE))
      = hS * uS hE' - c * PowerSeries.monomial N (chi hE) := by
    rw [← reflectedRatio_mul hE, ← hc]
    ring
  have h5 : coeff (N - i) (c * PowerSeries.monomial N (chi hE))
      = if i = 0 then chi hE else 0 := by
    rw [PowerSeries.monomial_eq_C_mul_X_pow,
      show c * (PowerSeries.C (chi hE) * PowerSeries.X ^ N)
        = (PowerSeries.C (chi hE) * c) * PowerSeries.X ^ N by ring,
      PowerSeries.coeff_mul_X_pow']
    by_cases h : i = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, h, Nat.sub_zero, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_C,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_reflectedRatio, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  rw [h1, h4, map_sub, coeff_hS_mul_uS, h5]
  have hrefl : N - (N - i) = i := by omega
  by_cases h : i = 0
  · have hv : vA hE' N = chi hE' := hspan' ▸ vA_span hE'
    rw [ite_eq_left h, h, Nat.sub_zero, hv, chi_rotate hE, sub_self]
  · rw [ite_eq_right h, sub_zero]
    refine vA_test hE' ?_ (by omega)
    rw [mem_boundaryX_rotate hE, hN, hrefl]
    exact ⟨by omega, hiY⟩

end SkewExistenceAyb
