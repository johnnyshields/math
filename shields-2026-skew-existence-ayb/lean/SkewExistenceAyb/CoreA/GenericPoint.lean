/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SignData

/-!
# The first insertion: the generic point

In the proof of `lem:sign-installations`: the identity `eq:first-insertion`, holding at one heat,
is a quadratic identity on the whole board space, because every point of the board space is the
strict output of a heat with the same two series `U_E` and `c`.

* `quadratic_of_firstInsertion`: the quadratic identity on the board space.
* `preserves_of_firstInsertion`: `diag(Z, -Z)` preserves the output pairs.
* `sign_opposite_of_firstInsertion`: `eq:sign-opposite` from `eq:first-insertion`.
* `exists_signed_basis_of_firstInsertion`: the space of `eq:first-insertion` has a basis of signed
  indicators with disjoint supports.
-/

namespace SkewExistenceAyb

open Finset Matrix SkewGluing
open PowerSeries (coeff)

/-- The signal `Q = (H - 1) U_E` below the last age. -/
noncomputable def signal {E : Diagram} (hE : IsConnectedSkew E) (N : ℕ) : PowerSeries HField :=
  strictHead hE N - uS hE

/-- **`eq:first-insertion`**: `∑_{i ∈ S} Z_i Q[i] (c Q)[N - i] = 0`. -/
def FirstInsertion {E : Diagram} (hE : IsConnectedSkew E) (N : ℕ) (S : Finset (Fin (N + 1)))
    (Z : S → ℚ) : Prop :=
  ∑ s : S, algebraMap ℚ HField (Z s) * coeff s.1.val (signal hE N)
    * (antiBoard N (reflectedRatio hE) *ᵥ fun j => coeff j.val (signal hE N)) s.1 = 0

section

variable {E : Diagram} (hE : IsConnectedSkew E) {N : ℕ} (hN : span E = N) (hN0 : 0 < N)
  (hAB : Disjoint (boundaryY E) (boundaryX E)) {A S : Finset (Fin (N + 1))}
  (hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E)
  (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)

include hN hN0 hAB hA hSm

/-- The signal lies in the board space. -/
theorem signal_mem_boardSpace :
    (fun j : Fin (N + 1) => coeff j.val (signal hE N))
      ∈ boardSpace (antiBoard N (reflectedRatio hE)) A S := by
  refine ⟨fun j h1 h2 => ?_, fun i hi => ?_⟩
  · change coeff j.val (signal hE N) = 0
    have hjY : j.val ∉ boundaryY E := fun h => h1 ((hA j).2 h)
    have hjX : j.val ∈ boundaryX E := by
      by_contra h
      exact h2 ((hSm j).2 ⟨hjY, h⟩)
    rw [signal, map_sub, coeff_strictHead_fall hE hN hjX, coeff_uS, (isInput_uA hE).support _ hjY,
      sub_zero]
  · have hiY := (hA i).1 hi
    have hile := Nat.lt_succ_iff.1 i.isLt
    rw [antiBoard_mulVec_series, signal, mul_sub, map_sub,
      coeff_reflected_strictHead hE hN hN0 hAB hile hiY,
      coeff_reflected_uS hE hN hile (disjoint_left.1 hAB hiY), sub_zero]

/-- **The generic point.**  `eq:first-insertion` implies the quadratic identity on the whole
board space. -/
theorem quadratic_of_firstInsertion (Z : S → ℚ) (hZ : FirstInsertion hE N S Z)
    {w : Fin (N + 1) → HField} (hw : w ∈ boardSpace (antiBoard N (reflectedRatio hE)) A S) :
    ∑ s : S, algebraMap ℚ HField (Z s) * w s.1
      * (antiBoard N (reflectedRatio hE) *ᵥ w) s.1 = 0 := by
  set c := reflectedRatio hE with hc
  set Qh := strictHead hE N with hQh
  set hE' := isConnectedSkew_rotate hE
  have hN' : span (rotate E) = N := span_rotate.trans hN
  set w' : ℕ → HField := fun k => if h : k < N + 1 then w ⟨k, h⟩ else 0 with hw'
  have hww : w = fun j : Fin (N + 1) => w' j.val := by
    funext j
    simp only [hw', dite_eq_left j.isLt, Fin.eta]
  have w'val : ∀ j : Fin (N + 1), w' j.val = w j := fun j => (congrFun hww j).symm
  set ι := PowerSeries.map (PowerSeries.C (R := HField)) with hι
  set Ws : PowerSeries (PowerSeries HField) :=
    PowerSeries.mk fun k => PowerSeries.C (coeff k Qh) + PowerSeries.X * PowerSeries.C (w' k)
    with hWs
  set v0 := coeff 0 Ws with hv0
  have hv00 : PowerSeries.constantCoeff v0 = 1 := by
    rw [hv0, hWs, PowerSeries.coeff_mk, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      add_zero, PowerSeries.constantCoeff_C, hQh, coeff_strictHead_zero hE hN0]
  have hv0u : IsUnit v0 :=
    PowerSeries.isUnit_iff_constantCoeff.2 (hv00 ▸ isUnit_one)
  obtain ⟨u, hu⟩ := hv0u
  set r : PowerSeries HField := ↑u⁻¹ with hr
  have hrv : r * v0 = 1 := by rw [hr, ← hu, Units.inv_mul]
  have hr0 : PowerSeries.constantCoeff r = 1 := by
    have := congrArg PowerSeries.constantCoeff hrv
    rwa [map_mul, hv00, mul_one, map_one] at this
  set V := PowerSeries.C r * Ws with hV
  have hUc : PowerSeries.constantCoeff (ι (uS hE)) = ((1 : (PowerSeries HField)ˣ) :
      PowerSeries HField) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hι, PowerSeries.coeff_map, coeff_uS,
      uA_zero, map_one, Units.val_one]
  set H := V * PowerSeries.invOfUnit (ι (uS hE)) 1 with hH
  have hHU : H * ι (uS hE) = V := by
    rw [hH, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
      PowerSeries.mul_invOfUnit _ _ hUc, mul_one]
  have hV0 : coeff 0 V = 1 := by rw [hV, PowerSeries.coeff_C_mul, ← hv0, hrv]
  have hH0 : coeff 0 H = 1 := by
    have := congrArg (coeff 0) hHU
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hUc, Units.val_one, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0] at this
  have hHπ : ∀ m, m < N → PowerSeries.constantCoeff (coeff m H) = hK m := by
    intro m hm
    set π := PowerSeries.map (PowerSeries.constantCoeff (R := HField)) with hπ
    have πι : ∀ f, π (ι f) = f := by
      intro f
      ext n
      rw [hπ, hι, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.constantCoeff_C]
    have πV : π V = Qh := by
      ext n
      rw [hπ, hV, PowerSeries.coeff_map, PowerSeries.coeff_C_mul, map_mul, hr0, one_mul, hWs,
        PowerSeries.coeff_mk, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, add_zero,
        PowerSeries.constantCoeff_C]
    have h1 : π H * uS hE = Qh := by
      have := congrArg π hHU
      rwa [map_mul, πι, πV] at this
    have h2 : (PowerSeries.X : PowerSeries HField) ^ N ∣ π H - hS := by
      have e : π H - hS = (Qh - hS * uS hE) * (uS hE)⁻¹ := by
        rw [← h1, sub_mul, mul_assoc, mul_assoc, uS_mul_inv, mul_one, mul_one]
      rw [e]
      refine dvd_mul_of_dvd_left ?_ _
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [map_sub, coeff_hS_uS hE hn, ← hQh, sub_self]
    rw [PowerSeries.X_pow_dvd_iff] at h2
    have h3 := h2 m hm
    rwa [map_sub, sub_eq_zero, hπ, PowerSeries.coeff_map, hS, PowerSeries.coeff_mk] at h3
  obtain ⟨θ, hθ, hθ0⟩ := exists_jet_heat N H hH0 hHπ
  have hWsx : ∀ x ∈ boundaryX E, x ≤ N → coeff x Ws = 0 := by
    intro x hx hxN
    set j : Fin (N + 1) := ⟨x, Nat.lt_succ_of_le hxN⟩ with hj
    have hjA : j ∉ A := fun h => disjoint_left.1 hAB ((hA j).1 h) hx
    have hjS : j ∉ S := fun h => ((hSm j).1 h).2 hx
    rw [hWs, PowerSeries.coeff_mk, show w' x = 0 from (w'val j).trans (hw.1 j hjA hjS), map_zero,
      mul_zero, add_zero, hQh, coeff_strictHead_fall hE hN hx, map_zero]
  -- the two inputs at the new heat
  have inE : ∀ k, k ≤ N → θ (uA hE k) = coeff k (ι (uS hE)) := by
    refine jet_uA hE hN H (ι (uS hE)) θ hθ hθ0 (fun k _ hk => ?_) ?_ fun x hx hxN => ?_
    · rw [hι, PowerSeries.coeff_map, coeff_uS, (isInput_uA hE).support k hk, map_zero]
    · rw [hι, PowerSeries.coeff_map, coeff_uS, uA_zero, map_one]
    · have hxle : x ≤ N := by
        obtain ⟨T⟩ := nonempty_seats hE
        obtain ⟨i, rfl⟩ := T.mem_boundaryX.1 hx
        exact hN ▸ T.x_le i
      rw [hHU, hV, PowerSeries.coeff_C_mul, hWsx x hx hxle, mul_zero]
  have inE' : ∀ k, k ≤ N → θ (uA hE' k) = coeff k (ι (uS hE')) := by
    refine jet_uA hE' hN' H (ι (uS hE')) θ hθ hθ0 (fun k _ hk => ?_) ?_ fun x hx hxN => ?_
    · rw [hι, PowerSeries.coeff_map, coeff_uS, (isInput_uA hE').support k hk, map_zero]
    · rw [hι, PowerSeries.coeff_map, coeff_uS, uA_zero, map_one]
    · rw [mem_boundaryX_rotate hE, hN] at hx
      obtain ⟨hxle, hxY⟩ := hx
      set i : Fin (N + 1) := ⟨N - x, by omega⟩ with hi
      have hiA : i ∈ A := (hA i).2 hxY
      have hix : N - i.val = x := by
        change N - (N - x) = x
        omega
      have e : H * ι (uS hE') = ι c * V := by
        rw [← reflectedRatio_mul hE, ← hc, map_mul, ← hHU]
        ring
      have e2 : ι c * Ws = ι (c * Qh)
          + PowerSeries.C PowerSeries.X * ι (c * PowerSeries.mk w') := by
        have : Ws = ι Qh + PowerSeries.C PowerSeries.X * ι (PowerSeries.mk w') := by
          ext1 n
          rw [hWs, map_add, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map,
            PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        rw [this, map_mul, map_mul]
        ring
      have h1 : coeff x (c * Qh) = 0 := by
        rw [← hix, hc, hQh]
        exact coeff_reflected_strictHead hE hN hN0 hAB (Nat.lt_succ_iff.1 i.isLt) hxY
      have h2 : coeff x (c * PowerSeries.mk w') = 0 := by
        rw [← hix, ← antiBoard_mulVec N c w' i, ← hww]
        exact hw.2 i hiA
      rw [e, hV, mul_left_comm, PowerSeries.coeff_C_mul, e2, map_add, PowerSeries.coeff_C_mul,
        hι, PowerSeries.coeff_map, PowerSeries.coeff_map, h1, h2, map_zero, mul_zero, add_zero,
        mul_zero]
  -- the series `c` does not move
  have inc : ∀ n, n ≤ N → θ (coeff n c) = PowerSeries.C (coeff n c) := by
    have h1 : (PowerSeries.X : PowerSeries (PowerSeries HField)) ^ (N + 1) ∣
        (PowerSeries.map θ c - ι c) * ι (uS hE) := by
      have hmap : ∀ (F : Diagram) (hF : IsConnectedSkew F),
          (∀ k, k ≤ N → θ (uA hF k) = coeff k (ι (uS hF))) →
          (PowerSeries.X : PowerSeries (PowerSeries HField)) ^ (N + 1) ∣
            PowerSeries.map θ (uS hF) - ι (uS hF) := by
        intro F hF h
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        rw [map_sub, PowerSeries.coeff_map, coeff_uS, h m (by omega), sub_self]
      have d := dvd_sub (hmap _ hE' inE') (dvd_mul_of_dvd_right (hmap _ hE inE)
        (PowerSeries.map θ c))
      have e : PowerSeries.map θ (uS hE') - ι (uS hE')
          - PowerSeries.map θ c * (PowerSeries.map θ (uS hE) - ι (uS hE))
          = (PowerSeries.map θ c - ι c) * ι (uS hE) := by
        rw [← reflectedRatio_mul hE, ← hc, map_mul, map_mul]
        ring
      rwa [e] at d
    have hUu : IsUnit (ι (uS hE)) :=
      PowerSeries.isUnit_iff_constantCoeff.2 (hUc ▸ Units.isUnit _)
    have h2 := (IsUnit.dvd_mul_right hUu).1 h1
    rw [PowerSeries.X_pow_dvd_iff] at h2
    intro n hn
    have := h2 n (by omega)
    rwa [map_sub, sub_eq_zero, PowerSeries.coeff_map, hι, PowerSeries.coeff_map] at this
  have inQ : ∀ k, k < N → θ (coeff k (signal hE N)) = coeff k (V - ι (uS hE)) := by
    intro k hk
    have h1 : θ (vA hE k) = coeff k V := by
      rw [← hHU, vA, heat, map_sum, mul_comm H, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [map_mul, hθ _ (by omega), inE j (by omega), mul_comm]
    rw [signal, map_sub, map_sub, coeff_strictHead, ite_eq_left hk, coeff_uS, map_sub, h1,
      inE k hk.le]
  -- apply the jet to the identity
  have hs : ∀ s : S, θ (coeff s.1.val (signal hE N)) = r * coeff s.1.val Ws ∧
      θ ((antiBoard N c *ᵥ fun j => coeff j.val (signal hE N)) s.1)
        = r * (PowerSeries.C (coeff (N - s.1.val) (c * Qh))
          + PowerSeries.X * PowerSeries.C ((antiBoard N c *ᵥ w) s.1)) := by
    intro s
    obtain ⟨hsY, hsX⟩ := (hSm s.1).1 s.2
    have hsle := Nat.lt_succ_iff.1 s.1.isLt
    have hs0 : s.1.val ≠ 0 := fun h => by
      obtain ⟨T⟩ := nonempty_seats hE
      exact hsY (T.mem_boundaryY.2 ⟨0, T.y_zero.trans h.symm⟩)
    have hsN : s.1.val ≠ N := fun h => by
      obtain ⟨T⟩ := nonempty_seats hE
      exact hsX (T.mem_boundaryX.2 ⟨Fin.last _, (T.x_last.trans hN).trans h.symm⟩)
    constructor
    · rw [inQ _ (by omega), map_sub, hι, PowerSeries.coeff_map, coeff_uS,
        (isInput_uA hE).support _ hsY, map_zero, sub_zero, hV, PowerSeries.coeff_C_mul]
    · have h1 : θ (coeff (N - s.1.val) (c * signal hE N))
          = coeff (N - s.1.val) (ι c * (V - ι (uS hE))) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
        refine sum_congr rfl fun p hp => ?_
        have := mem_antidiagonal.1 hp
        rw [map_mul, inc _ (by omega), inQ _ (by omega), hι, PowerSeries.coeff_map]
      have h2 : coeff (N - s.1.val) (c * uS hE) = 0 := coeff_reflected_uS hE hN hsle hsX
      have h3 : coeff (N - s.1.val) (c * PowerSeries.mk w') = (antiBoard N c *ᵥ w) s.1 := by
        rw [← antiBoard_mulVec N c w' s.1, ← hww]
      have e2 : ι c * (V - ι (uS hE)) = PowerSeries.C r * (ι (c * Qh)
          + PowerSeries.C PowerSeries.X * ι (c * PowerSeries.mk w')) - ι (c * uS hE) := by
        have : Ws = ι Qh + PowerSeries.C PowerSeries.X * ι (PowerSeries.mk w') := by
          ext1 n
          rw [hWs, map_add, PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map,
            PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        rw [hV, this, map_mul, map_mul, map_mul]
        ring
      rw [antiBoard_mulVec_series, h1, e2, map_sub, PowerSeries.coeff_C_mul, map_add,
        PowerSeries.coeff_C_mul, hι, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_map, h2, h3, map_zero, sub_zero]
  have h0 := congrArg θ hZ
  rw [map_sum, map_zero] at h0
  have hZc : ∀ q : ℚ, θ (algebraMap ℚ HField q) = PowerSeries.C (algebraMap ℚ HField q) := by
    intro q
    exact RingHom.congr_fun (Subsingleton.elim (θ.comp (algebraMap ℚ HField))
      (PowerSeries.C.comp (algebraMap ℚ HField))) q
  have expand : r ^ 2 * ∑ s : S, PowerSeries.C (algebraMap ℚ HField (Z s)) * (coeff s.1.val Ws
      * (PowerSeries.C (coeff (N - s.1.val) (c * Qh))
        + PowerSeries.X * PowerSeries.C ((antiBoard N c *ᵥ w) s.1))) = 0 := by
    rw [mul_sum, ← h0]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul θ, map_mul θ, hZc, (hs s).1, (hs s).2]
    ring
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero _ fun h => by
    rw [h, map_zero] at hr0
    exact zero_ne_one hr0
  -- the coefficient of `s²`
  have h2 := congrArg (PowerSeries.coeff 2) ((mul_eq_zero.1 expand).resolve_left hr2)
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine sum_congr rfl fun s _ => ?_
  have e : ∀ a b d f : HField, PowerSeries.coeff 2 ((PowerSeries.C a + PowerSeries.X
      * PowerSeries.C b) * (PowerSeries.C d + PowerSeries.X * PowerSeries.C f)) = b * f := by
    intro a b d f
    have e' : (PowerSeries.C a + PowerSeries.X * PowerSeries.C b)
        * (PowerSeries.C d + PowerSeries.X * PowerSeries.C f)
        = PowerSeries.C (a * d) + PowerSeries.C (a * f + b * d) * PowerSeries.X
          + PowerSeries.C (b * f) * PowerSeries.X ^ 2 := by
      simp only [map_add, map_mul]
      ring
    rw [e', map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    simp
  rw [PowerSeries.coeff_C_mul, hWs, PowerSeries.coeff_mk, e, w'val, mul_assoc]

/-- The quadratic identity on all output pairs, for rational weights. -/
theorem quadratic_on_outputs (Z : S → ℚ) (hZ : FirstInsertion hE N S Z) :
    ∀ p ∈ (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
        (boardOutput (antiBoard N (reflectedRatio hE)) S),
      ∑ s : S, algebraMap ℚ HField (Z s) * p.1 s * p.2 s = 0 := by
  rintro p ⟨w, hw, rfl⟩
  exact quadratic_of_firstInsertion hE hN hN0 hAB hA hSm Z hZ hw

/-- The output pairs form a space equal to its own perpendicular. -/
theorem isLagrangian_outputs :
    IsLagrangian ((boardSpace (antiBoard N (reflectedRatio hE)) A S).map
      (boardOutput (antiBoard N (reflectedRatio hE)) S)) :=
  isLagrangian_boardPairs _ (antiBoard_transpose _ _) A S
    (disjoint_left.2 fun j hj hjS => ((hSm j).1 hjS).1 ((hA j).1 hj))

/-- **`diag(Z, -Z)` preserves the output pairs** when `Z` satisfies `eq:first-insertion`. -/
theorem preserves_of_firstInsertion (Z : S → ℚ) (hZ : FirstInsertion hE N S Z) :
    ∀ q ∈ (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
        (boardOutput (antiBoard N (reflectedRatio hE)) S),
      twist (fun s => algebraMap ℚ HField (Z s)) q
        ∈ (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
          (boardOutput (antiBoard N (reflectedRatio hE)) S) :=
  (quadratic_iff_preserves (isLagrangian_outputs hE hN hN0 hAB hA hSm) _).1
    (quadratic_on_outputs hE hN hN0 hAB hA hSm Z hZ)

/-- **The space of `eq:first-insertion` has a basis of signed indicators** with disjoint
supports. -/
theorem exists_signed_basis_of_firstInsertion :
    ∃ b : Finset (S → HField),
      (∀ e ∈ b, ∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) ∧
      (∀ e ∈ b, ∀ e' ∈ b, e ≠ e' → ∀ i, e i = 0 ∨ e' i = 0) ∧
      (∀ e ∈ b, ∃ Z : S → ℚ, FirstInsertion hE N S Z ∧ e = fun s => algebraMap ℚ HField (Z s)) ∧
      ∀ Z : S → ℚ, FirstInsertion hE N S Z →
        (fun s => algebraMap ℚ HField (Z s)) ∈ Submodule.span HField (b : Set (S → HField)) := by
  set I := (boardSpace (antiBoard N (reflectedRatio hE)) A S).map
    (boardOutput (antiBoard N (reflectedRatio hE)) S) with hI
  set D : Submodule HField (S → HField) :=
    { carrier := {Z | ∀ p ∈ I, ∑ i, Z i * p.1 i * p.2 i = 0}
      zero_mem' := fun p _ => by simp
      add_mem' := fun {x y} hx hy p hp => by
        simp only [Pi.add_apply, add_mul, sum_add_distrib, hx p hp, hy p hp, add_zero]
      smul_mem' := fun a x hx p hp => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
        simp only [← mul_assoc, hx p hp, mul_zero] } with hD
  obtain ⟨b, h1, h2, h3⟩ := exists_signed_basis_of_isLagrangian
    (isLagrangian_outputs hE hN hN0 hAB hA hSm) D (fun _ => Iff.rfl)
  refine ⟨b, fun e he => (h1 e he).2, h2, fun e he => ?_, fun Z hZ => ?_⟩
  · have sign : ∀ i, ∃ q : ℚ, (q = 0 ∨ q = 1 ∨ q = -1) ∧ e i = algebraMap ℚ HField q := by
      intro i
      rcases (h1 e he).2 i with h | h | h
      exacts [⟨0, Or.inl rfl, by rw [h, map_zero]⟩, ⟨1, Or.inr (Or.inl rfl), by rw [h, map_one]⟩,
        ⟨-1, Or.inr (Or.inr rfl), by rw [h, map_neg, map_one]⟩]
    choose Z _ hZ using sign
    have eZ : e = fun s => algebraMap ℚ HField (Z s) := funext hZ
    refine ⟨Z, ?_, eZ⟩
    have h := (h1 e he).1 _ (Submodule.mem_map_of_mem
      (signal_mem_boardSpace hE hN hN0 hAB hA hSm))
    rw [eZ] at h
    exact h
  · rw [h3]
    exact quadratic_on_outputs hE hN hN0 hAB hA hSm Z hZ

end

/-- **`eq:sign-opposite` from `eq:first-insertion`**, for a signed indicator `Z`. -/
theorem sign_opposite_of_firstInsertion {E D F : Diagram} (hE : IsConnectedSkew E)
    (hD : IsConnectedSkew D) (hF : IsConnectedSkew F) {N : ℕ} (hNE : span E = N) (hN0 : 0 < N)
    (hspanD : span D = N) (hspanF : span F = N) (hAB : Disjoint (boundaryY E) (boundaryX E))
    (A S : Finset (Fin (N + 1))) (hA : ∀ j, j ∈ A ↔ j.val ∈ boundaryY E)
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
    (hDX : ∀ k, k ∈ boundaryX D ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    (hDY : ∀ k, k ∈ boundaryY D ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = 1 ∧ j.val = k)
    (hFX : ∀ k, k ∈ boundaryX F ↔ k ∈ boundaryX E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
    (hFY : ∀ k, k ∈ boundaryY F ↔ k ∈ boundaryY E ∨ ∃ j ∈ S, Z j = -1 ∧ j.val = k)
    (hQ : FirstInsertion hE N S fun s => (Z s.1 : ℚ)) :
    cellSchur D = cellSchur F ∧ ∀ n, n ≤ N →
      (coeff n (uS (isConnectedSkew_rotate hF) * (uS hD)⁻¹) = 0
        ↔ coeff n (reflectedRatio hE) = 0) := by
  refine sign_opposite hE hD hF hNE hspanD hspanF hAB A S hA hSm Z hZ hDX hDY hFX hFY
    fun q hq => ?_
  have h := preserves_of_firstInsertion hE hNE hN0 hAB hA hSm _ hQ q hq
  have e : (fun s : S => algebraMap ℚ HField (Z s.1 : ℚ)) = fun s => (Z s.1 : HField) := by
    funext s
    exact map_intCast _ _
  rw [e] at h
  have e2 : twist (fun s : S => (Z s.1 : HField)) q
      = ((fun s : S => (Z s.1 : HField) * q.1 s), fun s : S => -(Z s.1 : HField) * q.2 s) := by
    refine Prod.ext rfl (funext fun s => ?_)
    change -((Z s.1 : HField) * q.2 s) = -(Z s.1 : HField) * q.2 s
    rw [neg_mul]
  rwa [e2] at h

end SkewExistenceAyb
