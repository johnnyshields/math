/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Coframe
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The paired input

Formalizes `shields-2026-skew-existence-ayb.tex`, `lem:paired-input` with `eq:paired`: if
`s_A = s_B` then `U_A U_{A*} = U_B U_{B*}` through order `N`.

**Differs from the paper's route.**  The derivative of the Schur complement is taken on the
cleared polynomial identity, so no derivation of the fraction field is used.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix

/-- The coefficient of `z^m` in `W = U_A U_{A*}`. -/
noncomputable def pairedW {A : Diagram} (hA : IsConnectedSkew A) (m : ℕ) : HField :=
  ∑ k ∈ Finset.range (m + 1), uA hA k * uA (isConnectedSkew_rotate hA) (m - k)

/-! ## Turning the supports -/

theorem mem_boundaryY_rotate {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} :
    k ∈ boundaryY (rotate A) ↔ k ≤ span A ∧ span A - k ∈ boundaryX A := by
  simp only [boundaryY, boundaryX, Finset.mem_filter, Finset.mem_range, span_rotate]
  constructor
  · rintro ⟨hk, h⟩
    have hk' : k ≤ span A := by omega
    rw [wordY_rotate hA hk'] at h
    exact ⟨hk', by omega, h⟩
  · rintro ⟨hk, -, h⟩
    exact ⟨by omega, by rwa [wordY_rotate hA hk]⟩

theorem mem_boundaryX_rotate {A : Diagram} (hA : IsConnectedSkew A) {k : ℕ} :
    k ∈ boundaryX (rotate A) ↔ k ≤ span A ∧ span A - k ∈ boundaryY A := by
  simp only [boundaryY, boundaryX, Finset.mem_filter, Finset.mem_range, span_rotate]
  constructor
  · rintro ⟨hk, h⟩
    have hk' : k ≤ span A := by omega
    rw [wordX_rotate hA hk'] at h
    exact ⟨hk', by omega, h⟩
  · rintro ⟨hk, -, h⟩
    exact ⟨by omega, by rwa [wordX_rotate hA hk]⟩

/-- `H u` computed on any listing of seats carrying the support of `u`. -/
theorem heat_eq_sum_of {ι : Type*} [Fintype ι] {f : ι → ℕ} (hf : Function.Injective f)
    {u : ℕ → HField} (hu : ∀ k, (∀ i, f i ≠ k) → u k = 0) (k : ℕ) :
    heat u k = ∑ i, algebraMap Lambda HField (hh ((k : ℤ) - f i)) * u (f i) := by
  classical
  have h1 : heat u k = ∑ m ∈ (Finset.univ.filter fun i => f i ≤ k).image f,
      hK (k - m) * u m := by
    refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (by omega)
    · rw [hu m fun i e => hm' (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; omega⟩, e⟩), mul_zero]
  rw [h1, Finset.sum_image fun a _ b _ e => hf e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [← Nat.cast_sub h, hh_natCast]; rfl
  · rw [hh_of_neg (by omega), map_zero, zero_mul]

/-! ## Clearing denominators -/

/-- `∂_{h_N} s_A` clears every denominator of `U_A`. -/
theorem exists_numer {A : Diagram} (hA : IsConnectedSkew A) :
    ∃ up : ℕ → Lambda, ∀ k, algebraMap Lambda HField (up k)
      = algebraMap Lambda HField (pderiv (lastLetter hA) (cellSchur A)) * uA hA k := by
  obtain ⟨S⟩ := nonempty_seats hA
  refine ⟨fun k => C ((-1 : ℚ) ^ S.rows) *
    (if k = 0 then S.properDet else ∑ j, if S.y j.succ = k then S.numer j else 0), fun k => ?_⟩
  rw [S.pderiv_cellSchur hA, uA_eq_input hA S, Seats.input, map_mul, map_mul, mul_assoc]
  congr 1
  split_ifs with h
  · rw [mul_one]
  · rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_div_cancel₀ _ S.properDet_map_ne_zero]
    · rw [map_zero, mul_zero]

private theorem pderiv_hh (ℓ : ℕ+) (j : ℤ) :
    pderiv ℓ (hh j) = if j = (ℓ : ℕ) then 1 else 0 := by
  have hℓ : 0 < (ℓ : ℕ) := ℓ.pos
  by_cases hj : j < 0
  · rw [hh_of_neg hj, map_zero, ite_eq_right (by omega)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hj)
  rw [hh_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hPos_zero, pderiv_one, ite_eq_right (by omega)]
  · have e : hPos n = X ⟨n, hn⟩ := hPos_pnat ⟨n, hn⟩
    rw [e]
    by_cases h : (⟨n, hn⟩ : ℕ+) = ℓ
    · subst h
      exact (pderiv_X_self _).trans (by simp)
    · refine (pderiv_X_of_ne h).trans (ite_eq_right fun h' => h ?_).symm
      exact PNat.coe_injective (Nat.cast_inj.mp h')

/-! ## The derivative of the Schur complement -/

/-- **`∂_{h_ℓ} χ_A = [z^{N-ℓ}] U_A U_{A*}`**, cleared of denominators:
`D² W[N - ℓ] = D ∂_ℓ s_A - s_A ∂_ℓ D` with `D = ∂_{h_N} s_A`. -/
theorem sq_mul_pairedW {A : Diagram} (hA : IsConnectedSkew A) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) ≤ span A) :
    let D := pderiv (lastLetter hA) (cellSchur A)
    algebraMap Lambda HField D ^ 2 * pairedW hA (span A - ℓ)
      = algebraMap Lambda HField (D * pderiv ℓ (cellSchur A) - cellSchur A * pderiv ℓ D) := by
  intro D
  set φ := algebraMap Lambda HField with hφ
  have inj : Function.Injective φ := IsFractionRing.injective Lambda HField
  have hA' := isConnectedSkew_rotate hA
  obtain ⟨S⟩ := nonempty_seats hA
  have hD0 : φ D ≠ 0 := (map_ne_zero_iff _ inj).mpr (S.pderiv_cellSchur_ne_zero hA)
  have hD' : pderiv (lastLetter hA') (cellSchur (rotate A)) = D := by
    have : lastLetter hA' = lastLetter hA := Subtype.ext (span_rotate (D := A))
    rw [this, cellSchur_rotate]
  obtain ⟨up, hup⟩ := exists_numer hA
  obtain ⟨vp, hvp⟩ := exists_numer hA'
  rw [hD'] at hvp
  replace hup : ∀ k, φ (up k) = φ D * uA hA k := hup
  replace hvp : ∀ k, φ (vp k) = φ D * uA hA' k := hvp
  set N := span A with hN
  -- the turned input, read at `N - x`
  set w : ℕ → HField := fun x => uA hA' (N - x) with hwdef
  have hfinj : Function.Injective fun i => N - S.x i := fun a b e => by
    have := S.x_le a
    have := S.x_le b
    exact S.x_mono.injective (by simp only at e; omega)
  have hsupp' : ∀ k, (∀ i, N - S.x i ≠ k) → uA hA' k = 0 := fun k hk => by
    refine (isInput_uA hA').support k fun h => ?_
    obtain ⟨hk', hx⟩ := (mem_boundaryY_rotate hA).mp h
    obtain ⟨i, hi⟩ := S.mem_boundaryX.mp hx
    exact hk i (by omega)
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) Lambda :=
    Matrix.of fun i j => hh ((S.x i : ℤ) - S.y j) with hM
  set u : Fin (S.rows + 1) → Lambda := fun j => up (S.y j) with hu
  set v : Fin (S.rows + 1) → Lambda := fun i => vp (N - S.x i) with hv
  have hu0 : u 0 = D := inj (by rw [hu]; simp only [S.y_zero, hup, uA_zero, mul_one])
  have hvlast : v (Fin.last S.rows) = D := inj (by
    rw [hv]; simp only [S.x_last, ← hN, Nat.sub_self, hvp, uA_zero, mul_one])
  have hMu : M *ᵥ u = Pi.single (Fin.last S.rows) (cellSchur A) := by
    funext i
    apply inj
    have e : φ ((M *ᵥ u) i) = φ D * vA hA (S.x i) := by
      rw [vA, S.heat_eq_sum (isInput_uA hA).support, Finset.mul_sum]
      simp only [mulVec, dotProduct, map_sum, map_mul, hM, of_apply, hu, hup]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    rcases eq_or_ne i (Fin.last S.rows) with rfl | hi
    · rw [Pi.single_eq_same, S.x_last, vA_span, chi]
      exact mul_div_cancel₀ _ hD0
    · rw [Pi.single_eq_of_ne hi, map_zero,
        vA_test hA (S.mem_boundaryX.mpr ⟨_, rfl⟩) fun h => hi
          (S.x_mono.injective (h.trans S.x_last.symm)), mul_zero]
  have hvM : ∀ j, j ≠ 0 → (v ᵥ* M) j = 0 := by
    intro j hj
    apply inj
    have hy : 0 < S.y j := by
      have := S.y_mono (Fin.pos_iff_ne_zero.mpr hj)
      omega
    have hyN := S.y_lt j
    have e : φ ((v ᵥ* M) j) = φ D * vA hA' (N - S.y j) := by
      rw [vA, heat_eq_sum_of hfinj hsupp', Finset.mul_sum]
      simp only [vecMul, dotProduct, map_sum, map_mul, hM, of_apply, hv, hvp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := S.x_le i
      rw [show ((N - S.y j : ℕ) : ℤ) - ((N - S.x i : ℕ) : ℤ) = (S.x i : ℤ) - S.y j by omega]
      ring
    rw [e, map_zero, vA_test hA' ((mem_boundaryX_rotate hA).mpr ⟨by omega, ?_⟩)
      (by rw [span_rotate]; omega), mul_zero]
    rw [← hN, show N - (N - S.y j) = S.y j by omega]
    exact S.mem_boundaryY.mpr ⟨j, rfl⟩
  have hvMu : v ⬝ᵥ (M *ᵥ u) = D * cellSchur A := by
    rw [hMu, dotProduct_single, hvlast]
  have hvM0 : (v ᵥ* M) 0 = cellSchur A := by
    have h1 : v ⬝ᵥ (M *ᵥ u) = (v ᵥ* M) 0 * D := by
      rw [dotProduct_mulVec, dotProduct, Finset.sum_eq_single 0, hu0]
      · intro j _ hj; rw [hvM j hj, zero_mul]
      · simp
    have hD1 : D ≠ 0 := S.pderiv_cellSchur_ne_zero hA
    exact mul_right_cancel₀ hD1 (by rw [← h1, hvMu, mul_comm])
  -- differentiate `v M u = D s`
  have key : ∑ i, ∑ j, v i * pderiv ℓ (M i j) * u j
      = D * pderiv ℓ (cellSchur A) - cellSchur A * pderiv ℓ D := by
    have hexp : v ⬝ᵥ (M *ᵥ u) = ∑ i, ∑ j, v i * M i j * u j := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    have hder := congrArg (pderiv ℓ) (hexp.symm.trans hvMu)
    have hsplit : pderiv ℓ (∑ i, ∑ j, v i * M i j * u j)
        = (∑ i, pderiv ℓ (v i) * (M *ᵥ u) i) + (∑ i, ∑ j, v i * pderiv ℓ (M i j) * u j)
          + ∑ j, (v ᵥ* M) j * pderiv ℓ (u j) := by
      have h1 : (∑ i, pderiv ℓ (v i) * (M *ᵥ u) i) = ∑ i, ∑ j, pderiv ℓ (v i) * M i j * u j := by
        simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      have h2 : (∑ j, (v ᵥ* M) j * pderiv ℓ (u j))
          = ∑ i, ∑ j, v i * M i j * pderiv ℓ (u j) := by
        rw [Finset.sum_comm]
        simp only [vecMul, dotProduct, Finset.sum_mul]
      rw [h1, h2, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv_mul, pderiv_mul]
      ring
    have hfirst : (∑ i, pderiv ℓ (v i) * (M *ᵥ u) i) = pderiv ℓ D * cellSchur A := by
      rw [hMu, Finset.sum_eq_single (Fin.last S.rows), Pi.single_eq_same, hvlast]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
      · simp
    have hlast : (∑ j, (v ᵥ* M) j * pderiv ℓ (u j)) = cellSchur A * pderiv ℓ D := by
      rw [Finset.sum_eq_single 0, hvM0, hu0]
      · intro j _ hj; rw [hvM j hj, zero_mul]
      · simp
    rw [hsplit, hfirst, hlast, pderiv_mul] at hder
    linear_combination hder
  rw [← key]
  -- evaluate the left side
  have hinner : ∀ j, ∑ i, (if (S.x i : ℤ) - S.y j = (ℓ : ℕ) then w (S.x i) else 0)
      = if S.y j ≤ N - ℓ then uA hA' (N - ℓ - S.y j) else 0 := by
    intro j
    by_cases hmem : ∃ i, S.x i = S.y j + ℓ
    · obtain ⟨i, hi⟩ := hmem
      have := S.x_le i
      rw [Finset.sum_eq_single i, ite_eq_left (by omega), ite_eq_left (by omega), hwdef]
      · simp only; congr 1; omega
      · intro i' _ hi'
        refine ite_eq_right fun h => hi' (S.x_mono.injective ?_)
        omega
      · simp
    · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hmem ⟨i, by omega⟩]
      split_ifs with h
      · refine (hsupp' _ fun i e => hmem ⟨i, ?_⟩).symm
        have := S.x_le i
        omega
      · rfl
  have hsum : pairedW hA (N - ℓ) = ∑ j, uA hA (S.y j) *
      (if S.y j ≤ N - ℓ then uA hA' (N - ℓ - S.y j) else 0) := by
    have e : pairedW hA (N - ℓ) = ∑ m ∈ (Finset.univ.filter fun j => S.y j ≤ N - ℓ).image S.y,
        uA hA m * uA hA' (N - ℓ - m) := by
      refine (Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_).symm
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_filter] at hj
        exact Finset.mem_range.mpr (by omega)
      · rw [(isInput_uA hA).support m fun h => ?_, zero_mul]
        obtain ⟨j, hj⟩ := S.mem_boundaryY.mp h
        exact hm' (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; omega⟩, hj⟩)
    rw [e, Finset.sum_image fun a _ b _ h => S.y_mono.injective h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hφ2 : φ (∑ i, ∑ j, v i * pderiv ℓ (M i j) * u j)
      = ∑ j, ∑ i, φ (v i * pderiv ℓ (M i j) * u j) := by
    rw [map_sum φ, Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => map_sum φ _ _).trans ?_
    rw [Finset.sum_comm]
  rw [hsum, Finset.mul_sum, hφ2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hinner j, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hM, of_apply, pderiv_hh, map_mul, apply_ite φ, map_one, map_zero, hu, hv, hup, hvp,
    hwdef]
  split_ifs <;> ring

/-! ## The top coefficient -/

/-- `[z^N] H U_A U_{A*} = χ_A`. -/
theorem sum_hK_mul_pairedW {A : Diagram} (hA : IsConnectedSkew A) :
    ∑ k ∈ Finset.range (span A + 1), hK (span A - k) * pairedW hA k = chi hA := by
  have hA' := isConnectedSkew_rotate hA
  set N := span A with hN
  have conv : ∀ (f g : ℕ → HField) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g)
        = ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
    intro f g n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have hV : PowerSeries.mk (vA hA) = PowerSeries.mk (uA hA) * PowerSeries.mk hK := by
    ext n
    rw [mul_comm, conv, PowerSeries.coeff_mk, vA, heat]
    rw [← Finset.sum_range_reflect (fun k => hK k * uA hA (n - k))]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    congr 2; omega
  have hW : PowerSeries.mk (pairedW hA)
      = PowerSeries.mk (uA hA) * PowerSeries.mk (uA hA') := by
    ext n
    rw [conv, PowerSeries.coeff_mk, pairedW]
  have h1 : PowerSeries.coeff N (PowerSeries.mk (pairedW hA) * PowerSeries.mk hK)
      = PowerSeries.coeff N (PowerSeries.mk (vA hA) * PowerSeries.mk (uA hA')) := by
    rw [hV, hW, mul_right_comm]
  rw [conv, conv] at h1
  have h2 : ∑ k ∈ Finset.range (N + 1), hK (N - k) * pairedW hA k
      = ∑ k ∈ Finset.range (N + 1), pairedW hA k * hK (N - k) :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h2, h1, Finset.sum_eq_single N, Nat.sub_self, uA_zero, mul_one, hN, vA_span]
  · intro m hm hmN
    have hmN' : m ≤ N := by have := Finset.mem_range.mp hm; omega
    by_cases h : N - m ∈ boundaryY (rotate A)
    · have hx := ((mem_boundaryY_rotate hA).mp h).2
      rw [← hN, show N - (N - m) = m by omega] at hx
      rw [vA_test hA hx hmN, zero_mul]
    · rw [(isInput_uA hA').support _ h, mul_zero]
  · simp

/-! ## The paired input -/

/-- **`lem:paired-input`** with `eq:paired`: coequal diagrams have the same
`W = U_A U_{A*}` through order `N`. -/
theorem paired_input {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {m : ℕ} (hm : m ≤ span A) :
    pairedW hA m = pairedW hB m := by
  have hspan : span A = span B := (coequal_invariants hA hB h).1
  have hL : lastLetter hB = lastLetter hA := Subtype.ext hspan.symm
  have low : ∀ k, k < span A → pairedW hA k = pairedW hB k := by
    intro k hk
    have hpos : 0 < span A - k := by omega
    have h1 := sq_mul_pairedW hA ⟨span A - k, hpos⟩ (Nat.sub_le _ _)
    have h2 := sq_mul_pairedW hB ⟨span A - k, hpos⟩ (hspan ▸ Nat.sub_le _ _)
    simp only [PNat.mk_coe] at h1 h2
    rw [hL, ← h, ← hspan] at h2
    rw [show span A - (span A - k) = k by omega] at h1 h2
    obtain ⟨S⟩ := nonempty_seats hA
    refine mul_left_cancel₀ (pow_ne_zero 2 ?_) (h1.trans h2.symm)
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda HField)).mpr
      (S.pderiv_cellSchur_ne_zero hA)
  rcases hm.lt_or_eq with hlt | rfl
  · exact low m hlt
  have hchi : chi hA = chi hB := by simp only [chi, hL, h]
  have h1 := sum_hK_mul_pairedW hA
  have h2 := sum_hK_mul_pairedW hB
  rw [← hspan, ← hchi, ← h1, Finset.sum_range_succ, Finset.sum_range_succ] at h2
  have hlow : ∑ k ∈ Finset.range (span A), hK (span A - k) * pairedW hB k
      = ∑ k ∈ Finset.range (span A), hK (span A - k) * pairedW hA k :=
    Finset.sum_congr rfl fun k hk => by rw [low k (Finset.mem_range.mp hk)]
  rw [hlow] at h2
  have h3 := add_left_cancel h2
  simpa [hK] using h3.symm

/-! ## The ratio `R` -/

/-- **`eq:paired`, the ratio.**  Through order `N`,
`R = U_B / U_A = U_{A*} / U_{B*}`. -/
theorem paired_ratio {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {m : ℕ} (hm : m ≤ span A) :
    PowerSeries.coeff m (PowerSeries.mk (uA hB) * (PowerSeries.mk (uA hA))⁻¹)
      = PowerSeries.coeff m (PowerSeries.mk (uA (isConnectedSkew_rotate hA)) *
          (PowerSeries.mk (uA (isConnectedSkew_rotate hB)))⁻¹) := by
  have hmk : ∀ {D : Diagram} (hD : IsConnectedSkew D),
      PowerSeries.mk (pairedW hD) =
        PowerSeries.mk (uA hD) * PowerSeries.mk (uA (isConnectedSkew_rotate hD)) := by
    intro D hD
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk, pairedW]
    simp
  have hunit : ∀ {D : Diagram} (hD : IsConnectedSkew D),
      PowerSeries.constantCoeff (PowerSeries.mk (uA hD)) ≠ 0 := by
    intro D hD
    rw [PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  set a := PowerSeries.mk (uA hA) with ha
  set a' := PowerSeries.mk (uA (isConnectedSkew_rotate hA)) with ha'
  set b := PowerSeries.mk (uA hB) with hb
  set b' := PowerSeries.mk (uA (isConnectedSkew_rotate hB)) with hb'
  have key : b * a⁻¹ - a' * b'⁻¹ =
      (PowerSeries.mk (pairedW hB) - PowerSeries.mk (pairedW hA)) * (a⁻¹ * b'⁻¹) := by
    have h1 : a * a⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (hunit hA)
    have h2 : b' * b'⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (hunit (isConnectedSkew_rotate hB))
    rw [hmk hA, hmk hB, ← ha, ← ha', ← hb, ← hb']
    linear_combination (a' * b'⁻¹) * h1 - (b * a⁻¹) * h2
  have hdvd : (PowerSeries.X : PowerSeries HField) ^ (span A + 1) ∣
      PowerSeries.mk (pairedW hB) - PowerSeries.mk (pairedW hA) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      paired_input hA hB h (by omega), sub_self]
  have hz := PowerSeries.X_pow_dvd_iff.mp (key ▸ hdvd.mul_right (a⁻¹ * b'⁻¹)) m (by omega)
  rwa [map_sub, sub_eq_zero] at hz

end SkewExistenceAyb
