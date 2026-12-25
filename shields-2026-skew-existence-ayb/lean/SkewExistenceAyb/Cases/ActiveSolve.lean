/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.ActiveCorner
import SkewExistenceAyb.Layers.CapInput

/-!
# The solves at a retained column, and `eq:active-column` (`subsec:active-column`)

The column of the initial fragment is `(∂ S) / S`, the column of the owner of the corner is
`-(T / S) / χ`, the column `S` is affine in the letter `h_H`, and `eq:active-column` follows on
both words.

**Differs from the paper's route.**  No residue is taken and no regularity of the other word's
difference is needed: with `D` the common difference of the columns, `χ S D` and `μ S' D` are free
of `h_H`, where `μ` is `1` or the monic of a second owner; differentiating in `h_H` gives `D = 0`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix MvPolynomial Finset
open PowerSeries (coeff)

variable {N m H a l p x c d j : ℕ} {A : Diagram}

/-! ## The solves on one word -/

/-- The log row of one word: `∂_{h_ℓ} log U_A` read by the rows of `[C_A]`. -/
theorem board_log_row (hA : IsConnectedSkew A) (hN : span A = N) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) ≤ N)
    {i : ℕ} (hi : i ≤ N) :
    coeff i (qS hA ℓ)
      = ∑ b ∈ range (N - ℓ + 1), ent (cM hA hN) i b * coeff (N - ℓ - b) (wS hA) := by
  have hi' : i < N + 1 := by omega
  have e : qM hA hN *ᵥ eVec N ℓ = cM hA hN *ᵥ (hankelW N (wS hA) *ᵥ eVec N ℓ) := by
    rw [mulVec_mulVec, cM, Matrix.mul_assoc, hankelInv_mul (constantCoeff_wS hA), Matrix.mul_one]
  have e1 := congrFun e ⟨i, hi'⟩
  rw [qM_mulVec_eVec] at e1
  change coeff i (qS hA ℓ) = _ at e1
  have hℓ' : (ℓ : ℕ) < N + 1 := by omega
  have hv : ∀ b : Fin (N + 1), (hankelW N (wS hA) *ᵥ eVec N ℓ) b
      = if b.val ≤ N - ℓ then coeff (N - ℓ - b.val) (wS hA) else 0 := by
    intro b
    have := eVec_eq_single (N := N) ⟨ℓ, hℓ'⟩
    change (hankelW N (wS hA) *ᵥ eVec N (⟨ℓ, hℓ'⟩ : Fin (N + 1)).val) b = _
    rw [this, mulVec_single_one, col_apply]
    simp only [hankelW, submatrix_apply, id_eq, toep, of_apply, Fin.le_def, Fin.val_rev]
    have := b.isLt
    split_ifs <;> first | rfl | (congr 2; omega)
  rw [e1, mulVec, dotProduct]
  have : ∀ b : Fin (N + 1), cM hA hN ⟨i, hi'⟩ b * (hankelW N (wS hA) *ᵥ eVec N ℓ) b
      = if b.val ≤ N - ℓ then ent (cM hA hN) i b.val * coeff (N - ℓ - b.val) (wS hA) else 0 := by
    intro b
    rw [hv]
    split_ifs
    · rw [ent_of_lt _ hi' b.isLt]
    · rw [mul_zero]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range
    (fun b => if b ≤ N - ℓ then ent (cM hA hN) i b * coeff (N - ℓ - b) (wS hA) else 0),
    ← sum_subset (range_mono (show N - ℓ + 1 ≤ N + 1 by omega))]
  · refine sum_congr rfl fun b hb => ite_eq_left ?_
    rw [mem_range] at hb
    omega
  · intro b _ hb
    rw [mem_range] at hb
    exact ite_eq_right (by omega)

/-- **The column of an initial fragment**: after a cut at `d ≤ c`, the column `c` of `[C_A]` on
the rows `j ≤ d` is `(∂_{h_c} S) / S` with `S = U_A`. -/
theorem initial_column (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A d) (c0 : 0 < c)
    (cN : c ≤ N) (hj : j ≤ d) (dc : d ≤ c) :
    ent (cM hA hN) j (N - c) = coeff j (qS hA (c.toPNat c0)) := by
  have dN : d < N := hN ▸ cut.1
  have key := board_log_row hA hN (c.toPNat c0) (show c ≤ N from cN) (i := j) (by omega)
  change _ = ∑ b ∈ range (N - c + 1), ent (cM hA hN) j b * coeff (N - c - b) (wS hA) at key
  rw [key, sum_range_succ, sum_eq_zero fun b hb => by
    rw [mem_range] at hb
    rw [show b = N - (N - b) by omega, cM_eq_zero_of_cut hA hN cut hj (by omega) (by omega),
      zero_mul], zero_add, Nat.sub_self, coeff_wS]
  simp [pairedW, uA_zero]

/-- **The column of an item**: at the closing `a + l` of the item `[a, a + l]` the rows `a + j`
are `-(U_D / U_A) / χ_D`, only the left multiplier entering. -/
theorem item_column {D : Diagram} (I : ItemOf A a l D) (hA : IsConnectedSkew A) (hN : span A = N)
    (hj : j ≤ l) :
    ent (cM hA hN) (a + j) (N - (a + l))
      = -(chi I.connected)⁻¹ * coeff j (I.nu hA) := by
  have l0 : 0 < l := I.span_eq ▸ span_pos I.connected
  have zero : ∀ i ≤ l, ent (cM I.connected I.span_eq) i 0 = 0 := by
    intro i hi
    have key := board_log_row I.connected I.span_eq (l.toPNat l0) (le_refl l) (i := i) hi
    change _ = ∑ b ∈ range (l - l + 1),
      ent (cM I.connected I.span_eq) i b * coeff (l - l - b) (wS I.connected) at key
    rw [Nat.sub_self, sum_range_one, Nat.sub_zero, coeff_wS, qS,
      dS_uS_eq_zero I.connected (show span D ≤ ((l.toPNat l0) : ℕ) from I.span_eq.le),
      zero_mul, map_zero] at key
    simpa [pairedW, uA_zero] using key.symm
  have mu0 : coeff 0 (I.mu hA) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (constantCoeff_nu I hA).2
  have := I.local_block hA hN (x := j) (y := 0) hj (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  rw [this]
  simp only [Nat.zero_add, sum_range_one, and_true, Nat.sub_self, mu0, mul_one]
  rw [sum_eq_single 0]
  · rw [zero 0 (Nat.zero_le _), ite_eq_left rfl, Nat.sub_zero]
    ring
  · intro i hi i0
    rw [mem_range] at hi
    rw [zero i (by omega), ite_eq_right i0, sub_zero, mul_zero]
  · simp

/-! ## The letter `h_c` -/

/-- **The column is affine in `h_c`**: after a cut at `d ≤ c`, `∂_{h_c}² U_A = 0` through
`d`. -/
theorem dh_dh_uA (hA : IsConnectedSkew A) (cut : IsCut A d) (c0 : 0 < c) (dc : d ≤ c) :
    ∀ k ≤ d, dh (c.toPNat c0) (dh (c.toPNat c0) (uA hA k)) = 0 := by
  have uniq := (Layers.weak_system hA cut.1 cut.2 0).2
  have first : ∀ k ∈ Layers.upTo (boundaryX A) d,
      heat (fun i => dh (c.toPNat c0) (uA hA i)) k = -(if k = c then 1 else 0) := by
    intro k hk
    obtain ⟨-, kd, kX⟩ := Layers.mem_upTo.1 hk
    have kc : k ≤ c := by omega
    have d := Layers.dh_heat (c.toPNat c0) (uA hA) k
    rw [(isInput_uA hA).test k kX (by have := cut.1; omega), dh_zero] at d
    change 0 = _ + (if c ≤ k then uA hA (k - c) else 0) at d
    have e : (if c ≤ k then uA hA (k - c) else 0) = if k = c then 1 else 0 := by
      by_cases h : k = c
      · rw [ite_eq_left (by omega), ite_eq_left h, show k - c = 0 by omega, uA_zero]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [e] at d
    exact eq_neg_of_add_eq_zero_left d.symm
  refine uniq (fun i => dh (c.toPNat c0) (dh (c.toPNat c0) (uA hA i))) ?_ ?_ ?_
  · rw [uA_zero, dh_one, dh_zero]
  · intro i _ hi
    rw [(isInput_uA hA).support i hi, dh_zero, dh_zero]
  · intro k hk
    have d := Layers.dh_heat (c.toPNat c0) (fun i => dh (c.toPNat c0) (uA hA i)) k
    have z : dh (c.toPNat c0) (-(if k = c then (1 : HField) else 0)) = 0 := by
      split_ifs <;> simp [dh_neg, dh_one, dh_zero]
    have z' : (if ((c.toPNat c0) : ℕ) ≤ k
        then dh (c.toPNat c0) (uA hA (k - ((c.toPNat c0) : ℕ))) else 0) = 0 := by
      split_ifs with h
      · change c ≤ k at h
        obtain ⟨-, kd, -⟩ := Layers.mem_upTo.1 hk
        have kc : k ≤ c := by omega
        change dh (c.toPNat c0) (uA hA (k - c)) = 0
        rw [show k - c = 0 by omega, uA_zero, dh_one]
      · rfl
    rw [first k hk, z, z', add_zero] at d
    exact d.symm

/-- **A diagonal entry between the cuts `J - 1` and `J`** is free of the letters below `J`. -/
theorem dh_singleton {J : ℕ} (hA : IsConnectedSkew A) (hN : span A = N) (cut : IsCut A J)
    (cut' : IsCut A (J - 1)) (c0 : 0 < c) (cJ : c < J) :
    dh (c.toPNat c0) (ent (cM hA hN) J (N - J)) = 0 := by
  have J0 : 0 < J := by omega
  set w : ℕ → HField := fun i => dh (J.toPNat J0) (uA hA i) with hw
  have rows : ∀ k, 1 ≤ k → k ≤ J → k ∈ boundaryX A →
      heat w k = -(if k = J then 1 else 0) := by
    intro k _ kJ kX
    have d := Layers.dh_heat (J.toPNat J0) (uA hA) k
    rw [(isInput_uA hA).test k kX (by have := cut.1; omega), dh_zero] at d
    change 0 = _ + (if J ≤ k then uA hA (k - J) else 0) at d
    have e : (if J ≤ k then uA hA (k - J) else 0) = if k = J then 1 else 0 := by
      by_cases h : k = J
      · rw [ite_eq_left (by omega), ite_eq_left h, show k - J = 0 by omega, uA_zero]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    rw [e] at d
    exact eq_neg_of_add_eq_zero_left d.symm
  have w0 : w 0 = 0 := by rw [hw]; simp only [uA_zero, dh_one]
  have supp : ∀ i, i ∉ boundaryY A → w i = 0 := fun i hi => by
    rw [hw]; simp only [(isInput_uA hA).support i hi, dh_zero]
  have low : ∀ i < J, w i = 0 := fun i hi =>
    (Layers.weak_system hA (m := J - 1) (by have := cut.1; omega) cut'.2 0).2 w w0
      (fun i _ h => supp i h)
      (fun k hk => by
        obtain ⟨k1, kJ, kX⟩ := Layers.mem_upTo.1 hk
        rw [rows k k1 (by omega) kX, ite_eq_right (by omega), neg_zero]) i (by omega)
  have entry : ent (cM hA hN) J (N - J) = w J := by
    rw [initial_column hA hN cut J0 (by have := cut.1; omega) le_rfl le_rfl, qS,
      PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
      sum_eq_zero fun i hi => by
        rw [mem_range] at hi
        rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk,
          show dh (J.toPNat J0) (uA hA i) = 0 from low i hi, zero_mul], zero_add, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, uS,
      PowerSeries.constantCoeff_mk, uA_zero, inv_one, mul_one, dS, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
  rw [entry]
  refine (Layers.weak_system hA cut.1 cut.2 0).2 (fun i => dh (c.toPNat c0) (w i))
    (by rw [w0, dh_zero]) (fun i _ h => by rw [supp i h, dh_zero]) (fun k hk => ?_) J le_rfl
  obtain ⟨k1, kJ, kX⟩ := Layers.mem_upTo.1 hk
  have d := Layers.dh_heat (c.toPNat c0) w k
  have z : dh (c.toPNat c0) (-(if k = J then (1 : HField) else 0)) = 0 := by
    split_ifs <;> simp [dh_neg, dh_one, dh_zero]
  have z' : (if ((c.toPNat c0) : ℕ) ≤ k then w (k - ((c.toPNat c0) : ℕ)) else 0) = 0 := by
    split_ifs with h
    · change c ≤ k at h
      exact low _ (by change k - c < J; omega)
    · rfl
  rw [rows k k1 kJ kX, z, z', add_zero] at d
  exact d.symm

/-! ## Elimination of the common difference -/

/-- `χ S D` and `μ S' D` free of `h`, with `∂χ = 1`, `μ = 1` or a second monic `χ'`, and `S, S'`
of constant term one: then `D` vanishes through the order. -/
private theorem eliminate (ℓ : ℕ+) {chiD mu : HField} {S S' D : PowerSeries HField} {n : ℕ}
    (S0 : PowerSeries.constantCoeff S = 1) (S0' : PowerSeries.constantCoeff S' = 1)
    (dchi : dh ℓ chiD = 1) (two : mu = 1 ∨ dh ℓ mu = 1 ∧ mu ≠ chiD)
    (left : ∀ k ≤ n, dh ℓ (chiD * coeff k (D * S)) = 0)
    (right : ∀ k ≤ n, dh ℓ (mu * coeff k (D * S')) = 0) : ∀ k ≤ n, coeff k D = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro kn
  have low : ∀ T : PowerSeries HField, PowerSeries.constantCoeff T = 1 →
      coeff k (D * T) = coeff k D := by
    intro T T0
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, T0, mul_one]
    · rintro ⟨i, j'⟩ mem ne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at mem
      have j0 : j' ≠ 0 := fun e => ne (by subst e; rw [show i = k by omega])
      rw [ih i (by omega) (by omega), zero_mul]
    · intro h0
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.add_zero k)) h0
  have h1 := left k kn
  have h2 := right k kn
  rw [low S S0, dh_mul, dchi, one_mul] at h1
  rw [low S' S0'] at h2
  rcases two with rfl | ⟨dmu, ne⟩
  · rw [one_mul] at h2
    rwa [h2, mul_zero, add_zero] at h1
  · rw [dh_mul, dmu, one_mul] at h2
    have : (chiD - mu) * dh ℓ (coeff k D) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with z | z
    · exact absurd (sub_eq_zero.1 z).symm ne
    · rwa [z, mul_zero, add_zero] at h1

/-! ## `eq:active-column` -/

namespace Coequal

variable {F G : Diagram}

private theorem active_column_of_owner {h : Coequal F G N} (C : FreeCorner h m c p x)
    (cuts : IsCut F (x - 1) ∧ IsCut F (x + c) ∧ IsCut G (x - 1) ∧ IsCut G (x + c))
    {n : ℕ} (nc : n ≤ c) (cutF : ∃ d, n ≤ d ∧ d ≤ c ∧ IsCut F d)
    (cutG : ∃ d, n ≤ d ∧ d ≤ c ∧ IsCut G d)
    (period : ∀ j, 1 ≤ j → j ≤ n → ent h.xM (x + j) (N - (x + c)) = ent h.xM j (N - c))
    (own : IsPositiveItem (wordX F) (wordY F) x (x + c)) :
    ∀ j, 1 ≤ j → j ≤ n →
      ent (cM h.left h.span_left) (x + j) (N - (x + c)) = ent (cM h.left h.span_left) j (N - c) ∧
      ent (cM h.right h.span_right) (x + j) (N - (x + c))
        = ent (cM h.right h.span_right) j (N - c) := by
  obtain ⟨dF, nF, Fc, cutF⟩ := cutF
  obtain ⟨dG, nG, Gc, cutG⟩ := cutG
  obtain ⟨x1, xm⟩ := C.inside
  have hN := C.total
  have c0 := C.reach
  have xN : x + c < N := by omega
  set ℓ : ℕ+ := (c.toPNat c0) with hℓ
  set S := uS h.left with hS
  set S' := uS h.right with hS'
  have S0 : PowerSeries.constantCoeff S = 1 := by
    rw [hS, uS, PowerSeries.constantCoeff_mk, uA_zero]
  have S0' : PowerSeries.constantCoeff S' = 1 := by
    rw [hS', uS, PowerSeries.constantCoeff_mk, uA_zero]
  have Sinv : S⁻¹ * S = 1 := PowerSeries.inv_mul_cancel _ (by rw [S0]; exact one_ne_zero)
  have Sinv' : S'⁻¹ * S' = 1 := PowerSeries.inv_mul_cancel _ (by rw [S0']; exact one_ne_zero)
  -- the owner on the first word
  obtain ⟨E, hE'⟩ := exists_itemOf h.left own (h.span_left.symm ▸ xN)
  have hE : ItemOf F x c E := by rwa [show x + c - x = c by omega] at hE'
  set chiD := chi hE.connected with hchiD
  have chi0 : chiD ≠ 0 := chi_ne_zero _
  have dchi : dh ℓ chiD = 1 := by
    rw [hchiD, dh_chi hE.connected (show span E ≤ (ℓ : ℕ) from hE.span_eq.le),
      ite_eq_left (show (ℓ : ℕ) = span E from hE.span_eq.symm)]
  set T := uS hE.connected with hT
  set ef : PowerSeries HField :=
    PowerSeries.mk fun j => ent (cM h.left h.span_left) (x + j) (N - (x + c)) with hef
  set eg : PowerSeries HField :=
    PowerSeries.mk fun j => ent (cM h.right h.span_right) (x + j) (N - (x + c)) with heg
  have efA : Agree c ef (PowerSeries.C (-chiD⁻¹) * (T * S⁻¹)) := by
    intro k hk
    rw [hef, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      item_column hE h.left h.span_left hk]
    rfl
  have initF : ∀ k ≤ n, ent (cM h.left h.span_left) k (N - c) = coeff k (dS ℓ S * S⁻¹) :=
    fun k hk => initial_column h.left h.span_left cutF c0 (by omega) (hk.trans nF) Fc
  have initG : ∀ k ≤ n, ent (cM h.right h.span_right) k (N - c) = coeff k (dS ℓ S' * S'⁻¹) :=
    fun k hk => initial_column h.right h.span_right cutG c0 (by omega) (hk.trans nG) Gc
  set D : PowerSeries HField := ef - dS ℓ S * S⁻¹ + PowerSeries.C chiD⁻¹ with hD
  have D0 : coeff 0 D = 0 := by
    have i0 : coeff 0 (dS ℓ S * S⁻¹) = 0 := by
      rw [← initF 0 (Nat.zero_le _), ent_of_lt _ (by omega) (by omega)]
      rw [cM, mul_apply]
      exact sum_eq_zero fun k _ => by
        rw [show (⟨0, _⟩ : Fin (N + 1)) = 0 from rfl, qM_zero_row, zero_mul]
    have e0 : coeff 0 ef = -chiD⁻¹ := by
      rw [efA 0 (Nat.zero_le _), PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_inv, S0, inv_one, mul_one, hT, uS,
        PowerSeries.constantCoeff_mk, uA_zero, mul_one]
    rw [hD, map_add, map_sub, i0, e0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_C]
    ring
  -- the two words have the same difference of columns
  have Dk : ∀ k, 1 ≤ k → k ≤ n → coeff k D
      = ent (cM h.right h.span_right) (x + k) (N - (x + c))
        - ent (cM h.right h.span_right) k (N - c) := by
    intro k k1 kc
    have e := period k k1 kc
    rw [h.ent_xM, h.ent_xM] at e
    rw [hD, map_add, map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), add_zero, hef,
      PowerSeries.coeff_mk, ← initF k kc]
    linear_combination -e
  have affine : ∀ {B : Diagram} (hB : IsConnectedSkew B) {d : ℕ}, IsCut B d → d ≤ c → ∀ k ≤ d,
      dh ℓ (coeff k (uS hB)) = coeff k (dS ℓ (uS hB)) ∧ dh ℓ (coeff k (dS ℓ (uS hB))) = 0 := by
    intro B hB d cut dc k hk
    refine ⟨by rw [dS, PowerSeries.coeff_mk], ?_⟩
    rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk]
    exact dh_dh_uA hB cut c0 dc k hk
  have freeT : ∀ {B : Diagram} (hB : IsConnectedSkew B), span B ≤ c → ∀ k,
      dh ℓ (coeff k (uS hB)) = 0 := by
    intro B hB sB k
    rw [uS, PowerSeries.coeff_mk]
    exact dh_uA hB (show span B ≤ (ℓ : ℕ) from sB) k
  -- the first word
  have left : ∀ k ≤ n, dh ℓ (chiD * coeff k (D * S)) = 0 := by
    intro k hk
    have ag : Agree c (D * S)
        (PowerSeries.C (-chiD⁻¹) * T - dS ℓ S + PowerSeries.C chiD⁻¹ * S) := by
      have e : D * S = ef * S - dS ℓ S + PowerSeries.C chiD⁻¹ * S := by
        rw [hD, add_mul, sub_mul, mul_assoc (dS ℓ S), Sinv, mul_one]
      have e' : PowerSeries.C (-chiD⁻¹) * (T * S⁻¹) * S = PowerSeries.C (-chiD⁻¹) * T := by
        rw [mul_assoc, mul_assoc T, Sinv, mul_one]
      intro i hi
      have := (efA.mul (g := S) (g' := S) (fun _ _ => rfl)) i hi
      rw [e'] at this
      rw [e, map_add, map_sub, map_add, map_sub, this]
    have val : chiD * coeff k (D * S)
        = coeff k S - coeff k T - chiD * coeff k (dS ℓ S) := by
      rw [ag k (hk.trans nc), map_add, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul]
      field_simp
      ring
    obtain ⟨a1, a2⟩ := affine h.left cutF Fc k (hk.trans nF)
    rw [val, dh_sub, dh_sub, dh_mul, dchi, a1, a2, freeT hE.connected hE.span_eq.le k]
    ring
  -- the second word
  have second : ∃ mu : HField, (mu = 1 ∨ dh ℓ mu = 1 ∧ mu ≠ chiD) ∧
      ∀ k ≤ n, dh ℓ (mu * coeff k (D * S')) = 0 := by
    by_cases ownG : IsPositiveItem (wordX G) (wordY G) x (x + c)
    · obtain ⟨E₂, hE₂'⟩ := exists_itemOf h.right ownG (h.span_right.symm ▸ xN)
      have hE₂ : ItemOf G x c E₂ := by rwa [show x + c - x = c by omega] at hE₂'
      set mu := chi hE₂.connected with hmu
      have mu0 : mu ≠ 0 := chi_ne_zero _
      have dmu : dh ℓ mu = 1 := by
        rw [hmu, dh_chi hE₂.connected (show span E₂ ≤ (ℓ : ℕ) from hE₂.span_eq.le),
          ite_eq_left (show (ℓ : ℕ) = span E₂ from hE₂.span_eq.symm)]
      set T' := uS hE₂.connected with hT'
      have egA : Agree c eg (PowerSeries.C (-mu⁻¹) * (T' * S'⁻¹)) := by
        intro k hk
        rw [heg, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
          item_column hE₂ h.right h.span_right hk]
        rfl
      have T0 : coeff 0 T = 1 ∧ coeff 0 T' = 1 := by
        constructor <;> simp [hT, hT', uS, uA_zero]
      have e0 : coeff 0 eg = -mu⁻¹ := by
        rw [egA 0 (Nat.zero_le _), PowerSeries.coeff_C_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv,
          S0', inv_one, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, T0.2, mul_one]
      have ne : mu ≠ chiD := by
        intro e
        have act := C.active
        rw [diagList, ite_eq_left xm.le, show m - x = N - (x + c) by omega, h.ent_xM] at act
        have eF := item_column hE h.left h.span_left (j := 0) (Nat.zero_le _)
        have eG := item_column hE₂ h.right h.span_right (j := 0) (Nat.zero_le _)
        rw [Nat.add_zero] at eF eG
        refine act ?_
        have n1 : coeff 0 (hE.nu h.left) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact (constantCoeff_nu hE h.left).1
        have n2 : coeff 0 (hE₂.nu h.right) = 1 := by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact (constantCoeff_nu hE₂ h.right).1
        rw [eF, eG, n1, n2, ← hchiD, ← hmu, e, sub_self]
      refine ⟨mu, Or.inr ⟨dmu, ne⟩, fun k hk => ?_⟩
      have ag : Agree n (D * S')
          (PowerSeries.C (-mu⁻¹) * T' - dS ℓ S' + PowerSeries.C mu⁻¹ * S') := by
        have De : Agree n D (eg - dS ℓ S' * S'⁻¹ + PowerSeries.C mu⁻¹) := by
          intro i hi
          rw [map_add (coeff i) (eg - dS ℓ S' * S'⁻¹), map_sub (coeff i) eg, PowerSeries.coeff_C,
            ← initG i hi]
          rcases Nat.eq_zero_or_pos i with rfl | i0
          · have z : ent (cM h.right h.span_right) 0 (N - c) = 0 := ent_cM_row_zero _ _ _
            rw [D0, e0, z, ite_eq_left rfl]
            ring
          · rw [Dk i i0 hi, heg, PowerSeries.coeff_mk, ite_eq_right (by omega), add_zero]
        have e : (eg - dS ℓ S' * S'⁻¹ + PowerSeries.C mu⁻¹) * S'
            = eg * S' - dS ℓ S' + PowerSeries.C mu⁻¹ * S' := by
          rw [add_mul, sub_mul, mul_assoc (dS ℓ S'), Sinv', mul_one]
        have e' : PowerSeries.C (-mu⁻¹) * (T' * S'⁻¹) * S' = PowerSeries.C (-mu⁻¹) * T' := by
          rw [mul_assoc, mul_assoc T', Sinv', mul_one]
        intro i hi
        have h1 := (De.mul (g := S') (g' := S') (fun _ _ => rfl)) i hi
        have h2 := (egA.mul (g := S') (g' := S') (fun _ _ => rfl)) i (hi.trans nc)
        rw [e'] at h2
        rw [h1, e, map_add, map_sub, map_add, map_sub, h2]
      have val : mu * coeff k (D * S')
          = coeff k S' - coeff k T' - mu * coeff k (dS ℓ S') := by
        rw [ag k hk, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
        field_simp
        ring
      obtain ⟨a1, a2⟩ := affine h.right cutG Gc k (hk.trans nG)
      rw [val, dh_sub, dh_sub, dh_mul, dmu, a1, a2, freeT hE₂.connected hE₂.span_eq.le k]
      ring
    · -- the last cut inside the corner
      have cw := closedWord_wordX_wordY h.right
      have spanG := h.span_right
      have found : ∃ k, x ≤ k ∧ k < x + c ∧ IsCut G k := by
        by_contra none
        refine ownG ⟨x1, by omega, cuts.2.2.1.2, cuts.2.2.2.2, fun k k1 k2 => ?_⟩
        have pos : 0 < wordHeight (wordX G) (wordY G) k := cw.height_pos k (by omega)
        have ne : heightB G k ≠ 1 := fun e => none ⟨k, k1, k2, by omega, e⟩
        change heightB G k ≠ 1 at ne
        change 1 < heightB G k
        change 0 < heightB G k at pos
        omega
      classical
      obtain ⟨k₀, a1, a2, a3⟩ := found
      let P : ℕ → Prop := fun k => x ≤ k ∧ k < x + c ∧ IsCut G k
      set k := Nat.findGreatest P (x + c) with hk
      obtain ⟨xk, kJ, cutk⟩ : P k :=
        Nat.findGreatest_spec (P := P) (m := k₀) (by omega) ⟨a1, a2, a3⟩
      have last : ∀ i, k < i → i < x + c → ¬IsCut G i := fun i i1 i2 ci =>
        Nat.findGreatest_is_greatest (P := P) (n := x + c) i1 (by omega) ⟨by omega, i2, ci⟩
      have zero : ∀ i, x + i ≤ k → coeff i eg = 0 := by
        intro i hi
        rw [heg, PowerSeries.coeff_mk]
        exact cM_eq_zero_of_cut h.right h.span_right cutk hi kJ (by omega)
      have free : ∃ Q : PowerSeries HField, Agree c (eg * S') Q ∧
          ∀ i ≤ c, dh ℓ (coeff i Q) = 0 := by
        obtain ⟨s, hs⟩ : ∃ s, s = k + 1 - x := ⟨_, rfl⟩
        rcases eq_or_lt_of_le (show k + 1 ≤ x + c by omega) with single | more
        · have sc : s = c := by omega
          set e := ent (cM h.right h.span_right) (x + c) (N - (x + c)) with he
          have de : dh ℓ e = 0 := by
            refine dh_singleton h.right h.span_right cuts.2.2.2 ?_ c0 (by omega)
            rwa [show x + c - 1 = k by omega]
          have egA : Agree c eg (PowerSeries.C e * PowerSeries.X ^ c) := by
            intro i hi
            rw [PowerSeries.coeff_C_mul_X_pow]
            split_ifs with ic
            · rw [ic, heg, PowerSeries.coeff_mk]
            · exact zero i (by omega)
          have mono : Agree c (PowerSeries.C e * PowerSeries.X ^ c * S')
              (PowerSeries.C e * PowerSeries.X ^ c) := by
            intro i hi
            rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
              PowerSeries.coeff_C_mul_X_pow]
            by_cases ic : i = c
            · rw [ite_eq_left (by omega), ite_eq_left ic, show i - c = 0 by omega,
                PowerSeries.coeff_zero_eq_constantCoeff_apply, S0', mul_one]
            · rw [ite_eq_right (by omega), ite_eq_right ic, mul_zero]
          refine ⟨PowerSeries.C e * PowerSeries.X ^ c, fun i hi => ?_, fun i _ => ?_⟩
          · rw [(egA.mul (g := S') (g' := S') (fun _ _ => rfl)) i hi, mono i hi]
          · rw [PowerSeries.coeff_C_mul_X_pow]
            split_ifs
            exacts [de, dh_zero ℓ]
        · have item : IsPositiveItem (wordX G) (wordY G) (k + 1) (x + c) := by
            refine ⟨by omega, more, ?_, cuts.2.2.2.2, fun i i1 i2 => ?_⟩
            · rw [Nat.add_sub_cancel]
              exact cutk.2
            have pos : 0 < wordHeight (wordX G) (wordY G) i := cw.height_pos i (by omega)
            have ne : heightB G i ≠ 1 := fun e => last i (by omega) i2 ⟨by omega, e⟩
            change heightB G i ≠ 1 at ne
            change 1 < heightB G i
            change 0 < heightB G i at pos
            omega
          obtain ⟨E₃, hE₃⟩ := exists_itemOf h.right item (h.span_right.symm ▸ xN)
          set l' := x + c - (k + 1) with hl'
          have lc : l' < c := by omega
          set T' := uS hE₃.connected with hT'
          set mu := chi hE₃.connected with hmu
          have dmu : dh ℓ mu = 0 := by
            rw [hmu, dh_chi hE₃.connected (show span E₃ ≤ (ℓ : ℕ) by
              change span E₃ ≤ c
              rw [hE₃.span_eq]; omega),
              ite_eq_right (show (ℓ : ℕ) ≠ span E₃ by
                change c ≠ span E₃
                rw [hE₃.span_eq]; omega)]
          have egA : Agree c eg (PowerSeries.X ^ s * (PowerSeries.C (-mu⁻¹) * (T' * S'⁻¹))) := by
            intro i hi
            rw [PowerSeries.coeff_X_pow_mul']
            split_ifs with si
            · have := item_column hE₃ h.right h.span_right (j := i - s) (by omega)
              rw [show k + 1 + (i - s) = x + i by omega,
                show k + 1 + l' = x + c by omega] at this
              rw [heg, PowerSeries.coeff_mk, this, PowerSeries.coeff_C_mul]
              rfl
            · exact zero i (by omega)
          have cancel : PowerSeries.X ^ s * (PowerSeries.C (-mu⁻¹) * (T' * S'⁻¹)) * S'
              = PowerSeries.C (-mu⁻¹) * (PowerSeries.X ^ s * T') := by
            rw [mul_assoc, mul_assoc (PowerSeries.C (-mu⁻¹)), mul_assoc T', Sinv', mul_one]
            ring
          refine ⟨PowerSeries.C (-mu⁻¹) * (PowerSeries.X ^ s * T'), fun i hi => ?_,
            fun i _ => ?_⟩
          · rw [(egA.mul (g := S') (g' := S') (fun _ _ => rfl)) i hi, cancel]
          have dinv : dh ℓ (-mu⁻¹) = 0 := by
            have := dh_quot ℓ (x := 1) (y := mu) (chi_ne_zero _)
            rw [one_div, dh_one, dmu] at this
            rw [dh_neg, this]
            simp
          have dT : dh ℓ (coeff i (PowerSeries.X ^ s * T')) = 0 := by
            rw [PowerSeries.coeff_X_pow_mul']
            split_ifs
            · exact freeT hE₃.connected (by rw [hE₃.span_eq]; omega) _
            · exact dh_zero ℓ
          rw [PowerSeries.coeff_C_mul, dh_mul, dinv, dT, zero_mul, mul_zero, add_zero]
      obtain ⟨Q, QA, dQ⟩ := free
      refine ⟨1, Or.inl rfl, fun i hi => ?_⟩
      have De : Agree n D (eg - dS ℓ S' * S'⁻¹) := by
        intro i hi
        rw [map_sub (coeff i) eg, ← initG i hi]
        rcases Nat.eq_zero_or_pos i with rfl | n0
        · have z : ent (cM h.right h.span_right) 0 (N - c) = 0 := ent_cM_row_zero _ _ _
          rw [D0, zero 0 (by omega), z, sub_zero]
        · rw [Dk i n0 hi, heg, PowerSeries.coeff_mk]
      have e : (eg - dS ℓ S' * S'⁻¹) * S' = eg * S' - dS ℓ S' := by
        rw [sub_mul, mul_assoc (dS ℓ S'), Sinv', mul_one]
      have val : coeff i (D * S') = coeff i Q - coeff i (dS ℓ S') := by
        rw [(De.mul (g := S') (g' := S') (fun _ _ => rfl)) i hi, e, map_sub, QA i (hi.trans nc)]
      rw [one_mul, val, dh_sub, dQ i (hi.trans nc), (affine h.right cutG Gc i (hi.trans nG)).2,
        sub_zero]
  obtain ⟨mu, two, right⟩ := second
  have vanish := eliminate ℓ S0 S0' dchi two left right
  intro k k1 kc
  have Z := vanish k kc
  have e1 : coeff k D = ent (cM h.left h.span_left) (x + k) (N - (x + c))
      - ent (cM h.left h.span_left) k (N - c) := by
    rw [hD, map_add, map_sub, PowerSeries.coeff_C, ite_eq_right (by omega), add_zero, hef,
      PowerSeries.coeff_mk, ← initF k kc]
  exact ⟨sub_eq_zero.1 (e1 ▸ Z), sub_eq_zero.1 (Dk k k1 kc ▸ Z)⟩

/-- **`eq:active-column` through order `n ≤ c`** (`subsec:active-column`): at a free active
corner `(x, x + c)`, when on each word the initial pieces meeting `1, …, n` end by `c` (a cut at
some `d` with `n ≤ d ≤ c`), the column `x + c` of each word on the rows `x + j`, `1 ≤ j ≤ n`, is
its initial column `c`.  `blank` is the vanishing of the strict entries of reach below `c` across
the two separations, and `period` the equality of the differences at `(x + j, x + c)` and
`(j, c)`. -/
theorem active_column_through {h : Coequal F G N} (C : FreeCorner h m c p x)
    (blank : ∀ u T, 0 < T → T < c → u + T ≤ N → (x ≤ u + T ∧ u < x) ∨ (x + c < u + T ∧ u ≤ x + c) →
      ent h.xM u (N - (u + T)) = 0)
    {n : ℕ} (nc : n ≤ c) (cutF : ∃ d, n ≤ d ∧ d ≤ c ∧ IsCut F d)
    (cutG : ∃ d, n ≤ d ∧ d ≤ c ∧ IsCut G d)
    (period : ∀ j, 1 ≤ j → j ≤ n → ent h.xM (x + j) (N - (x + c)) = ent h.xM j (N - c)) :
    ∀ j, 1 ≤ j → j ≤ n →
      ent (cM h.left h.span_left) (x + j) (N - (x + c)) = ent (cM h.left h.span_left) j (N - c) ∧
      ent (cM h.right h.span_right) (x + j) (N - (x + c))
        = ent (cM h.right h.span_right) j (N - c) := by
  have cuts := C.cuts blank
  rcases C.owner with own | own
  · exact active_column_of_owner C cuts nc cutF cutG period own
  · intro j j1 jn
    have := active_column_of_owner C.swap (h := h.swap)
      ⟨cuts.2.2.1, cuts.2.2.2, cuts.1, cuts.2.1⟩ nc cutG cutF
      (fun j j1 jn => by rw [h.ent_swap, h.ent_swap, period j j1 jn]) own j j1 jn
    exact this.symm

/-- **`eq:active-column`** (`subsec:active-column`): at a free active corner `(x, x + c)`, when
both initial fragments have a cut after `c`, the column `x + c` of each word on the rows `x + j`,
`1 ≤ j ≤ c`, is its initial column `c`. -/
theorem active_column {h : Coequal F G N} (C : FreeCorner h m c p x)
    (blank : ∀ u T, 0 < T → T < c → u + T ≤ N → (x ≤ u + T ∧ u < x) ∨ (x + c < u + T ∧ u ≤ x + c) →
      ent h.xM u (N - (u + T)) = 0)
    (cutF : IsCut F c) (cutG : IsCut G c)
    (period : ∀ j, 1 ≤ j → j ≤ c → ent h.xM (x + j) (N - (x + c)) = ent h.xM j (N - c)) :
    ∀ j, 1 ≤ j → j ≤ c →
      ent (cM h.left h.span_left) (x + j) (N - (x + c)) = ent (cM h.left h.span_left) j (N - c) ∧
      ent (cM h.right h.span_right) (x + j) (N - (x + c))
        = ent (cM h.right h.span_right) j (N - c) :=
  active_column_through C blank le_rfl ⟨c, le_rfl, le_rfl, cutF⟩ ⟨c, le_rfl, le_rfl, cutG⟩ period

end Coequal

end SkewExistenceAyb
