/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/RationalGapped.lean (dependency closure of the cell admission)
import SkewRestorationClock.Probes.GappedInverse

/-!
# Coarse letters of a rational gapped inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

For a width-two strip the signal `U` of the composite is the solution of a gapped system whose equations
`∑_{j ≤ i} h_{i-j} U_j = 0` (for `i` in a set `Xp`) pivot on `U_k` (for `k` in `Yp`) at the index `k` when
`k ∈ Xp` and at `k + 1` otherwise, with coefficient `h_0 = 1` or `h_1`.  `ratU` is the solution in
`Λ[1/(h_1 h_2)]`.  Under the shape conditions of `exists_rational_injective` (`k ≡ s (mod p)` in `Yp`,
`s + e = 2`), the ring map `h_i ↦ U_{p i + s} / U_s` is injective: a substitution `h_k ↦ rlet k` into `Λ[1/h_2]`
sends `U_{p i + s}` to `-h_{p i + 2}` and the ratio to the coarse letter `h_{p i + 2} / h_2`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  PowerSeries MvPolynomial

section Rat

variable (Yp Xp : ℕ → Prop) [DecidablePred Yp] [DecidablePred Xp]

/-- The localizing element `h_1 h_2`. -/
noncomputable abbrev T12 : Lambda := hPos 1 * hPos 2

/-- The ring `Λ[1/(h_1 h_2)]`. -/
abbrev A12 : Type := Localization.Away T12

/-- The letter `h_n` in `Λ[1/(h_1 h_2)]`. -/
noncomputable def aL (n : ℕ) : A12 := algebraMap Lambda A12 (hPos n)

/-- The inverse of `h_1` in `Λ[1/(h_1 h_2)]`. -/
noncomputable def inv1 : A12 := aL 2 * IsLocalization.Away.invSelf T12

theorem aL_zero : aL 0 = 1 := by simp [aL, hPos_zero]

theorem aL_one_mul_inv1 : aL 1 * inv1 = 1 := by
  unfold inv1
  have : aL 1 * (aL 2 * IsLocalization.Away.invSelf T12) =
      algebraMap Lambda A12 T12 * IsLocalization.Away.invSelf T12 := by
    simp only [aL, T12, map_mul]; ring
  rw [this, IsLocalization.Away.mul_invSelf]

theorem aL_two_isUnit : IsUnit (aL 2) := by
  refine isUnit_iff_exists_inv.2 ⟨aL 1 * IsLocalization.Away.invSelf T12, ?_⟩
  have : aL 2 * (aL 1 * IsLocalization.Away.invSelf T12) =
      algebraMap Lambda A12 T12 * IsLocalization.Away.invSelf T12 := by
    simp only [aL, T12, map_mul]; ring
  rw [this, IsLocalization.Away.mul_invSelf]

theorem inv1_isUnit : IsUnit inv1 := isUnit_iff_exists_inv.2 ⟨aL 1, by rw [mul_comm]; exact aL_one_mul_inv1⟩

/-- **The rational gapped inverse.** -/
noncomputable def ratU : ℕ → A12
  | k => if k = 0 then 1 else if Yp k then
    -(∑ j : Fin k, aL ((if Xp k then k else k + 1) - j) * ratU j) * (if Xp k then 1 else inv1)
    else 0
termination_by k => k
decreasing_by exact j.2

theorem ratU_zero : ratU Yp Xp 0 = 1 := by rw [ratU]; simp

theorem ratU_of_gap {k : ℕ} (hk : 0 < k) (h : ¬ Yp k) : ratU Yp Xp k = 0 := by
  rw [ratU]; simp [Nat.pos_iff_ne_zero.1 hk, h]

theorem ratU_of_mem_X {k : ℕ} (hk : 0 < k) (h : Yp k) (hx : Xp k) :
    ratU Yp Xp k = -(∑ j ∈ Finset.range k, aL (k - j) * ratU Yp Xp j) := by
  rw [ratU]
  simp only [Nat.pos_iff_ne_zero.1 hk, h, hx, ite_true, ite_false, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun j => aL (k - j) * ratU Yp Xp j) k]

theorem ratU_of_mem_notX {k : ℕ} (hk : 0 < k) (h : Yp k) (hx : ¬ Xp k) :
    ratU Yp Xp k = -(∑ j ∈ Finset.range k, aL (k + 1 - j) * ratU Yp Xp j) * inv1 := by
  rw [ratU]
  simp only [Nat.pos_iff_ne_zero.1 hk, h, hx, ite_true, ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun j => aL (k + 1 - j) * ratU Yp Xp j) k]

/-- **The equation at an index of `Xp`.** -/
theorem ratU_eq (hb : ∀ i, 1 ≤ i → Xp i →
      Yp i ∨ (¬ Yp i ∧ 2 ≤ i ∧ Yp (i - 1) ∧ ¬ Xp (i - 1)))
    {i : ℕ} (hi : 1 ≤ i) (hx : Xp i) :
    ∑ j ∈ Finset.range (i + 1), aL (i - j) * ratU Yp Xp j = 0 := by
  rcases hb i hi hx with hY | ⟨hnY, h2, hYk, hXk⟩
  · rw [Finset.sum_range_succ, Nat.sub_self, aL_zero, one_mul, ratU_of_mem_X Yp Xp hi hY hx]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hYk hXk
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ratU_of_gap Yp Xp hi hnY,
      ratU_of_mem_notX Yp Xp (by omega) hYk hXk]
    have h1 : k + 1 - k = 1 := by omega
    rw [h1]
    have := aL_one_mul_inv1
    linear_combination (-(∑ j ∈ Finset.range k, aL (k + 1 - j) * ratU Yp Xp j)) * this

end Rat

section Back2

/-- The ring `Λ[1/h_2]`. -/
abbrev A2 : Type := Localization.Away (coarseT 2 two_pos)

theorem hPos_two : hPos 2 = coarseT 2 two_pos := by simp [hPos, coarseT]

/-- The prescribed values `u_0 = 1`, `u_k = -h_{k+e}` for `k ∈ Yp`, `k ≡ s (mod p)`, and `0` otherwise. -/
noncomputable def uu (p s e : ℕ) (Yp : ℕ → Prop) [DecidablePred Yp] (k : ℕ) : A2 :=
  if k = 0 then 1 else if Yp k ∧ k % p = s then -(algebraMap Lambda A2 (hPos (k + e))) else 0

/-- The letters of the substitution, solving the equations of `Xp` for the prescribed values. -/
noncomputable def rlet (p s e : ℕ) (Yp Xp : ℕ → Prop) [DecidablePred Yp] [DecidablePred Xp] :
    ℕ → A2
  | k => if k = 0 then 1 else if Xp k then
      -(∑ j : Fin k, rlet p s e Yp Xp (k - ((j : ℕ) + 1)) * uu p s e Yp ((j : ℕ) + 1))
    else if k = 1 then algebraMap Lambda A2 (hPos 2) else 0
termination_by k => k
decreasing_by
  have := j.2
  omega

variable (p s e : ℕ) (Yp Xp : ℕ → Prop) [DecidablePred Yp] [DecidablePred Xp]

theorem rlet_zero : rlet p s e Yp Xp 0 = 1 := by rw [rlet]; simp

theorem rlet_of_X {k : ℕ} (hk : 0 < k) (hx : Xp k) :
    rlet p s e Yp Xp k =
      -(∑ j ∈ Finset.range k, rlet p s e Yp Xp (k - (j + 1)) * uu p s e Yp (j + 1)) := by
  rw [rlet]
  simp only [Nat.pos_iff_ne_zero.1 hk, hx, ite_true, ite_false]
  rw [Fin.sum_univ_eq_sum_range (fun j => rlet p s e Yp Xp (k - (j + 1)) * uu p s e Yp (j + 1)) k]

theorem rlet_one (hx : ¬ Xp 1) : rlet p s e Yp Xp 1 = algebraMap Lambda A2 (hPos 2) := by
  rw [rlet]; simp [hx]

/-- The substitution `h_k ↦ rlet k`. -/
noncomputable def rletHom : Lambda →+* A2 :=
  MvPolynomial.eval₂Hom ((algebraMap Lambda A2).comp (algebraMap ℚ Lambda))
    (fun k : ℕ+ => rlet p s e Yp Xp k)

theorem rletHom_hPos (k : ℕ) : rletHom p s e Yp Xp (hPos k) = rlet p s e Yp Xp k := by
  unfold hPos
  split_ifs with h
  · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans rfl
  · have : k = 0 := by omega
    subst this; rw [map_one, rlet_zero]

/-- The equation of the prescribed values at an index of `Xp`. -/
theorem rlet_conv {i : ℕ} (hi : 0 < i) (hx : Xp i) :
    ∑ j ∈ Finset.range (i + 1), rlet p s e Yp Xp (i - j) * uu p s e Yp j = 0 := by
  rw [Finset.sum_range_succ', Nat.sub_zero, rlet_of_X p s e Yp Xp hi hx]
  have : uu p s e Yp 0 = 1 := by simp [uu]
  rw [this]
  have h2 : ∀ j ∈ Finset.range i, rlet p s e Yp Xp (i - (j + 1)) * uu p s e Yp (j + 1) =
      rlet p s e Yp Xp (i - (j + 1)) * uu p s e Yp (j + 1) := fun _ _ => rfl
  simp only [mul_one]
  ring

theorem rletHom_T12_isUnit (hp : 2 < p) (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2)) :
    IsUnit (rletHom p s e Yp Xp T12) := by
  have h2u : IsUnit (algebraMap Lambda A2 (hPos 2)) := by
    rw [hPos_two]; exact IsLocalization.Away.algebraMap_isUnit _
  have r1 := rlet_one p s e Yp Xp hX1
  have r2 : rlet p s e Yp Xp 2 = -(rlet p s e Yp Xp 1 * uu p s e Yp 1 +
      rlet p s e Yp Xp 0 * uu p s e Yp 2) := by
    rw [rlet_of_X p s e Yp Xp (by norm_num) hX2]
    simp [Finset.sum_range_succ]
  unfold T12
  rw [map_mul, rletHom_hPos, rletHom_hPos, r1, r2, rlet_zero, r1]
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : ℕ) % p = 2 := Nat.mod_eq_of_lt (by omega)
  rcases hcase with ⟨rfl, rfl, hY1, hY2⟩ | ⟨rfl, rfl, hY1, hY2⟩
  · have u1 : uu p 1 1 Yp 1 = -(algebraMap Lambda A2 (hPos 2)) := by simp [uu, hY1, h1]
    have u2 : uu p 1 1 Yp 2 = 0 := by simp [uu, hY2]
    rw [u1, u2]
    have : algebraMap Lambda A2 (hPos 2) * -(algebraMap Lambda A2 (hPos 2) *
        -algebraMap Lambda A2 (hPos 2) + 1 * 0) =
        algebraMap Lambda A2 (hPos 2) * (algebraMap Lambda A2 (hPos 2) *
          algebraMap Lambda A2 (hPos 2)) := by ring
    rw [this]; exact h2u.mul (h2u.mul h2u)
  · have u1 : uu p 2 0 Yp 1 = 0 := by simp [uu, hY1]
    have u2 : uu p 2 0 Yp 2 = -(algebraMap Lambda A2 (hPos 2)) := by simp [uu, hY2, h2]
    rw [u1, u2]
    have : algebraMap Lambda A2 (hPos 2) * -(algebraMap Lambda A2 (hPos 2) * 0 +
        1 * -algebraMap Lambda A2 (hPos 2)) =
        algebraMap Lambda A2 (hPos 2) * algebraMap Lambda A2 (hPos 2) := by ring
    rw [this]; exact h2u.mul h2u

/-- The substitution on `Λ[1/(h_1 h_2)]`. -/
noncomputable def rletHat (hT : IsUnit (rletHom p s e Yp Xp T12)) : A12 →+* A2 :=
  IsLocalization.Away.lift T12 (g := rletHom p s e Yp Xp) hT

theorem rletHat_aL (hT : IsUnit (rletHom p s e Yp Xp T12)) (n : ℕ) :
    rletHat p s e Yp Xp hT (aL n) = rlet p s e Yp Xp n := by
  unfold rletHat aL
  rw [IsLocalization.Away.lift_eq, rletHom_hPos]

theorem rletHat_inv1 (hT : IsUnit (rletHom p s e Yp Xp T12)) :
    rlet p s e Yp Xp 1 * rletHat p s e Yp Xp hT inv1 = 1 := by
  have := congrArg (rletHat p s e Yp Xp hT) (aL_one_mul_inv1)
  rwa [map_mul, rletHat_aL, map_one] at this

/-- **The substitution sends `U_k` to the prescribed value.** -/
theorem rletHat_ratU (hT : IsUnit (rletHom p s e Yp Xp T12))
    (ha : ∀ k, 1 ≤ k → Yp k → ¬ Xp k → Xp (k + 1) ∧ ¬ Yp (k + 1)) :
    ∀ k, rletHat p s e Yp Xp hT (ratU Yp Xp k) = uu p s e Yp k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ratU_zero, map_one]; simp [uu]
    · by_cases hY : Yp k
      · by_cases hX : Xp k
        · rw [ratU_of_mem_X Yp Xp hk hY hX, map_neg, map_sum]
          have : ∀ j ∈ Finset.range k, rletHat p s e Yp Xp hT (aL (k - j) * ratU Yp Xp j) =
              rlet p s e Yp Xp (k - j) * uu p s e Yp j := by
            intro j hj
            rw [map_mul, rletHat_aL, ih j (Finset.mem_range.1 hj)]
          rw [Finset.sum_congr rfl this]
          have hc := rlet_conv p s e Yp Xp hk hX
          rw [Finset.sum_range_succ, Nat.sub_self, rlet_zero, one_mul] at hc
          linear_combination (-1 : A2) * hc
        · obtain ⟨hX1, hY1⟩ := ha k hk hY hX
          rw [ratU_of_mem_notX Yp Xp hk hY hX, map_mul, map_neg, map_sum]
          have : ∀ j ∈ Finset.range k, rletHat p s e Yp Xp hT (aL (k + 1 - j) * ratU Yp Xp j) =
              rlet p s e Yp Xp (k + 1 - j) * uu p s e Yp j := by
            intro j hj
            rw [map_mul, rletHat_aL, ih j (Finset.mem_range.1 hj)]
          rw [Finset.sum_congr rfl this]
          have hc := rlet_conv p s e Yp Xp (by omega : 0 < k + 1) hX1
          have u0 : uu p s e Yp (k + 1) = 0 := by
            simp [uu, hY1]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, u0, mul_zero, add_zero,
            show k + 1 - k = 1 by omega] at hc
          have hi := rletHat_inv1 p s e Yp Xp hT
          linear_combination (uu p s e Yp k) * hi + (rletHat p s e Yp Xp hT inv1) * (-hc)
      · rw [ratU_of_gap Yp Xp hk hY, map_zero]
        simp [uu, hY, Nat.pos_iff_ne_zero.1 hk]

theorem rletHat_alg (hT : IsUnit (rletHom p s e Yp Xp T12)) (x : Lambda) :
    rletHat p s e Yp Xp hT (algebraMap Lambda A12 x) = rletHom p s e Yp Xp x := by
  unfold rletHat
  rw [IsLocalization.Away.lift_eq]

theorem ratU_s_isUnit (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2)) :
    IsUnit (ratU Yp Xp s) := by
  rcases hcase with ⟨rfl, rfl, hY1, hY2⟩ | ⟨rfl, rfl, hY1, hY2⟩
  · rw [ratU_of_mem_notX Yp Xp one_pos hY1 hX1]
    simp only [Finset.sum_range_one, ratU_zero, mul_one]
    exact (aL_two_isUnit.neg).mul inv1_isUnit
  · rw [ratU_of_mem_X Yp Xp two_pos hY2 hX2]
    have h1 := ratU_of_gap Yp Xp one_pos hY1
    rw [show Finset.range 2 = Finset.range (1 + 1) from rfl, Finset.sum_range_succ,
      Finset.sum_range_one, ratU_zero, h1]
    simpa using aL_two_isUnit

/-- **The substitution takes the ratio of `U` to the coarse letters.** -/
theorem ratPhi_comp (hp : 2 < p) (hsp : s < p) (hse : s + e = 2) (hT : IsUnit (rletHom p s e Yp Xp T12))
    (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2))
    (hnon : ∀ i, Yp (p * i + s))
    (ha : ∀ k, 1 ≤ k → Yp k → ¬ Xp k → Xp (k + 1) ∧ ¬ Yp (k + 1)) :
    (rletHat p s e Yp Xp hT).comp (MvPolynomial.eval₂Hom
      ((algebraMap Lambda A12).comp (algebraMap ℚ Lambda))
      (fun k : ℕ+ => ratU Yp Xp (p * k + s) * Ring.inverse (ratU Yp Xp s))) =
      coarsePhiA p 2 (by omega) two_pos := by
  have hu := ratU_s_isUnit s e Yp Xp hX1 hX2 hcase
  have hs1 : s ≠ 0 := by rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  have hYs : Yp s := by rcases hcase with ⟨rfl, rfl, h, -⟩ | ⟨rfl, rfl, -, h⟩ <;> exact h
  have hus : uu p s e Yp s = -(algebraMap Lambda A2 (hPos 2)) := by
    have : s % p = s := Nat.mod_eq_of_lt hsp
    simp [uu, hs1, hYs, this, hse]
  have hinv : rletHat p s e Yp Xp hT (Ring.inverse (ratU Yp Xp s)) =
      -(IsLocalization.Away.invSelf (coarseT 2 two_pos)) := by
    have h1 := congrArg (rletHat p s e Yp Xp hT) (Ring.mul_inverse_cancel _ hu)
    rw [map_mul, rletHat_ratU p s e Yp Xp hT ha, hus, map_one] at h1
    have h2u : IsUnit (-(algebraMap Lambda A2 (hPos 2))) := by
      rw [hPos_two]; exact (IsLocalization.Away.algebraMap_isUnit _).neg
    refine h2u.mul_left_cancel ?_
    rw [h1, hPos_two, neg_mul_neg, IsLocalization.Away.mul_invSelf]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · simp only [RingHom.comp_apply, coarsePhiA, MvPolynomial.eval₂Hom_C]
    rw [show algebraMap ℚ Lambda r = MvPolynomial.C r from rfl, rletHat_alg]
    simp [rletHom]
  · simp only [RingHom.comp_apply, coarsePhiA, MvPolynomial.eval₂Hom_X', map_mul]
    rw [rletHat_ratU p s e Yp Xp hT ha, hinv]
    have hk : (p * (k : ℕ) + s) % p = s := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsp
    have hk0 : p * (k : ℕ) + s ≠ 0 := by have := k.pos; have := Nat.mul_pos (by omega : 0 < p) k.pos; omega
    have hkk : p * (k : ℕ) + s + e = p * (k : ℕ) + 2 := by omega
    simp only [uu, hk0, hnon, hk, and_self, if_false, if_true, hkk, neg_mul_neg]
    rfl

end Back2

section Final

/-- The substitution `h_i ↦ U_{p i + s} / U_s` into `Λ[1/(h_1 h_2)]`. -/
noncomputable def ratPhiA (p s : ℕ) (Yp Xp : ℕ → Prop) [DecidablePred Yp] [DecidablePred Xp] :
    Lambda →+* A12 :=
  MvPolynomial.eval₂Hom ((algebraMap Lambda A12).comp (algebraMap ℚ Lambda))
    (fun k : ℕ+ => ratU Yp Xp (p * k + s) * Ring.inverse (ratU Yp Xp s))

theorem T12_ne_zero : T12 ≠ 0 := by
  unfold T12 hPos
  simp only [dif_pos one_pos, dif_pos two_pos]
  exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

theorem T12_unit (y : Submonoid.powers T12) : IsUnit (algebraMap Lambda LambdaField y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [isUnit_iff_ne_zero]
  intro h
  have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
  rw [← hn] at this
  exact pow_ne_zero n T12_ne_zero this

/-- `Λ[1/(h_1 h_2)] → Frac Λ`. -/
noncomputable def lamLift : A12 →+* LambdaField :=
  IsLocalization.lift (M := Submonoid.powers T12) (S := A12) (g := algebraMap Lambda LambdaField)
    T12_unit

theorem lamLift_injective : Function.Injective lamLift := by
  have hle : Submonoid.powers T12 ≤ nonZeroDivisors Lambda :=
    powers_le_nonZeroDivisors_of_noZeroDivisors T12_ne_zero
  unfold lamLift
  rw [IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective A12 hle).eq_iff, (IsFractionRing.injective Lambda LambdaField).eq_iff]

theorem lamLift_aL (n : ℕ) : lamLift (aL n) = algebraMap Lambda LambdaField (hPos n) := by
  unfold lamLift aL
  exact IsLocalization.lift_eq _ _

/-- **The coarse letters of a rational gapped inverse**: an injective ring map with
`h_i ↦ U_{i p + s} / U_s`. -/
theorem exists_rational_injective (p s e : ℕ) (Yp Xp : ℕ → Prop) [DecidablePred Yp]
    [DecidablePred Xp] (hp : 2 < p) (hsp : s < p) (hse : s + e = 2) (hX1 : ¬ Xp 1) (hX2 : Xp 2)
    (hcase : (s = 1 ∧ e = 1 ∧ Yp 1 ∧ ¬ Yp 2) ∨ (s = 2 ∧ e = 0 ∧ ¬ Yp 1 ∧ Yp 2))
    (hnon : ∀ i, Yp (p * i + s))
    (ha : ∀ k, 1 ≤ k → Yp k → ¬ Xp k → Xp (k + 1) ∧ ¬ Yp (k + 1)) :
    ∃ φ : Lambda →+* LambdaField, Function.Injective φ ∧ ∀ i : ℕ,
      φ (hPos i) = lamLift (ratU Yp Xp (i * p + s)) * lamLift (Ring.inverse (ratU Yp Xp s)) := by
  have hT := rletHom_T12_isUnit p s e Yp Xp hp hX1 hX2 hcase
  have hu := ratU_s_isUnit s e Yp Xp hX1 hX2 hcase
  have hcomp := ratPhi_comp p s e Yp Xp hp hsp hse hT hX1 hX2 hcase hnon ha
  have hinj : Function.Injective (ratPhiA p s Yp Xp) := by
    have h : Function.Injective ((rletHat p s e Yp Xp hT) ∘ (ratPhiA p s Yp Xp)) := by
      have := coarsePhiA_injective p 2 (by omega) two_pos
      rw [← hcomp] at this
      exact this
    exact Function.Injective.of_comp h
  refine ⟨lamLift.comp (ratPhiA p s Yp Xp), lamLift_injective.comp hinj, ?_⟩
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hPos_zero, map_one, zero_mul, zero_add, ← map_mul,
      Ring.mul_inverse_cancel _ hu, map_one]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ+, (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have hX : hPos i = MvPolynomial.X k := by
      unfold hPos; rw [dif_pos hi]; subst hk; rfl
    rw [hX, RingHom.comp_apply]
    simp only [ratPhiA, MvPolynomial.eval₂Hom_X', map_mul]
    rw [← hk, mul_comm (k : ℕ) p]

end Final

end SkewRestorationClock.Probes
