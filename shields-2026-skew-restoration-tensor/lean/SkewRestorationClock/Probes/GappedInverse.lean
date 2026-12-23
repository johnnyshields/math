/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/GappedInverse.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsCoarseGeneral

/-!
# Coarse letters of a gapped inverse

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`).

For a set of positions `Yp` containing `1`, the *gapped inverse* `gapU Yp` of the heat series is the
sequence `U_0 = 1`, `U_k = -∑_{j<k} h_{k-j} U_j` for `k` in `Yp` and `U_k = 0` for `k` outside `Yp`
(a signal of a strip whose two words agree away from the gaps).  Each `U_k` is a polynomial in the
letters with leading term `-h_k`.  If every gap is off the residue class `1` modulo `p`, the ring map
`h_i ↦ U_{p i + 1} / U_1` is injective (`exists_gapped_injective`), by a left inverse on the
localization at `h_1`.  Hence the coarse square of every profile at these letters has a padded
inverse, as for the row strip of `exists_paddedInverse_ratio`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  PowerSeries MvPolynomial

section Gapped

variable (Yp : ℕ → Prop) [DecidablePred Yp]

/-- **The gapped inverse** of the heat series, as polynomials in the letters. -/
noncomputable def gapU : ℕ → Lambda
  | k => if k = 0 then 1 else if Yp k then -(∑ j : Fin k, hPos (k - j) * gapU j) else 0
termination_by k => k
decreasing_by exact j.2

theorem gapU_zero : gapU Yp 0 = 1 := by rw [gapU]; simp

theorem gapU_of_gap {k : ℕ} (hk : 0 < k) (h : ¬ Yp k) : gapU Yp k = 0 := by
  rw [gapU]; simp [Nat.pos_iff_ne_zero.1 hk, h]

theorem gapU_of_mem {k : ℕ} (hk : 0 < k) (h : Yp k) :
    gapU Yp k = -(∑ j : Fin k, hPos (k - j) * gapU Yp j) := by
  rw [gapU]; simp [Nat.pos_iff_ne_zero.1 hk, h]

theorem gapU_one (h1 : Yp 1) : gapU Yp 1 = -X ⟨1, one_pos⟩ := by
  rw [gapU_of_mem Yp one_pos h1]
  simp [hPos, gapU_zero]

end Gapped

section Back

variable (p : ℕ) (Yp : ℕ → Prop) [DecidablePred Yp]

/-- The prescribed values `u_0 = 1`, `u_k = -h_k` for `k ≡ 1 (mod p)`, `u_k = 0` otherwise. -/
noncomputable def gapPrescribed (k : ℕ) : Lambda :=
  if k = 0 then 1 else if k % p = 1 then -hPos k else 0

/-- The letters whose gapped inverse is the prescribed sequence. -/
noncomputable def gapLetter : ℕ → Lambda
  | k => if k = 0 then 1 else
    -(∑ j : Fin k, gapLetter (k - ((j : ℕ) + 1)) * gapPrescribed p ((j : ℕ) + 1))
termination_by k => k
decreasing_by
  have := j.2
  omega

theorem gapLetter_zero : gapLetter p 0 = 1 := by rw [gapLetter]; simp

theorem gapLetter_succ (k : ℕ) (hk : 0 < k) :
    gapLetter p k = -(∑ j ∈ Finset.range k, gapLetter p (k - (j + 1)) * gapPrescribed p (j + 1)) := by
  rw [gapLetter]
  simp only [Nat.pos_iff_ne_zero.1 hk, if_false]
  rw [Fin.sum_univ_eq_sum_range (fun j => gapLetter p (k - (j + 1)) * gapPrescribed p (j + 1)) k]

/-- The substitution `h_k ↦ gapLetter k`. -/
noncomputable def gapBack : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (algebraMap ℚ Lambda) (fun k : ℕ+ => gapLetter p k)

theorem gapBack_hPos (k : ℕ) : gapBack p (hPos k) = gapLetter p k := by
  unfold hPos
  split_ifs with h
  · exact (MvPolynomial.eval₂Hom_X' _ _ _).trans rfl
  · have : k = 0 := by omega
    subst this; rw [map_one, gapLetter_zero]

/-- The identity behind the left inverse: the shifted convolution of the letters with the
prescribed sequence is `-u_k`. -/
theorem gapLetter_conv (k : ℕ) (hk : 0 < k) :
    (∑ j ∈ Finset.range k, gapLetter p (k - j) * gapPrescribed p j) = - gapPrescribed p k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have h0 : gapPrescribed p 0 = 1 := by simp [gapPrescribed]
  have hl := gapLetter_succ p (k' + 1) hk
  rw [Finset.sum_range_succ] at hl
  have h2 : k' + 1 - (k' + 1) = 0 := Nat.sub_self _
  rw [h2, gapLetter_zero, one_mul] at hl
  rw [h0, mul_one]
  linear_combination hl

/-- The substitution sends the gapped inverse to the prescribed sequence. -/
theorem gapBack_gapU (hp : 1 < p) (Yp : ℕ → Prop) [DecidablePred Yp]
    (hgap : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) :
    ∀ k, gapBack p (gapU Yp k) = gapPrescribed p k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [gapU_zero, map_one]; simp [gapPrescribed]
    · by_cases hY : Yp k
      · rw [gapU_of_mem Yp hk hY, map_neg, map_sum]
        have : ∀ j : Fin k, gapBack p (hPos (k - (j : ℕ)) * gapU Yp j) =
            gapLetter p (k - (j : ℕ)) * gapPrescribed p j := by
          intro j; rw [map_mul, gapBack_hPos, ih j j.2]
        simp_rw [this]
        rw [Fin.sum_univ_eq_sum_range (fun j => gapLetter p (k - j) * gapPrescribed p j) k,
          gapLetter_conv p k hk, neg_neg]
      · rw [gapU_of_gap Yp hk hY, map_zero]
        have := hgap k hk hY
        simp [gapPrescribed, Nat.pos_iff_ne_zero.1 hk, this]

end Back

section Loc

variable (p : ℕ) (hp : 1 < p) (Yp : ℕ → Prop) [DecidablePred Yp]

/-- `Λ → Λ[1/h_1]`, `h_i ↦ U_{p i + 1} / U_1` with `U_1 = -h_1`. -/
noncomputable def gapPhiA : Lambda →+* Localization.Away (coarseT 1 one_pos) :=
  MvPolynomial.eval₂Hom
    ((algebraMap Lambda (Localization.Away (coarseT 1 one_pos))).comp (algebraMap ℚ Lambda))
    (fun k : ℕ+ => algebraMap Lambda (Localization.Away (coarseT 1 one_pos))
        (-gapU Yp (p * k + 1)) * IsLocalization.Away.invSelf (coarseT 1 one_pos))

theorem gapBack_T (hp : 1 < p) : gapBack p (coarseT 1 one_pos) = coarseT 1 one_pos := by
  have h : coarseT 1 one_pos = hPos 1 := by simp [coarseT, hPos]
  rw [h, gapBack_hPos, gapLetter_succ p 1 one_pos]
  simp [gapPrescribed, gapLetter_zero, Nat.mod_eq_of_lt hp]

/-- The substitution `gapBack` on the localization. -/
noncomputable def gapBackA : Localization.Away (coarseT 1 one_pos) →+*
    Localization.Away (coarseT 1 one_pos) :=
  IsLocalization.Away.lift (coarseT 1 one_pos)
    (g := (algebraMap Lambda (Localization.Away (coarseT 1 one_pos))).comp (gapBack p))
    (by simp only [RingHom.comp_apply, gapBack_T p hp]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem gapBackA_alg (x : Lambda) :
    gapBackA p hp (algebraMap Lambda (Localization.Away (coarseT 1 one_pos)) x) =
      algebraMap Lambda (Localization.Away (coarseT 1 one_pos)) (gapBack p x) := by
  unfold gapBackA
  rw [IsLocalization.Away.lift_eq]; rfl

theorem gapBackA_invSelf :
    gapBackA p hp (IsLocalization.Away.invSelf (coarseT 1 one_pos)) =
      IsLocalization.Away.invSelf (coarseT 1 one_pos) := by
  have h1 : gapBackA p hp (algebraMap Lambda (Localization.Away (coarseT 1 one_pos))
      (coarseT 1 one_pos) * IsLocalization.Away.invSelf (coarseT 1 one_pos)) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, gapBackA_alg, gapBack_T p hp] at h1
  have h2 : algebraMap Lambda (Localization.Away (coarseT 1 one_pos)) (coarseT 1 one_pos) *
      IsLocalization.Away.invSelf (coarseT 1 one_pos) = 1 := IsLocalization.Away.mul_invSelf _
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coarseT 1 one_pos))
    (coarseT 1 one_pos)
  exact hu.mul_left_cancel (h1.trans h2.symm)

theorem gapBackA_comp_phiA (hgap : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) :
    (gapBackA p hp).comp (gapPhiA p Yp) = coarsePhiA p 1 (by omega) one_pos := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · simp only [RingHom.comp_apply, gapPhiA, coarsePhiA, MvPolynomial.eval₂Hom_C]
    rw [show algebraMap ℚ Lambda r = MvPolynomial.C r from rfl, gapBackA_alg]
    simp [gapBack]

  · simp only [RingHom.comp_apply, gapPhiA, coarsePhiA, MvPolynomial.eval₂Hom_X', map_mul]
    rw [gapBackA_alg, gapBackA_invSelf, map_neg, gapBack_gapU p hp Yp hgap]
    have hk : (p * (k : ℕ) + 1) % p = 1 := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hp
    have hk0 : p * (k : ℕ) + 1 ≠ 0 := by omega
    simp only [gapPrescribed, hk0, hk, if_false, if_true, neg_neg]
    rfl

theorem gapPhiA_injective (hp : 1 < p) (hgap : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) :
    Function.Injective (gapPhiA p Yp) := by
  have h : Function.Injective ((gapBackA p hp) ∘ (gapPhiA p Yp)) := by
    have := coarsePhiA_injective p 1 (by omega) one_pos
    rw [← gapBackA_comp_phiA p hp Yp hgap] at this
    exact this
  exact Function.Injective.of_comp h

set_option maxHeartbeats 800000 in
/-- **The coarse letters of a gapped inverse**: an injective ring map with
`h_i ↦ U_{i p + 1} / U_1`. -/
theorem exists_gapped_injective (hp : 1 < p) (hgap : ∀ k, 0 < k → ¬ Yp k → k % p ≠ 1) (h1 : Yp 1) :
    ∃ φ : Lambda →+* LambdaField, Function.Injective φ ∧
      ∀ i : ℕ, φ (hPos i) = algebraMap Lambda LambdaField (gapU Yp (i * p + 1)) /
        algebraMap Lambda LambdaField (gapU Yp 1) := by
  have hT0 : coarseT 1 one_pos ≠ 0 := coarseT_ne_zero 1 one_pos
  have hle : Submonoid.powers (coarseT 1 one_pos) ≤ nonZeroDivisors Lambda :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hT0
  have hinj : Function.Injective (IsLocalization.lift (M := Submonoid.powers (coarseT 1 one_pos))
      (S := Localization.Away (coarseT 1 one_pos)) (g := algebraMap Lambda LambdaField)
      (coarse_unit 1 one_pos)) := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [(IsLocalization.injective (Localization.Away (coarseT 1 one_pos)) hle).eq_iff,
      (IsFractionRing.injective Lambda LambdaField).eq_iff]
  refine ⟨(IsLocalization.lift (M := Submonoid.powers (coarseT 1 one_pos))
      (S := Localization.Away (coarseT 1 one_pos)) (g := algebraMap Lambda LambdaField)
      (coarse_unit 1 one_pos)).comp (gapPhiA p Yp), hinj.comp (gapPhiA_injective p Yp hp hgap), ?_⟩
  have hTne : algebraMap Lambda LambdaField (coarseT 1 one_pos) ≠ 0 := by
    intro h
    exact hT0 ((IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm))
  have hg1 : gapU Yp 1 = -coarseT 1 one_pos := gapU_one Yp h1
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hPos_zero, map_one, zero_mul, zero_add, hg1, map_neg, div_neg_eq_neg_div, ← neg_div,
      neg_neg, div_self hTne]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ+, (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have hX : hPos i = MvPolynomial.X k := by
      unfold hPos; rw [dif_pos hi]; subst hk; rfl
    rw [hX]
    simp only [RingHom.comp_apply, gapPhiA, MvPolynomial.eval₂Hom_X', map_mul]
    rw [IsLocalization.lift_eq]
    have h2 : algebraMap Lambda LambdaField (coarseT 1 one_pos) *
        (IsLocalization.lift (M := Submonoid.powers (coarseT 1 one_pos))
          (S := Localization.Away (coarseT 1 one_pos)) (g := algebraMap Lambda LambdaField)
          (coarse_unit 1 one_pos)) (IsLocalization.Away.invSelf (coarseT 1 one_pos)) = 1 := by
      rw [← IsLocalization.lift_eq (M := Submonoid.powers (coarseT 1 one_pos))
        (S := Localization.Away (coarseT 1 one_pos)) (coarse_unit 1 one_pos), ← map_mul,
        IsLocalization.Away.mul_invSelf, map_one]
    rw [eq_inv_of_mul_eq_one_right h2, hg1, map_neg, map_neg, div_neg_eq_neg_div, ← hk, mul_comm (k : ℕ) p,
      div_eq_mul_inv]
    simp [map_neg, neg_mul]

end Loc

end SkewRestorationClock.Probes
