/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointMidZero.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointMidData
import SkewRestorationClock.Domino.STestZero

/-!
# The `S` test data of `lem:joint-transfer` from the pulse zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`): the low pulses are `0 ≤ i ≤ min(p - 1, L + T)`.

`JointMid0` is `JointMid` with the identity `Aeq` and the lift independence `Rreg` also at the
pulse `i = 0` (`JointMid0.toJointMid` forgets it).  `jointMidRead0_of_ctx` supplies it from
`ThmPitch`: at the pulse zero the right side is `D₀ (Z_{·}(j)) + l0 Z_{·}(j)` for the variation `D₀`
of the positive part of `1/W` and the scalar `l0 = lamZero S₁ S₂` (`sTest_midpoint_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The `S` test of `lem:joint-transfer` with the pulses `0 ≤ i ≤ L + T`.** -/
structure JointMid0 (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
    (Rhs : ℤ → ℤ → LambdaField) : Prop where
  base : JointBase p q g D w h x T L U F
  Aper : ∀ (a : ℕ) (y : ℤ), A a (y + p) = A a y
  Alow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < T + a → A a y = 0
  Avan : ∀ a : ℕ, (U : ℤ) - T < a → ∀ y : ℤ, A a y = 0
  Asymm : ∀ (a : ℕ) (y z : ℤ), y + z ≡ (w : ℤ) + (T + a) [ZMOD p] → A a y = A a z
  Ahigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y → A a (y + D) = A a y
  Rper : ∀ i j, Rhs i (j + p) = Rhs i j
  Rreg : ∀ i j, 0 ≤ i → i ≤ L + T → ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ T ≡ (w : ℤ) [ZMOD g]) →
    ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ j + i - h - T ≡ 0 [ZMOD g]) → Rhs i (j + g) = Rhs i j
  Aeq : ∀ i j k : ℤ, 0 ≤ i → i ≤ L + T → i < p → i + j + k ≡ (w : ℤ) + h + T [ZMOD p] →
    ∑ a ∈ Finset.range (L + 1),
      (F a i * (A a j - A a k) + F a j * (A a i - A a k) - F a k * (A a i - A a j)) = Rhs i j

/-- The pulses `1 ≤ i` of a `JointMid0`. -/
theorem JointMid0.toJointMid {p q g D w h x : ℕ} {T : ℤ} {L U : ℕ} {F A : ℕ → ℤ → LambdaField}
    {Rhs : ℤ → ℤ → LambdaField} (J : JointMid0 p q g D w h x T L U F A Rhs) :
    JointMid p q g D w h x T L U F A Rhs :=
  ⟨J.base, J.Aper, J.Alow, J.Avan, J.Asymm, J.Ahigh, J.Rper,
    fun i j hi hiL hc1 hc2 => J.Rreg i j (by omega) hiL hc1 hc2,
    fun i j k hi hiL hip hs => J.Aeq i j k (by omega) hiL hip hs⟩

/-- **The `S` test data of a `SubgroupContext` with the pulse zero.** -/
def JointMidRead0 : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    SubgroupContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      ∀ g L : ℕ, q ∣ g → g ∣ dStar (redMat S₁ S₂ S₃) h q →
        (L : ℤ) ≤ (p : ℤ) + w + 1 + h →
        (∀ a : ℕ, a ≤ L → RegularLevel g w (redMat S₁ S₂ S₃) ((a : ℤ) - h)) →
        ∀ T : ℤ, 1 - (dStar (redMat S₁ S₂ S₃) h q : ℤ) ≤ T →
          max (indU S₁ S₂ S₃ S₄ : ℤ) (max ((h + x : ℕ) : ℤ) (2 * g - 1)) ≤ L + T →
          (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ T' : ℤ, T < T' →
            PeriodOutsideSim g (dStar (redMat S₁ S₂ S₃) h q) w M (-T')) →
          ∃ Rhs : ℤ → ℤ → LambdaField,
            JointMid0 p q g (dStar (redMat S₁ S₂ S₃) h q) w h x T L (indU S₁ S₂ S₃ S₄)
              (fun a y => Lv p (redMat S₁ S₂ S₃) ((h : ℤ) - a) y)
              (fun a y => (Lv p (indOp S₁ S₁ S₂) (T + a) y + Lv p (indOp S₂ S₁ S₂) (T + a) y) / 2)
              Rhs

/-- **`JointMidRead0` from `ThmPitch` and the midpoint equations** (`sTest_midpoint`,
`sTest_midpoint_zero`). -/
theorem jointMidRead0_of_ctx (hThm : ThmPitch) : JointMidRead0 := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx g L hqg hgd hL hreg T hT hLT hhigh
  classical
  have base := jointBase_of_ctx hThm ctx hqg hgd hL hreg hT hLT
  have hs := ctx.setting
  have hsh := hs.shift
  have hp : 0 < p := by have := hsh.hp; omega
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hDp : dStar (redMat S₁ S₂ S₃) h q ∣ p := dStar_dvd_p
  have hgp : g ∣ p := hgd.trans hDp
  have hDle : dStar (redMat S₁ S₂ S₃) h q ≤ p := Nat.le_of_dvd hp hDp
  have hM1 : indOp S₁ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := mem_four_of (Or.inl rfl)
  have hM2 : indOp S₂ S₁ S₂ ∈ fourOps S₁ S₂ S₃ S₄ := mem_four_of (Or.inr (Or.inl rfl))
  have hsy := levelSymmHorizon_of hThm p r w q h b PF PH χ χ' S₁ S₂ S₃ S₄ ctx.toShift
  have hvar : ∀ ℓ : ℕ, ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField, 1 ≤ ℓ →
      IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ) := by
    intro ℓ
    by_cases hℓ : 1 ≤ ℓ
    · have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
        have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
        unfold normW
        rw [map_mul, map_mul]
        exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
      have hf0 : constantCoeff ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ) = 0 := by
        rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
      obtain ⟨D, hD⟩ := exists_variation_series (3 * p) _ hf0
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h' => absurd h' hℓ⟩
  choose Dv hDv using hvar
  have hf00 : constantCoeff (posInv (normW S₁ S₂)) = 0 := by
    unfold posInv; rw [map_sub, constantCoeff_C, sub_self]
  obtain ⟨D0, hD0⟩ := exists_variation_series (3 * p) (posInv (normW S₁ S₂)) hf00
  set Z := redMat S₁ S₂ S₃ with hZ
  set D := dStar (redMat S₁ S₂ S₃) h q with hD
  let Dv' : ℕ → SkewRestorationClock.Ribbon.DerOn LambdaField := fun i => if i = 0 then D0 else Dv i
  let lam' : ℕ → LambdaField := fun i => if i = 0 then lamZero S₁ S₂ else 0
  let Rhs : ℤ → ℤ → LambdaField := fun i j =>
    if 0 ≤ i ∧ i < p then
      Dv' i.toNat (Lv p Z ((h : ℤ) + T - i) j) + lam' i.toNat * Lv p Z ((h : ℤ) + T - i) j
    else 0
  let As : ℕ → ℤ → LambdaField := fun a y =>
    (Lv p (indOp S₁ S₁ S₂) (T + a) y + Lv p (indOp S₂ S₁ S₂) (T + a) y) / 2
  let Fz : ℕ → ℤ → LambdaField := fun a y => Lv p Z ((h : ℤ) - a) y
  have hAper : ∀ (a : ℕ) (y : ℤ), As a (y + p) = As a y := fun a y => by
    simp only [As, Lv_period]
  have hAlow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < T + a → As a y = 0 := fun a y hy => by
    simp only [As]
    rw [Lv_zero_below _ _ y hp hy, Lv_zero_below _ _ y hp hy]; simp
  have hAvan : ∀ a : ℕ, (indU S₁ S₂ S₃ S₄ : ℤ) - T < a → ∀ y : ℤ, As a y = 0 := fun a ha y => by
    simp only [As]
    rw [Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM1 (by omega) y,
      Lv_zero_of_indU hp S₁ S₂ S₃ S₄ hM2 (by omega) y]; simp
  have hAsymm : ∀ (a : ℕ) (y z : ℤ), y + z ≡ (w : ℤ) + (T + a) [ZMOD p] → As a y = As a z :=
    fun a y z hyz => by
      simp only [As]
      have := Lv_symm_of hp hsy (t := T + a) (by omega) hyz
      rw [Lv_add, Lv_add] at this
      rw [this]
  have hAhigh : ∀ a : ℕ, 1 ≤ a → a ≤ L → ∀ y : ℤ, ¬ SimEnd g w (T + a) y →
      As a (y + D) = As a y := fun a ha1 haL y hy => by
    simp only [As]
    have e1 := lv_period_of_sim (g := g) (D := D) (w := w) hp hgp
      (hhigh _ hM1 (T + a) (by omega)) y hy
    have e2 := lv_period_of_sim (g := g) (D := D) (w := w) hp hgp
      (hhigh _ hM2 (T + a) (by omega)) y hy
    rw [e1, e2]
  have hRper : ∀ i j, Rhs i (j + p) = Rhs i j := fun i j => by
    simp only [Rhs, Lv_period]
  have hRreg : ∀ i j : ℤ, 0 ≤ i → i ≤ L + T →
      ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ T ≡ (w : ℤ) [ZMOD g]) →
      ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ j + i - h - T ≡ 0 [ZMOD g]) → Rhs i (j + g) = Rhs i j := by
    intro i j hi1 hiL hc1 hc2
    by_cases hh : 0 ≤ i ∧ i < p
    · have hLv : Lv p Z ((h : ℤ) + T - i) (j + g) = Lv p Z ((h : ℤ) + T - i) j := by
        by_cases hth : (h : ℤ) < (h : ℤ) + T - i
        · rw [Z_Lv_zeroS ctx.toShift hth, Z_Lv_zeroS ctx.toShift hth]
        · push Not at hth
          have ha : ((i : ℤ) - T).toNat ≤ L := by omega
          have hreg' : RegularLevel g w Z (-((h : ℤ) + T - i)) := by
            have := hreg _ ha
            rwa [show ((((i : ℤ) - T).toNat : ℕ) : ℤ) - h = -((h : ℤ) + T - i) by omega] at this
          refine Lv_reg hp hgp hreg' j ?_
          rintro ⟨h1, h2⟩
          apply hc2
          refine ⟨h1, ?_⟩
          have := h2.add_right ((i : ℤ) - h - T)
          rw [show (h : ℤ) + T - i + ((i : ℤ) - h - T) = 0 by ring] at this
          rw [show j + i - h - T = j + ((i : ℤ) - h - T) by ring]
          exact this
      simp only [Rhs, if_pos hh, hLv]
    · simp only [Rhs, if_neg hh]
  refine ⟨Rhs, base, hAper, hAlow, hAvan, hAsymm, hAhigh, hRper, hRreg, ?_⟩
  intro i j k hi1 hiLT hip hsum
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi1
  have hip' : i < p := by exact_mod_cast hip
  set jn : ℕ := (j % (p : ℤ)).toNat with hjn
  have hjn' : (jn : ℤ) = j % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hjnp : jn < p := by have := Int.emod_lt_of_pos j hpZ; omega
  have hjj : j ≡ (jn : ℤ) [ZMOD p] := by rw [hjn']; exact (Int.mod_modEq j p).symm
  set k0 : ℤ := (w : ℤ) + h + T - i - jn with hk0
  have hkk : k ≡ k0 [ZMOD p] := by
    obtain ⟨c1, hc1⟩ := Int.modEq_iff_dvd.1 hsum
    obtain ⟨c2, hc2⟩ := Int.modEq_iff_dvd.1 hjj
    exact Int.modEq_iff_dvd.2 ⟨c1 - c2, by rw [hk0]; linarith⟩
  have hFper : ∀ (a : ℕ) (y : ℤ), Fz a (y + p) = Fz a y := fun a y => base.Fper a y
  have hFj : ∀ a, Fz a j = Fz a jn := fun a =>
    per_eq_of_modEq (F := Fz a) (c := (p : ℤ)) (hFper a) hjj
  have hFk : ∀ a, Fz a k = Fz a k0 := fun a =>
    per_eq_of_modEq (F := Fz a) (c := (p : ℤ)) (hFper a) hkk
  have hAj : ∀ a, As a j = As a jn := fun a =>
    per_eq_of_modEq (F := As a) (c := (p : ℤ)) (hAper a) hjj
  have hAk : ∀ a, As a k = As a k0 := fun a =>
    per_eq_of_modEq (F := As a) (c := (p : ℤ)) (hAper a) hkk
  change ∑ a ∈ Finset.range (L + 1), (Fz a i * (As a j - As a k) + Fz a j * (As a i - As a k) -
    Fz a k * (As a i - As a j)) = Rhs i j
  have hsumeq : ∑ a ∈ Finset.range (L + 1), (Fz a i * (As a j - As a k) + Fz a j * (As a i - As a k) -
      Fz a k * (As a i - As a j)) = ∑ a ∈ Finset.range (L + 1), (Fz a i * (As a jn - As a k0) +
      Fz a jn * (As a i - As a k0) - Fz a k0 * (As a i - As a jn)) :=
    Finset.sum_congr rfl fun a _ => by rw [hFj, hFk, hAj, hAk]
  rw [hsumeq]
  have hRhs : Rhs i j = Dv' i (Lv p Z ((h : ℤ) + T - i) jn) +
      lam' i * Lv p Z ((h : ℤ) + T - i) jn := by
    simp only [Rhs, if_pos (And.intro hi1 hip), Int.toNat_natCast]
    rw [Lv_mod hp Z _ j]
  by_cases hneg : (h : ℤ) + T ≤ i + jn
  · set m : ℕ := ((i : ℤ) + jn - h - T).toNat with hmdef
    have hm : (m : ℤ) + h + T = jn + i := by omega
    have hmj : (m : ℤ) - jn ≤ (p : ℤ) + w + 1 := by
      have h1 := le_trans (le_max_left _ _) hLT
      omega
    have hTp : -(p : ℤ) ≤ T := by omega
    have hUT : (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + ((p : ℤ) + w + 1) := by
      have h1 := le_trans (le_max_left _ _) hLT
      omega
    have hmid : 2 * Dv' i (sLevel Z ((m : ℤ) - jn) jn) + 2 * lam' i * sLevel Z ((m : ℤ) - jn) jn =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
          (Lv p (redMat S₁ S₂ S₃) s i *
              (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) jn -
                Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) +
            Lv p (redMat S₁ S₂ S₃) s jn *
              (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) i -
                Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) ((w : ℤ) - m)) -
            Lv p (redMat S₁ S₂ S₃) s ((w : ℤ) - m) *
              (Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) i -
                Lv p (sSum S₁ S₂) ((h : ℤ) + T - s) jn)) := by
      rcases Nat.eq_zero_or_pos i with hi0 | hi1'
      · subst hi0
        have := sTest_midpoint_zero hThm ctx.toShift (j := jn) (m := m) hjnp (by omega) hmj hTp hUT
          D0 hD0
        simpa [Dv', lam'] using this
      · have := sTest_midpoint hThm ctx.toShift (ℓ := i) (j := jn) (m := m) hi1' hip' hjnp
          (by omega) hmj hTp hUT (Dv i) (hDv i hi1')
        simpa [Dv', lam', Nat.pos_iff_ne_zero.mp hi1'] using this
    have hRL : Lv p Z ((h : ℤ) + T - i) jn = sLevel Z ((m : ℤ) - jn) jn := by
      unfold Lv; rw [sZ_nat hp]; congr 1; omega
    rw [hRhs, hRL]
    have e : -((m : ℤ) + p) = (h : ℤ) - ((h + m + p : ℕ) : ℤ) := by push_cast; ring
    rw [e, sum_Icc_reindex] at hmid
    have hwm : (w : ℤ) - m = k0 := by rw [hk0]; omega
    have hterm : ∀ a : ℕ,
        (Lv p Z ((h : ℤ) - a) i *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) jn -
              Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) ((w : ℤ) - m)) +
          Lv p Z ((h : ℤ) - a) jn *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) i -
              Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) ((w : ℤ) - m)) -
          Lv p Z ((h : ℤ) - a) ((w : ℤ) - m) *
            (Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) i -
              Lv p (sSum S₁ S₂) ((h : ℤ) + T - ((h : ℤ) - a)) jn)) =
        2 * (Fz a i * (As a jn - As a k0) + Fz a jn * (As a i - As a k0) -
          Fz a k0 * (As a i - As a jn)) := by
      intro a
      rw [hwm, show (h : ℤ) + T - ((h : ℤ) - a) = T + a by ring]
      simp only [sSum, Lv_add, Fz, As]
      ring
    have hmid2 := hmid.trans (Finset.sum_congr rfl fun a _ => hterm a)
    rw [← Finset.mul_sum] at hmid2
    have hcancel : ∑ a ∈ Finset.range (h + m + p + 1), (Fz a i * (As a jn - As a k0) +
        Fz a jn * (As a i - As a k0) - Fz a k0 * (As a i - As a jn)) =
        Dv' i (sLevel Z ((m : ℤ) - jn) jn) + lam' i * sLevel Z ((m : ℤ) - jn) jn := by
      have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2 (hmid2.symm.trans (by ring))
    rw [← hcancel]
    refine sum_range_eq_of_zero _ (L + 1) (h + m + p + 1) (min (h + m + p) L) (by omega) (by omega)
      fun a ha => ?_
    by_cases haL : L < a
    · simp [hAvan a (by have := le_trans (le_max_left _ _) hLT; omega)]
    · have haN : h + m + p < a := by omega
      have hA0 : ∀ y, As a y = 0 := fun y => hAlow a y (by
        have := Int.emod_lt_of_pos y hpZ
        omega)
      simp [hA0]
  · push Not at hneg
    have hz := mid_sum_zero_of_lt (F := Fz) (A := As) base.Flow hAlow base.Fskew hAsymm hp
      (i : ℤ) (jn : ℤ) k0 (by positivity) (by positivity) (by rw [hk0]; ring) hneg
    rw [hz, hRhs]
    have : Lv p Z ((h : ℤ) + T - i) jn = 0 := by
      unfold Lv
      rw [sZ_nat hp]
      refine sLevel_eq_zero_of_lt_mod Z _ jn ?_
      rw [Nat.mod_eq_of_lt hjnp]
      omega
    rw [this]
    simp

end SkewRestorationClock.Domino
