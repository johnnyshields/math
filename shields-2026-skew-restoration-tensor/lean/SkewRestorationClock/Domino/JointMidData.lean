/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointMidData.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointAssemble
import SkewRestorationClock.Domino.STest

/-!
# `lem:joint-transfer`: the `S` data of a `SubgroupContext`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:midpoint`): "Use `0 ≤ i ≤ min(p-1, L+T)` as low pulses.  Every
`0 ≤ j < p` fits ...; negative output uses the cut."

* `mid_sum_zero_of_lt`: at a negative output (`i + j < h + T`, `0 ≤ i, j < p`) the midpoint sum
  vanishes term by term, by the low zeros of `F_a` and `A_a` and the reflections of `k`.
* `jointMidRead_of_ctx`: `JointMidRead` from `ThmPitch` and `sTest_midpoint`: the right side is
  `Rhs i j = D_i (Z_{h+T-i}(j))` for a chosen variation `D_i` of `f = W⁻¹ z^i`; pulses `i ≥ 1`.
* `lemJointTransfer_of_cores`: `LemJointTransfer` from `JointBlueCore` and `JointMidCore`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The midpoint sum vanishes at a negative output.** -/
theorem mid_sum_zero_of_lt {p w h : ℕ} {T : ℤ} {L : ℕ} {F A : ℕ → ℤ → LambdaField}
    (Flow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < (h : ℤ) - a → F a y = 0)
    (Alow : ∀ (a : ℕ) (y : ℤ), y % (p : ℤ) < T + a → A a y = 0)
    (Fskew : ∀ a : ℕ, a ≤ L → ∀ y z : ℤ, y + z ≡ (w : ℤ) + ((h : ℤ) - a) [ZMOD p] →
      F a y = - F a z)
    (Asymm : ∀ (a : ℕ) (y z : ℤ), y + z ≡ (w : ℤ) + (T + a) [ZMOD p] → A a y = A a z)
    (hp : 0 < p) (i j k : ℤ) (hi0 : 0 ≤ i) (hj0 : 0 ≤ j)
    (hsum : i + j + k = (w : ℤ) + h + T) (hlt : i + j < h + T) :
    ∑ a ∈ Finset.range (L + 1),
      (F a i * (A a j - A a k) + F a j * (A a i - A a k) - F a k * (A a i - A a j)) = 0 := by
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hmod : ∀ y : ℤ, 0 ≤ y → y % (p : ℤ) ≤ y := by
    intro y hy
    have h1 := Int.emod_add_mul_ediv y p
    have h2 : 0 ≤ y / (p : ℤ) := Int.ediv_nonneg hy hpZ.le
    nlinarith
  have Fz : ∀ (a : ℕ) (y : ℤ), 0 ≤ y → y < (h : ℤ) - a → F a y = 0 := fun a y hy0 hy =>
    Flow a y (lt_of_le_of_lt (hmod y hy0) hy)
  have Az : ∀ (a : ℕ) (y : ℤ), 0 ≤ y → y < T + a → A a y = 0 := fun a y hy0 hy =>
    Alow a y (lt_of_le_of_lt (hmod y hy0) hy)
  refine Finset.sum_eq_zero fun a ha => ?_
  have haL : a ≤ L := by have := Finset.mem_range.1 ha; omega
  have hA : A a k = A a (j + i - h + a) :=
    Asymm a k _ (by rw [show k + (j + i - h + a) = (w : ℤ) + (T + a) by linarith])
  have hF : F a k = - F a (i + j - T - a) :=
    Fskew a haL k _ (by rw [show k + (i + j - T - a) = (w : ℤ) + ((h : ℤ) - a) by linarith])
  rw [hA, hF]
  -- term 1 and 2 and 3
  have t1 : F a i * (A a j - A a (j + i - h + a)) = 0 := by
    by_cases hFi : i < (h : ℤ) - a
    · rw [Fz a i hi0 hFi, zero_mul]
    · rw [Az a j hj0 (by omega), Az a (j + i - h + a) (by omega) (by omega)]; ring
  have t2 : F a j * (A a i - A a (j + i - h + a)) = 0 := by
    by_cases hFj : j < (h : ℤ) - a
    · rw [Fz a j hj0 hFj, zero_mul]
    · rw [Az a i hi0 (by omega), Az a (j + i - h + a) (by omega) (by omega)]; ring
  have t3 : F a (i + j - T - a) * (A a i - A a j) = 0 := by
    by_cases hAi : i < T + a
    · by_cases hAj : j < T + a
      · rw [Az a i hi0 hAi, Az a j hj0 hAj]; ring
      · rw [Fz a (i + j - T - a) (by omega) (by omega), zero_mul]
    · rw [Fz a (i + j - T - a) (by omega) (by omega), zero_mul]
  linear_combination t1 + t2 + t3

theorem sum_Icc_reindex {K : Type*} [AddCommMonoid K] (f : ℤ → K) (h N : ℕ) :
    ∑ s ∈ Finset.Icc ((h : ℤ) - N) (h : ℤ), f s =
      ∑ a ∈ Finset.range (N + 1), f ((h : ℤ) - a) := by
  have : Finset.Icc ((h : ℤ) - N) (h : ℤ) = (Finset.range (N + 1)).image (fun a : ℕ => (h : ℤ) - a) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((h : ℤ) - s).toNat, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      constructor <;> omega
  rw [this, Finset.sum_image (fun a _ b _ hab => by simpa using hab)]

/-- **`JointMidRead` from `ThmPitch` and the midpoint equation** (`sTest_midpoint`). -/
theorem jointMidRead_of_ctx (hThm : ThmPitch) : JointMidRead := by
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
  set Z := redMat S₁ S₂ S₃ with hZ
  set D := dStar (redMat S₁ S₂ S₃) h q with hD
  let Rhs : ℤ → ℤ → LambdaField := fun i j =>
    if 1 ≤ i ∧ i < p then Dv i.toNat (Lv p Z ((h : ℤ) + T - i) j) else 0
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
  have hRreg : ∀ i j : ℤ, 1 ≤ i → i ≤ L + T →
      ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ T ≡ (w : ℤ) [ZMOD g]) →
      ¬ (j ≡ (w : ℤ) [ZMOD g] ∧ j + i - h - T ≡ 0 [ZMOD g]) → Rhs i (j + g) = Rhs i j := by
    intro i j hi1 hiL hc1 hc2
    by_cases hh : 1 ≤ i ∧ i < p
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
  lift i to ℕ using (by omega)
  have hi1' : 1 ≤ i := by exact_mod_cast hi1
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
  have hRhs : Rhs i j = Dv i (Lv p Z ((h : ℤ) + T - i) jn) := by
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
    have hmid := sTest_midpoint hThm ctx.toShift (ℓ := i) (j := jn) (m := m) hi1' hip' hjnp
      (by omega) hmj hTp hUT (Dv i) (hDv i hi1')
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
        Dv i (sLevel Z ((m : ℤ) - jn) jn) := by
      have h2 : (2 : LambdaField) ≠ 0 := two_ne_zero
      exact mul_left_cancel₀ h2 hmid2.symm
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

/-- **`lem:joint-transfer` from the two cores**: `JointBlueCore` and `JointMidCore` are the only
remaining inputs. -/
theorem lemJointTransfer_of_cores (hThm : ThmPitch) (hB : JointBlueCore) (hM : JointMidCore) :
    LemJointTransfer :=
  lemJointTransfer_of_step (jointStep_of_cores hThm hB (jointMidRead_of_ctx hThm) hM)

end SkewRestorationClock.Domino
