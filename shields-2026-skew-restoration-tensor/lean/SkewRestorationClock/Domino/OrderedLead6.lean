/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedLead6.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead5
import SkewRestorationClock.Domino.LeadBridge8
import SkewRestorationClock.Domino.LevelSkewHorizon
import SkewRestorationClock.Domino.HorizonChi
import SkewRestorationClock.Domino.CeilArith

/-!
# `lem:ordered-step` from the abstract leading system

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).

* `AvailableShifts`: the active shifts `x ≤ T + L₁` together with `p` generate `q ℤ/pℤ` (the
  paragraph "The available shifts").
* `ScalarTermReading`: the leading equation at `h = 0`, `n = 0` (input `ℓ ≡ 0`), whose derivation
  series is the scalar term of `eq:period-motion`; it is not covered by the derivations of
  `ordered_motion_strips`, which need a zero constant term.  `scalarTermReading_of_pitch`
  (`OrderedScalar4`) proves it from `ThmPitch`.
* `orderedStep_of_lead`: from `ThmPitch`, `LeadRegular` (the persistence arguments for the leading
  system), `AvailableShifts` and `ScalarTermReading`, the statement `OrderedStep`.

Everything else in the proof is carried out here: the leading equations from the reading of
`eq:ordered-motion` (`lead_equation`), the regularity of `Z_{-T}`, `(B₀)_{-T}` (`lem:signed`), the
level skew, the relation `C' = C - Z - B₀` (`lem:lift-horizon`), and the transfer of regularity from
`C_{-T}` to `C̃, C̃', C'`.

Sorry-free; conditional on the three named statements, each proved from `ThmPitch` in a later
module (`leadRegular_of_classes`, `availableShifts_of_pitch`, `scalarTermReading_of_pitch`).
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

/-- **The available shifts** (`sec:individual`): every active shift `x`, with the one possible
exception `p - q`, is at most `T + L₁`, and the active shifts at most `T + L₁` together with `p`
generate `q ℤ/pℤ`. -/
def AvailableShifts : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → ∀ T : ℕ,
      (∀ y : ℕ, 0 < y → y < p → theta (redMat S₁ S₂ S₃) h q y ≠ 0 →
        (y : ℤ) ≤ T + depthL1 p w q h b x ∨ y + q = p) ∧
      (open Classical in
        (insert p ((Finset.Ioo 0 p).filter fun y : ℕ =>
          (y : ℤ) ≤ T + depthL1 p w q h b x ∧ theta (redMat S₁ S₂ S₃) h q y ≠ 0)).gcd id = q)

/-- **The leading equation at `h = 0`, `n = 0`** (`eq:ordered-motion` at `ℓ = 0`, where the
constant part of `f = e_0 / W` is interpreted by `eq:period-motion`): the conclusion of
`lead_equation` for the shift `n = 0` when `h = 0`. -/
def ScalarTermReading : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ → h = 0 → ∀ T : ℕ,
      (∀ M ∈ fourOps S₁ S₂ S₃ S₄, ∀ a, T < a → a < p → RegularLevel q w M (-(a : ℤ))) →
      (indU S₁ S₂ S₃ S₄ : ℤ) ≤ T + h + depthL1 p w q h b x →
      ∃ G : ℤ → LambdaField, (∀ y, G (y + p) = G y) ∧
        (∀ j : ℕ, j < p →
          sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
            (h : ℤ) (T : ℤ) ((h + 0 : ℕ) : ℤ) (j : ℤ) = G j) ∧
        (∀ j : ℤ, ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w) →
          ¬ ((j : ZMod q) = w ∧ ((j + ((0 : ℕ) : ℤ) - T : ℤ) : ZMod q) = 0) → G (j + q) = G j)

variable {p : ℕ}

theorem theta_eq_Lv (hp : 0 < p) (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (h q x : ℕ) :
    theta Z h q x = if q ∣ x then Lv p Z (h : ℤ) (((h + x : ℕ)) : ℤ) else 0 := by
  unfold theta Lv
  split_ifs
  · rw [sZ_nat hp]
  · rfl

/-- **`lem:ordered-step` from the abstract leading system.** -/
theorem orderedStep_of_lead (hThm : ThmPitch) (hLead : LeadRegular) (hAvail : AvailableShifts)
    (hZero : ScalarTermReading) : OrderedStep := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx T hreg hU
  have hset := ctx.setting
  have hp : 0 < p := by have := hset.hp; omega
  have hqp : q ∣ p := hset.hqd
  have hq2 : 2 < q := hset.hq
  have hqltp : q < p := hset.hqp
  have hwp : w < p := hset.hw
  have hq0 : 0 < q := by omega
  have hxact := hset.chosen.1
  obtain ⟨hxq, hxh⟩ := hset.shiftMult x hxact.1 hxact.2.1 hxact.2.2
  have hbq := hset.hbq
  have h2q : 2 * q ≤ p := by
    obtain ⟨k, hk⟩ := hqp
    have : 2 ≤ k := by
      by_contra hlt
      push_neg at hlt
      interval_cases k <;> omega
    nlinarith
  obtain ⟨hZreg, hBreg⟩ :=
    signedRegular_of_pitch hThm p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  obtain ⟨hsZ, hsB⟩ := levelSkewHorizon_of hThm lastHeadGeometry p r w q h b x PF PH χ χ'
    S₁ S₂ S₃ S₄ ctx
  have hPS := horizonPeriodSum_of_pitch hThm p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx
  have hP : ∀ v : ℤ, v < -(h : ℤ) → ∀ c, sLevel (redMat S₁ S₂ S₃) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := h) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hset.hh]; exact ha) ha'
  have hQ : ∀ v : ℤ, v < -(b : ℤ) → ∀ c, sLevel (blueMat S₁ S₂ S₄) v c = 0 := by
    intro v hv c
    refine sLevel_eq_zero_of_reach hp _ (h := b) (fun a ha ha' => ?_) hv c
    exact levelPoly_eq_zero_of_gt (by rw [← hset.hb]; exact ha) ha'
  have hLb : (b : ℤ) ≤ depthL1 p w q h b x := by
    unfold depthL1
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hLp : depthL1 p w q h b x ≤ (p : ℤ) - 1 := by
    unfold depthL1; exact (min_le_left _ _).trans (min_le_left _ _)
  -- reach at least `p`: all levels vanish
  by_cases hTp : p ≤ T
  · intro M _ i _
    have e : ∀ y : ℕ, sLevel M (-(T : ℤ)) y = 0 := fun y => by
      have := Lv_zero_of_ge hp M (t := (T : ℤ)) (by exact_mod_cast hTp) (y : ℤ)
      unfold Lv at this
      rwa [sZ_nat hp] at this
    rw [e, e]
  push_neg at hTp
  have hz : ∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) →
      Lv p (redMat S₁ S₂ S₃) T (y + q) = Lv p (redMat S₁ S₂ S₃) T y := by
    intro y hy
    by_cases hTh : (h : ℤ) < T
    · have z0 : ∀ y : ℤ, Lv p (redMat S₁ S₂ S₃) T y = 0 := fun y => by
        unfold Lv sZ; exact hP _ (by omega) _
      rw [z0, z0]
    · exact Lv_reg hp hqp (hZreg (-(T : ℤ)) (by omega) (by omega)) y hy
  have hbl : ∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) →
      Lv p (blueMat S₁ S₂ S₄) T (y + q) = Lv p (blueMat S₁ S₂ S₄) T y := by
    intro y hy
    by_cases hTb : (b : ℤ) < T
    · have z0 : ∀ y : ℤ, Lv p (blueMat S₁ S₂ S₄) T y = 0 := fun y => by
        unfold Lv sZ; exact hQ _ (by omega) _
      rw [z0, z0]
    · exact Lv_reg hp hqp (hBreg (-(T : ℤ)) (by omega) (by omega)) y hy
  obtain ⟨hAv1, hAv2⟩ := hAvail p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx T
  have hgen : (open Classical in
      (insert p ((Finset.Ioo 0 p).filter fun x' : ℕ =>
        x' ≤ (T + depthL1 p w q h b x).toNat ∧ q ∣ x' ∧
          Lv p (redMat S₁ S₂ S₃) (h : ℤ) ((h : ℤ) + x') ≠ 0)).gcd id = q) := by
    classical
    have hF : ∀ x' ∈ Finset.Ioo 0 p,
        (x' ≤ (T + depthL1 p w q h b x).toNat ∧ q ∣ x' ∧
          Lv p (redMat S₁ S₂ S₃) (h : ℤ) ((h : ℤ) + x') ≠ 0) ↔
        ((x' : ℤ) ≤ T + depthL1 p w q h b x ∧ theta (redMat S₁ S₂ S₃) h q x' ≠ 0) := by
      intro x' _
      rw [theta_eq_Lv hp]
      have e : (((h + x' : ℕ)) : ℤ) = (h : ℤ) + x' := by push_cast; ring
      rw [e]
      by_cases hd : q ∣ x'
      · simp only [hd, ite_true, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · simp [hd]
    rw [Finset.filter_congr hF]
    exact hAv2
  have havail : ∀ x' : ℕ, 0 < x' → x' < p → q ∣ x' → Lv p (redMat S₁ S₂ S₃) (h : ℤ) ((h : ℤ) + x') ≠ 0 →
      x' ≤ (T + depthL1 p w q h b x).toNat ∨ x' + q = p := by
    intro x' h0 hp' hd hne
    have hth : theta (redMat S₁ S₂ S₃) h q x' ≠ 0 := by
      rw [theta_eq_Lv hp]
      have e : (((h + x' : ℕ)) : ℤ) = (h : ℤ) + x' := by push_cast; ring
      rw [e, if_pos hd]; exact hne
    rcases hAv1 x' h0 hp' hth with h1 | h1
    · left; omega
    · right; exact h1
  have hshift : ∀ x' : ℕ, 0 < x' → x' < p → q ∣ x' →
      Lv p (redMat S₁ S₂ S₃) (h : ℤ) ((h : ℤ) + x') ≠ 0 → x' + h < p := by
    intro x' h0 hp' hd hne
    have hth : theta (redMat S₁ S₂ S₃) h q x' ≠ 0 := by
      rw [theta_eq_Lv hp]
      have e : (((h + x' : ℕ)) : ℤ) = (h : ℤ) + x' := by push_cast; ring
      rw [e, if_pos hd]; exact hne
    exact (hset.shiftMult x' h0 hp' hth).2
  have key := hLead p q w h T (T + depthL1 p w q h b x).toNat (Lv p (redMat S₁ S₂ S₃) h)
    (Lv p (redMat S₁ S₂ S₃) T) (Lv p (blueMat S₁ S₂ S₄) T) (Lv p (indOp S₁ S₁ S₂) T)
    { hp := hp, hqp := hqp, hq2 := hq2, hqlt := hqltp, hh := by omega, hT := hTp, hw := hwp
      hhw := hset.hhw
      hΘp := fun y => Lv_period _ _ y, hzp := fun y => Lv_period _ _ y
      hblp := fun y => Lv_period _ _ y, hcp := fun y => Lv_period _ _ y
      hΘreg := fun y hy => Lv_reg hp hqp (hZreg (-(h : ℤ)) le_rfl (by omega)) y (fun h' => hy h'.1)
      hzreg := hz, hblreg := hbl
      hΘrefl := fun a b hab => lv_refl hp hsZ (s := (h : ℤ)) (by omega) a b hab
      hzrefl := fun a b hab => lv_refl hp hsZ (s := (T : ℤ)) (by omega) a b hab
      hblrefl := fun a b hab => lv_refl hp hsB (s := (T : ℤ)) (by omega) a b hab
      hΘlow := fun y hy => Lv_zero_below _ _ y hp hy
      hzlow := fun y hy => Lv_zero_below _ _ y hp hy
      hbllow := fun y hy => Lv_zero_below _ _ y hp hy
      hclow := fun y hy => Lv_zero_below _ _ y hp hy
      hhq := by
        have := hset.chosen_lt
        have hxq := hset.chosen_ge
        omega
      hqn := by
        have hL1 : (q : ℤ) ≤ depthL1 p w q h b x := by
          by_cases hHM : HeadMeets (redMat S₁ S₂ S₃) h q w
          · exact depthL1_ge_q_head hset (hset.chosen.2.1 hHM)
          · obtain ⟨h2x, hpriv⟩ := private_lt_reflect hset hsZ hHM
            exact depthL1_ge_q_private hset h2x hpriv
        omega
      eq := by
        intro n hn hℓ
        by_cases hℓ1 : 1 ≤ h + n
        · obtain ⟨G, hGp, hG1, hG2⟩ := lead_equation hp hqp hq0 S₁ S₂ S₃ S₄ (T := T) (n := n)
            (depthL1 p w q h b x) hset.hhw hP hZreg hsZ hreg hU hLp (by omega) hℓ1 hℓ (by omega)
          refine ⟨G, hGp, fun j hj => ?_, hG2⟩
          have := hG1 j hj
          rw [sixTerm_lead hp w S₁ S₂ S₃ S₄ hPS] at this
          have e : (((h + n : ℕ)) : ℤ) = (h : ℤ) + n := by push_cast; ring
          rw [e] at this
          exact this
        · have hh0 : h = 0 := by omega
          have hn0 : n = 0 := by omega
          subst hn0
          obtain ⟨G, hGp, hG1, hG2⟩ := hZero p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hh0 T hreg hU
          refine ⟨G, hGp, fun j hj => ?_, hG2⟩
          have := hG1 j hj
          rw [sixTerm_lead hp w S₁ S₂ S₃ S₄ hPS] at this
          have e : (((h + 0 : ℕ)) : ℤ) = (h : ℤ) + ((0 : ℕ) : ℤ) := by push_cast; ring
          rw [e] at this
          exact this
      gen := by convert hgen, shift := hshift, unav := havail }
  -- regularity of the four levels from that of `C_{-T}`
  have conv : ∀ M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      (∀ y : ℤ, ¬ (y ≡ (w : ℤ) [ZMOD q] ∧ y ≡ T [ZMOD q]) →
        Lv p M T (y + q) = Lv p M T y) → RegularLevel q w M (-(T : ℤ)) := by
    intro M hM i hi
    have hi' : ¬ ((i : ℤ) ≡ (w : ℤ) [ZMOD q] ∧ (i : ℤ) ≡ T [ZMOD q]) := by
      rintro ⟨h1, h2⟩
      apply hi
      refine ⟨h1, ?_⟩
      have := h2.add_right (-(T : ℤ))
      rwa [show (T : ℤ) + -(T : ℤ) = 0 by ring] at this
    have e1 : sLevel M (-(T : ℤ)) i = Lv p M T (i : ℤ) := by
      unfold Lv; rw [sZ_nat hp]
    have e2 : sLevel M (-(T : ℤ)) (i + q) = Lv p M T ((i : ℤ) + q) := by
      unfold Lv; rw [← sZ_nat hp M (-(T : ℤ)) (i + q)]; push_cast; rfl
    rw [e1, e2]
    exact hM i hi'
  intro M hM
  simp only [fourOps, List.mem_cons, List.mem_nil_iff, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact conv _ key
  · refine conv _ (fun y hy => ?_)
    rw [Lv_ct S₁ S₂ S₃ (T : ℤ) (y + q), Lv_ct S₁ S₂ S₃ (T : ℤ) y, key y hy, hz y hy]
  · refine conv _ (fun y hy => ?_)
    rw [Lv_ctp S₁ S₂ S₄ (T : ℤ) (y + q), Lv_ctp S₁ S₂ S₄ (T : ℤ) y, key y hy, hbl y hy]
  · refine conv _ (fun y hy => ?_)
    rw [Lv_cp hp w S₁ S₂ S₃ S₄ hPS (t := (T : ℤ)) (by positivity),
      Lv_cp hp w S₁ S₂ S₃ S₄ hPS (t := (T : ℤ)) (by positivity), key y hy, hz y hy, hbl y hy]

end SkewRestorationClock.Domino
