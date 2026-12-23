/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CeilArith.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.CeilBound
import SkewRestorationClock.Domino.LevelSkewHorizon
import SkewRestorationClock.Domino.HorizonChi

/-!
# The arithmetic of `lem:ceiling`

Formalizes `shields-2026-skew-restoration-clock.tex`, «A component enclosing the first active row»
(`lem:ceiling`) and «The available shifts» (`eq:depth`, `eq:last-shift`).

With `p = r q`, `w = k q + a`:

* `le_depth_of`, `case1_arith`: if `U ≤ w` or `U + 2 (k + 1) q ≤ p + w` and `x ≤ 2 (k + 1) q`, then
  `U ≤ h + L₁` ("For a head activation or a first private `x = q` this is at most `h + L₁`").
* `private_lt_reflect`: in the private case (the row list does not meet the head) the reflected shift
  `x' = p + w - h - x` is an active shift, so `2 x + h < p + w`.
* `depthL1_ge_q_head`, `depthL1_ge_q_private`: `L₁ ≥ q`.
* `depthL1_ge_reflect`: for `x > max {w, 2 q - 1}` in the private case, `L₁ ≥ x'`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- `U ≤ h + L₁` from the four bounds. -/
theorem le_depth_of {p w q h b x U : ℕ} (h1 : (U : ℤ) ≤ h + ((p : ℤ) - 1))
    (h2 : (U : ℤ) ≤ h + ((p : ℤ) - 1 - h + b))
    (h3 : (U : ℤ) ≤ h + ((p : ℤ) + w + 2 - 2 * q + b))
    (h4 : (U : ℤ) ≤ h + ((p : ℤ) + w + 1 - (h + x) + b)) :
    (U : ℤ) ≤ h + depthL1 p w q h b x := by
  unfold depthL1
  omega

/-- **The first case of `lem:ceiling`**: `U ≤ max {w, p + w - 2 (k + 1) q}` and
`x ≤ 2 (k + 1) q` give `U ≤ h + L₁`. -/
theorem case1_arith {p w q h b x U : ℕ} (hq : 0 < q) (h2q : 2 * q ≤ p) (hw : w < p) (hxp : x < p)
    (hx : x ≤ 2 * (w / q + 1) * q) (hU : U ≤ w ∨ U + 2 * (w / q + 1) * q ≤ p + w) :
    (U : ℤ) ≤ h + depthL1 p w q h b x := by
  have e1 := Nat.div_add_mod w q
  have e2 : w % q < q := Nat.mod_lt _ hq
  have e3 : 2 * (w / q + 1) * q = 2 * (q * (w / q)) + 2 * q := by ring
  rw [e3] at hx hU
  refine le_depth_of ?_ ?_ ?_ ?_ <;> rcases hU with hU | hU <;> omega

/-- The shift `x` of a lift setting is a positive multiple of `q` below `p - h`. -/
theorem LiftSetting.chosen_ge {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) : q ≤ x := by
  obtain ⟨hx0, -, hqx, -⟩ := hs.chosen_lt
  exact Nat.le_of_dvd hx0 hqx

/-- **Head case**: if the row list meets the head, `L₁ ≥ q`. -/
theorem depthL1_ge_q_head {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) (hx : h + x ≤ w) : (q : ℤ) ≤ depthL1 p w q h b x := by
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have h2 := two_mul_le_of_dvd_lt (by have := hs.hq; omega) hs.hqp hs.hqd
  have hxq := hs.chosen_ge
  unfold depthL1
  omega

/-- **The reflected shift**: in the private case `2 x + h < p + w`, from the level skew of `Z`. -/
theorem private_lt_reflect {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄)
    (hSk : LevelSkew p w (redMat S₁ S₂ S₃))
    (hHM : ¬ HeadMeets (redMat S₁ S₂ S₃) h q w) : 2 * x + h < p + w ∧ w < h + x := by
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  obtain ⟨hact, -, hleast⟩ := hs.chosen
  have hne := hact.2.2
  have hpriv : w < h + x := by
    by_contra hcon
    exact hHM ⟨x, by omega, hne⟩
  have hxle := hleast hHM
  set x' : ℕ := p + w - h - x with hx'
  have hqd' : q ∣ x' := by
    have h1 : (q : ℤ) ∣ p := by exact_mod_cast hs.hqd
    have h2 : (q : ℤ) ∣ x := by exact_mod_cast hqx
    have h3 : (q : ℤ) ∣ ((w : ℤ) - h) := by
      have := hs.hhw
      exact Int.modEq_iff_dvd.mp this
    have h4 : (x' : ℤ) = p + (w - h) - x := by omega
    have : (q : ℤ) ∣ x' := by rw [h4]; exact dvd_sub (dvd_add h1 h3) h2
    exact_mod_cast this
  have hskew : sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + x) =
      - sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + x') := by
    refine hSk (-(h : ℤ)) (h + x) (h + x') (by omega) ?_
    have : (((h + x : ℕ) : ℤ) + ((h + x' : ℕ) : ℤ)) = ((w : ℤ) - -(h : ℤ)) + p := by omega
    rw [this]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have htx : theta (redMat S₁ S₂ S₃) h q x = sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + x) := by
    unfold theta; rw [if_pos hqx]
  have htx' : theta (redMat S₁ S₂ S₃) h q x' = sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + x') := by
    unfold theta; rw [if_pos hqd']
  have hneg : theta (redMat S₁ S₂ S₃) h q x' = - theta (redMat S₁ S₂ S₃) h q x := by
    rw [htx, htx', hskew, neg_neg]
  have hne' : theta (redMat S₁ S₂ S₃) h q x' ≠ 0 := by rw [hneg]; exact neg_ne_zero.mpr hne
  have hact' : ActiveShift (redMat S₁ S₂ S₃) h q x' := ⟨by omega, by omega, hne'⟩
  have hle := hleast hHM x' hact'
  have hlt : x < x' := by
    rcases Nat.lt_or_ge x x' with h5 | h5
    · exact h5
    · have : x = x' := le_antisymm hle h5
      rw [← this] at hneg
      have h6 : (2 : LambdaField) * theta (redMat S₁ S₂ S₃) h q x = 0 := by
        have := hneg; linear_combination this
      have h7 : theta (redMat S₁ S₂ S₃) h q x = 0 := by
        rcases mul_eq_zero.mp h6 with h8 | h8
        · exact absurd h8 two_ne_zero
        · exact h8
      exact absurd h7 hne
  exact ⟨by omega, hpriv⟩

/-- **Private case**: `L₁ ≥ q`. -/
theorem depthL1_ge_q_private {p w q h b x : ℕ} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hs : LiftSetting p w q h b x S₁ S₂ S₃ S₄) (h2x : 2 * x + h < p + w) (hpriv : w < h + x) :
    (q : ℤ) ≤ depthL1 p w q h b x := by
  obtain ⟨hx0, hxp, hqx, hxh⟩ := hs.chosen_lt
  have h2 := two_mul_le_of_dvd_lt (by have := hs.hq; omega) hs.hqp hs.hqd
  have hxq := hs.chosen_ge
  have hq := hs.hq
  have hw3 : 3 * q ≤ p + w := by
    by_cases hp3 : 3 * q ≤ p
    · omega
    · push Not at hp3
      obtain ⟨m, hm⟩ := hs.hqd
      have hm2 : m = 2 := by
        have h2m : 2 ≤ m := by
          by_contra hcon
          push Not at hcon
          interval_cases m <;> omega
        have : m < 3 := by
          by_contra hcon
          push Not at hcon
          have := Nat.mul_le_mul_left q hcon
          omega
        omega
      subst hm2
      have hxeq : x = q := by
        obtain ⟨j, hj⟩ := hqx
        have : j < 2 := by
          by_contra hcon
          push Not at hcon
          have := Nat.mul_le_mul_left q hcon
          omega
        have : 0 < j := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0; omega
          · exact h0
        have hj1 : j = 1 := by omega
        subst hj1; omega
      subst hxeq
      have hhw := hs.hhw
      have h3 : (x : ℤ) ∣ ((w : ℤ) - h) := Int.modEq_iff_dvd.mp hhw
      have hpos : 0 < (w : ℤ) - h := by omega
      have := Int.le_of_dvd hpos h3
      omega
  unfold depthL1
  omega

/-- **The last shift is paid**: in the private case with `x > w` and `x ≥ 2 q`, `L₁ ≥ x'`. -/
theorem depthL1_ge_reflect {p w q h b x : ℕ} (hxw : w < x) (hx2q : 2 * q ≤ x)
    (hxh : x + h < p) : ((p : ℤ) + w - h - x) ≤ depthL1 p w q h b x := by
  unfold depthL1
  omega

end SkewRestorationClock.Domino
