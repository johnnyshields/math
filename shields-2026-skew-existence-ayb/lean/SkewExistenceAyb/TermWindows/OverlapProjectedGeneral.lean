/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapAboveLag

/-! # Projected support for the full signed overlap

In `subsec:projected-start`, simultaneous old `L`-pairs at pulse degree `n-δ` would
require `L ∣ H-δ`. The short overlap excludes this, so its proper pulse supplies the
actual grid input for `eq:projected-band`.
-/

namespace SkewExistenceAyb.TermWindows

open SkewGluing SkewExistenceAyb SkewExistenceAyb.Terminal PowerSeries

variable {K : Type*} [Field K] {X Y : ℕ → ℕ → K}
  {n e H δ d t p L Q : ℕ} {f : ZMod d → K} {F : ZMod L → K}

/-- In the signed short overlap the two actual pulse exponents cannot both lie on
`L`: their sum would force the strictly intermediate date `H-δ` onto `L`. -/
theorem Cycle.pulse_not_simultaneous (S : Cycle X Y n e H δ d t p L f F) (i : ℤ) :
    ¬ ((L : ℤ) ∣ (n : ℤ) - i) ∨ ¬ ((L : ℤ) ∣ i - δ) := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  have carrier : (L : ℤ) ∣ (n : ℤ) - H := by
    have h := Int.natCast_dvd_natCast.2 (S.L_p.trans S.p_m)
    rwa [Nat.cast_sub (by omega)] at h
  by_cases off : ¬ (L : ℤ) ∣ (n : ℤ) - i
  · exact Or.inl off
  · refine Or.inr fun b => ?_
    have date := ((not_not.mp off).add b).sub carrier
    have dd : (L : ℤ) ∣ (H : ℤ) - δ := by
      convert date using 1
      ring
    have := Int.le_of_dvd (show (0 : ℤ) < H - δ by omega) dd
    omega

/-- When proper pulse values are known away from simultaneous old pairs, the real
`d`-grid entries vanish. The two literal axes use `X_zero` and skewness, not completion. -/
theorem Cycle.grid_of_proper_signed_pulse (S : Cycle X Y n e H δ d t p L f F)
    (proper : ∀ i : ℤ, (δ : ℤ) < i → i < n →
      (¬ ((L : ℤ) ∣ (n : ℤ) - i) ∨ ¬ ((L : ℤ) ∣ i - δ)) → tabX X n δ 0 i = f i) :
    ∀ i : ℤ, 0 ≤ i → i ≤ n → (d : ℤ) ∣ i → tabX X n δ 0 i = 0 := by
  obtain ⟨ed, R, Ht, tL, Lp, big, δd, dt⟩ := S.sizes
  intro i i0 in' di
  rcases lt_trichotomy i δ with lo | at' | hi
  · unfold tabX
    exact zent_neg_right X (by omega)
  · rw [at']
    unfold tabX zent
    rw [ite_eq_left (by omega), show ((δ : ℤ) + (0 : ℕ) - δ).toNat = 0 by omega]
    exact S.X_zero _
  rcases in'.lt_or_eq with hn | at'
  · have zero := S.band.blank 0 (by omega) (by omega)
    rw [Int.cast_zero] at zero
    rw [proper i hi hn (S.pulse_not_simultaneous i), (ZMod.intCast_zmod_eq_zero_iff_dvd i d).2 di,
      zero]
  · rw [at']
    unfold tabX zent
    rw [ite_eq_left (by omega), sub_self, Int.toNat_zero, S.band.X_skew 0, S.X_zero, neg_zero]

/-- The equal-centre nonzero-average input in `subsec:projected-start` cannot occur in
`H<t`: its period `h₁` divides `H` but satisfies `2t<h₁`. -/
theorem Cycle.no_equal_center_period (S : Cycle X Y n e H δ d t p L f F) :
    ¬ ∃ h₁ : ℕ, h₁ ∣ H ∧ 2 * t < h₁ := by
  rintro ⟨h₁, div, large⟩
  have R := S.R_gt
  have Ht := S.Ht
  have := Nat.le_of_dvd (show 0 < H by omega) div
  omega

/-- Both lines of `eq:projected-band` in the signed overlap `H<t`, on the same reached
physical table. The pulse profile is only required where its actual proper exponents
are not simultaneously on the older grid. -/
theorem Cycle.projected_band_words_of_signed_profile
    {A B : Diagram} (h : Coequal A B (n + e)) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {f : ZMod d → HField} {F : ZMod L → HField}
    (S : Cycle X (substXY φ (ent h.turn.xM)) n e H δ d t p L f F)
    (T : Sites X n H p Q) (dp : d ∣ p)
    (gen : AddSubgroup.closure {v : ZMod ((n - H) / p) | ∃ a, a < (n - H) / p ∧
        X (n - H - a * p) (a * p) ≠ 0 ∧ (a : ZMod ((n - H) / p)) = v} = ⊤)
    (proper : ∀ i : ℤ, (δ : ℤ) < i → i < n →
      (¬ ((L : ℤ) ∣ (n : ℤ) - i) ∨ ¬ ((L : ℤ) ∣ i - δ)) → tabX X n δ 0 i = f i)
    (band0 : BandAt (substXY φ (ent h.turn.xM)) n d t 0)
    (grades : ∀ s ≤ e, ¬d ∣ s → ∀ i : ℤ, tabC (substXY φ (ent h.turn.xM)) n s i = 0)
    (lag_low : ∀ i < t, uA h.turn.left i = uA h.turn.right i)
    (lag_ne : uA h.turn.left t ≠ uA h.turn.right t)
    (constant : constantCoeff φ = 0) (linear : coeff 1 φ = 1) :
    ∃ X' Y' : ℕ → ℕ → HField,
      Stage X (substXY φ (ent h.turn.xM)) X' Y' n e H δ d t p L Q (t + e) f F (t + e + 1) ∧
        ∀ s ≤ t + e, BandAt Y' n d t s :=
  S.projected_band_through_overrun_words_signed h T dp gen (S.grid_of_proper_signed_pulse proper)
    band0 grades lag_low lag_ne constant linear

end SkewExistenceAyb.TermWindows
