/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mClose2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mClose

/-!
# `d = 2m`: the rise set, and the closing contradiction with `lem:two-input` in existential form

* `hris_of_rises`: "If `d = 2m`, the rises are exactly `0, m`": every rise `0 < r < d` is a multiple
  of `μ` (`every rise has m ∣ r`) and `μ` is a rise, so the permanent rises of the periodic walk are
  exactly the multiples of `μ`.
* `d2m_strip_tmpl'`, `d2m_false'`: `d2m_strip_tmpl`, `d2m_false` with the hypothesis on `Λ` for the two
  rotated solves in the form `∃ L, IsPaddedInverse … L (qCols …) (qRows …) ∧ ∀ k j, … = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries

theorem isRise_add_mul {W : ℕ → ℤ} {d : ℕ} {M : ℤ} (hper : ∀ n, W (n + d) = W n + M) (k q : ℕ) :
    IsRise W (k + q * d) ↔ IsRise W k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k + (q + 1) * d = (k + q * d) + d by ring, isRise_add_period hper, ih]

theorem hris_of_rises {d μ : ℕ} (A B : Finset ℕ) (hd : d = 2 * μ) (hμ : 0 < μ)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (h1 : ∀ r, 0 < r → r < d → IsRise (walkW d A B) r → μ ∣ r)
    (h2 : IsRise (walkW d A B) μ) : ∀ k, IsRise (walkW d A B) k ↔ μ ∣ k := by
  have hd0 : 0 < d := by omega
  have hper := walkW_add_period d A B hd0
  have h0 : IsRise (walkW d A B) 0 :=
    zero_isRise (walkW_zero d A B) (walkW_pos_of_first d A B hd0 hfirst)
  intro k
  have hk : k = k % d + (k / d) * d := by
    have := Nat.mod_add_div k d
    rw [mul_comm] at this; omega
  have hdvd : μ ∣ d := ⟨2, by omega⟩
  constructor
  · intro hr
    have hr0 : IsRise (walkW d A B) (k % d) := by
      rw [hk] at hr
      exact (isRise_add_mul hper _ _).1 hr
    by_cases hz : k % d = 0
    · have : d ∣ k := Nat.dvd_of_mod_eq_zero hz
      exact hdvd.trans this
    · have hlt := Nat.mod_lt k hd0
      have := h1 _ (Nat.pos_of_ne_zero hz) hlt hr0
      have h4 : μ ∣ (k / d) * d := Dvd.dvd.mul_left hdvd _
      rw [hk]
      exact dvd_add this h4
  · intro hμk
    have hlt := Nat.mod_lt k hd0
    have hμr : μ ∣ k % d := by
      have h4 : μ ∣ (k / d) * d := Dvd.dvd.mul_left hdvd _
      have : k % d = k - (k / d) * d := by omega
      rw [this]
      exact Nat.dvd_sub hμk h4
    have hr0 : IsRise (walkW d A B) (k % d) := by
      obtain ⟨c, hc⟩ := hμr
      rcases Nat.lt_or_ge c 2 with h | h
      · interval_cases c
        · rw [show k % d = 0 by omega]; exact h0
        · rw [show k % d = μ by omega]; exact h2
      · nlinarith
    rw [hk]
    exact (isRise_add_mul hper _ _).2 hr0

/-- `d2m_strip_tmpl` with the hypothesis on `Λ` in existential form. -/
theorem d2m_strip_tmpl' {m g d μ : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : d = 2 * μ) (hμ : 0 < μ) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hris : ∀ k, IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) k ↔ μ ∣ k)
    (hlam : ∀ r, (r = 0 ∨ r = μ) →
      ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
        IsPaddedInverse (phaseMat (m + 1) jtSeries) L
          (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
          (qRows d (StripMasks S d).2 m r (m + 1)) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
          lamEnt (cycProj S.L jtSeries S.û)
            (cycProj L jtSeries (cycSig L jtSeries ⟨0, hp⟩)) k j = 0) :
    StripTmpl S μ := by
  have hd0 : 0 < d := by omega
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hμm : μ ≤ m + 1 := by omega
  obtain ⟨L0, hL0, hl0⟩ := hlam 0 (Or.inl rfl)
  obtain ⟨Lμ, hLμ, hlμ⟩ := hlam μ (Or.inr rfl)
  have hagree : ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
      coeff k (cycApply (cycProj L0 jtSeries (cycSig L0 jtSeries ⟨0, Nat.succ_pos m⟩)) (X ^ j)) =
        coeff k (cycApply (cycProj Lμ jtSeries (cycSig Lμ jtSeries ⟨0, Nat.succ_pos m⟩))
          (X ^ j)) := by
    intro k j hk hkj hj
    have e0 := hl0 k j hk hkj hj
    have eμ := hlμ k j hk hkj hj
    unfold lamEnt at e0 eμ
    rw [map_sub, sub_eq_zero] at e0 eμ
    rw [← e0, ← eμ]
  have hm := d2m_masks d (StripMasks S d).1 (StripMasks S d).2 hμ hμm hd0 hfirst hris L0 Lμ hL0
    hLμ hagree
  exact d2m_tmpl S hd hμ hfirst hris
    (invariant_of_sector hd hμ _ (fun k hk => (hm k hk).1))
    (invariant_of_sector hd hμ _ (fun k hk => (hm k hk).2))

/-- **`d = 2m` is impossible** under the minimality of `eq:private-fixed`. -/
theorem d2m_false' {m g d μ : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : d = 2 * μ) (hμ : 0 < μ) (hgμ : g ∣ μ) (hdp : d ∣ m + 1)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hris : ∀ k, IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) k ↔ μ ∣ k)
    (hlam : ∀ r, (r = 0 ∨ r = μ) →
      ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
        IsPaddedInverse (phaseMat (m + 1) jtSeries) L
          (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
          (qRows d (StripMasks S d).2 m r (m + 1)) ∧
        ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
          lamEnt (cycProj S.L jtSeries S.û)
            (cycProj L jtSeries (cycSig L jtSeries ⟨0, hp⟩)) k j = 0)
    (hmin : ∀ c : ℕ, g ∣ c → c ∣ d → c < d →
      ¬ eLev g (cycProj S.L jtSeries S.û) ((c : ℤ) - 2) ∣ c) : False :=
  tmpl_contradicts_min hp S hμ hgμ ⟨2, by omega⟩ hdp (by omega)
    (d2m_strip_tmpl' hp S hd hμ (hgμ.trans ⟨2, by omega⟩) hdp hfirst hris hlam) hmin

end SkewRestorationClock.Compensation
