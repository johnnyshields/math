/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mTemplate
import SkewRestorationClock.Compensation.Comp2QrSel
import SkewRestorationClock.Domino.PrivateCost

/-!
# `d = 2m`: a template at `m`

`prop:private-period`, the case `d = 2m`: with the permanent rises of the union exactly the
multiples of `m` (that is, `0` and `m` modulo `d`) and the conclusion of `lem:two-input` for both
`Q_0` and `Q_m` (`Λ(k, j) = 0` for `0 < k ≤ j < m`), the masks of the strip at `d` are `m`-periodic
and fold to a template at `m` (`StripTmpl S m`).  Smaller least periods are excluded by the minimality
of `eq:private-fixed`.

* `d2m_strip_tmpl`: `StripTmpl S μ`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Finset

open Classical

theorem invariant_of_sector {d μ : ℕ} (hd : d = 2 * μ) (hμ : 0 < μ) (X : Finset ℕ)
    (h : ∀ k, k < μ → (k % d ∈ X ↔ (μ + k) % d ∈ X)) : ∀ k, k % d ∈ X ↔ (k + μ) % d ∈ X := by
  intro k
  have hd0 : 0 < d := by omega
  have hk : k % d < d := Nat.mod_lt _ hd0
  have h1 : (k + μ) % d = (k % d + μ) % d := (Nat.mod_add_mod k d μ).symm
  rw [h1]
  by_cases hlt : k % d < μ
  · have := h (k % d) hlt
    rw [Nat.mod_mod] at this
    rw [add_comm (k % d) μ]
    exact this
  · push_neg at hlt
    have := h (k % d - μ) (by omega)
    have e1 : (k % d - μ) % d = k % d - μ := Nat.mod_eq_of_lt (by omega)
    have e2 : (μ + (k % d - μ)) % d = k % d := by
      rw [show μ + (k % d - μ) = k % d by omega]; exact Nat.mod_eq_of_lt hk
    have e3 : (k % d + μ) % d = k % d - μ := by
      rw [show k % d + μ = (k % d - μ) + d by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e1, e2] at this
    rw [e3]
    exact this.symm

/-- **`d = 2m`.**  With the rises of the union at the multiples of `μ` and `Λ(k, j) = 0` for
`0 < k ≤ j < μ` for the projections `Q_0`, `Q_μ` of the rotated, rise-suppressed solves, the strip
has a template at `μ`. -/
theorem d2m_strip_tmpl {m g d μ : ℕ} (hp : 0 < m + 1) (S : AnyStrip LambdaField (m + 1) jtSeries)
    (hd : d = 2 * μ) (hμ : 0 < μ) (hgd : g ∣ d) (hdp : d ∣ m + 1)
    (hJ : PrivJoint g d (cycProj S.L jtSeries S.û) ((d : ℤ) - 2))
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s)
    (hris : ∀ k, IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) k ↔ μ ∣ k)
    (hlam : ∀ r, (r = 0 ∨ r = μ) →
      ∀ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧,
        IsPaddedInverse (phaseMat (m + 1) jtSeries) L
          (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (m + 1))
          (qRows d (StripMasks S d).2 m r (m + 1)) →
        ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
          lamEnt (cycProj S.L jtSeries S.û)
            (cycProj L jtSeries (cycSig L jtSeries ⟨0, hp⟩)) k j = 0) :
    StripTmpl S μ := by
  have hd0 : 0 < d := by omega
  have hdle : d ≤ m + 1 := Nat.le_of_dvd hp hdp
  have hμm : μ ≤ m + 1 := by omega
  have hr0 : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) 0 := (hris 0).2 (dvd_zero _)
  have hrμ : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) μ := (hris μ).2 dvd_rfl
  obtain ⟨L0, hL0, -⟩ := exists_Qr_strip_sel hp S hd0 hgd hdp hJ hr0
  obtain ⟨Lμ, hLμ, -⟩ := exists_Qr_strip_sel hp S hd0 hgd hdp hJ hrμ
  have hagree : ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
      coeff k (cycApply (cycProj L0 jtSeries (cycSig L0 jtSeries ⟨0, Nat.succ_pos m⟩)) (X ^ j)) =
        coeff k (cycApply (cycProj Lμ jtSeries (cycSig Lμ jtSeries ⟨0, Nat.succ_pos m⟩))
          (X ^ j)) := by
    intro k j hk hkj hj
    have e0 := hlam 0 (Or.inl rfl) L0 hL0 k j hk hkj hj
    have eμ := hlam μ (Or.inr rfl) Lμ hLμ k j hk hkj hj
    unfold lamEnt at e0 eμ
    rw [map_sub, sub_eq_zero] at e0 eμ
    rw [← e0, ← eμ]
  have hm := d2m_masks d (StripMasks S d).1 (StripMasks S d).2 hμ hμm hd0 hfirst hris L0 Lμ hL0
    hLμ hagree
  exact d2m_tmpl S hd hμ hfirst hris
    (invariant_of_sector hd hμ _ (fun k hk => (hm k hk).1))
    (invariant_of_sector hd hμ _ (fun k hk => (hm k hk).2))

end SkewRestorationClock.Compensation
