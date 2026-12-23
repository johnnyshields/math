/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedLead1.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedBridge2

/-!
# The higher terms of `eq:ordered-terms` at inputs `j ≢ w` with output `0 (mod q)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).  `sixTerm_periodic` covers the outputs `i ≢ 0 (mod q)`.  At an input
`j ≢ w` whose output is `0 (mod q)` the entry `c̃_t(j + ℓ - s)` (reach `t ≡ w`) is a simultaneous
value and need not repeat, but it is multiplied by `z_s(ℓ) + z_s(j)`, which vanishes by the skew
reflection of the red level `Z_{-s}` (the two inputs sum to `w + s` modulo `q`, and the class of
`j` is not simultaneous, so the lifts of `j` and the reflected input agree).

* `periodic_cls`: a list repeating under `y ↦ y + q` on one residue class is constant on it.
* `refl_pair`: `z_s(ℓ) + z_s(j) = 0` when `t ≡ w`, `j ≢ w`, `j + ℓ ≡ h + T (mod q)`.
* `sixTerm_periodic_ext`: `sixTerm (j + q) = sixTerm j` at such inputs.
* `sixTerm_periodic_good`: the two cases together, for every input `j` with
  `¬ (j ≡ w ∧ T ≡ w)` and `¬ (j ≡ w ∧ j + ℓ ≡ h + T)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

theorem periodic_cls {K : Type*} {f : ℤ → K} {c : ZMod q}
    (hf : ∀ y : ℤ, (y : ZMod q) = c → f (y + q) = f y) (y k : ℤ) (hy : (y : ZMod q) = c) :
    f (y + q * k) = f y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hc : ((y + q * i : ℤ) : ZMod q) = c := by push_cast; simpa using hy
    rw [show y + q * ((i : ℤ) + 1) = (y + q * i) + q by ring, hf _ hc, ih]
  | pred i ih =>
    have hc : ((y + q * (-(i : ℤ) - 1) : ℤ) : ZMod q) = c := by push_cast; simpa using hy
    have h1 := hf (y + q * (-(i : ℤ) - 1)) hc
    rw [show y + q * (-(i : ℤ) - 1) + q = y + q * (-(i : ℤ)) by ring, ih] at h1
    exact h1.symm

/-- Skew reflection of the red level `Z_{-s}`: for `t ≡ w`, `j ≢ w` and `j + ℓ ≡ h + T`, the
entries at `ℓ` and at `j` are negatives of each other. -/
theorem refl_pair (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (s t ℓ j h T : ℤ)
    (hst : s + t = h + T) (ht : (t : ZMod q) = w)
    (hjw : (j : ZMod q) ≠ w) (hout : ((j + ℓ - h - T : ℤ) : ZMod q) = 0)
    (hZ : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = s) → Lv p Z s (y + q) = Lv p Z s y)
    (hRefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + s [ZMOD p] → Lv p Z s a = - Lv p Z s b) :
    Lv p Z s ℓ + Lv p Z s j = 0 := by
  have hst' : (s : ZMod q) + t = h + T := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hst
  have hout' : (j : ZMod q) + ℓ - h - T = 0 := by exact_mod_cast hout
  set j' : ℤ := (w : ℤ) + s - ℓ with hj'
  have hcls : (j' : ZMod q) = j := by
    rw [hj']; push_cast
    linear_combination (-1 : ZMod q) * hout' + hst' - ht
  have hdvd : (q : ℤ) ∣ j - j' := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcls, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hfun : ∀ y : ℤ, (y : ZMod q) = (j : ZMod q) → Lv p Z s (y + q) = Lv p Z s y := by
    intro y hy
    apply hZ
    rintro ⟨h1, -⟩
    exact hjw (hy.symm.trans h1)
  have e1 : Lv p Z s j = Lv p Z s j' := by
    rw [show j = j' + q * k by linarith]
    exact periodic_cls hfun j' k hcls
  have hsum : ℓ + j' = (w : ℤ) + s := by rw [hj']; ring
  have e2 := hRefl ℓ j' (by
    change (ℓ + j') % (p : ℤ) = ((w : ℤ) + s) % p
    rw [hsum])
  rw [e2, e1]; ring

theorem sixTerm_periodic_ext (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (s t ℓ j h T : ℤ) (hst : s + t = h + T)
    (hZ : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = s) → Lv p Z s (y + q) = Lv p Z s y)
    (hC : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p C t (y + q) = Lv p C t y)
    (hCt : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p Ct t (y + q) = Lv p Ct t y)
    (hVanC : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p C t y = 0)
    (hVanCp : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p Cp t y = 0)
    (hRefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + s [ZMOD p] → Lv p Z s a = - Lv p Z s b)
    (hjw : (j : ZMod q) ≠ w) (hout : ((j + ℓ - h - T : ℤ) : ZMod q) = 0) :
    sixTerm p Z C Ct Cp s t ℓ (j + q) = sixTerm p Z C Ct Cp s t ℓ j := by
  have hst' : (s : ZMod q) + t = h + T := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hst
  have hout' : (j : ZMod q) + ℓ - h - T = 0 := by exact_mod_cast hout
  have hjw' : ((j + q : ℤ) : ZMod q) ≠ w := by
    push_cast; rw [ZMod.natCast_self, add_zero]; exact hjw
  have hCj : Lv p C t (j + q) = Lv p C t j := hC j (fun hh => hjw hh.1)
  have hZj : Lv p Z s (j + q) = Lv p Z s j := hZ j (fun hh => hjw hh.1)
  have hy1 : (s : ZMod q) ≠ w → Lv p Z s (j + q + ℓ - t) = Lv p Z s (j + ℓ - t) := by
    intro hs
    have := hZ (j + ℓ - t) (by
      rintro ⟨h1, h2⟩
      apply hs
      push_cast at h1 h2
      linear_combination h1 - h2)
    rw [show j + ℓ - t + (q : ℤ) = j + q + ℓ - t by ring] at this
    exact this
  have hy2 : (t : ZMod q) ≠ w → Lv p Ct t (j + q + ℓ - s) = Lv p Ct t (j + ℓ - s) := by
    intro ht
    have := hCt (j + ℓ - s) (by
      rintro ⟨h1, h2⟩
      apply ht
      push_cast at h1 h2
      linear_combination h1 - h2)
    rw [show j + ℓ - s + (q : ℤ) = j + q + ℓ - s by ring] at this
    exact this
  unfold sixTerm
  by_cases ht : (t : ZMod q) = w
  · -- the entry `c̃_t(j + ℓ - s)` may vary; its coefficient vanishes by reflection
    have r1 := refl_pair Z s t ℓ j h T hst ht hjw hout hZ hRefl
    have key : Lv p Z s ℓ * Lv p Ct t (j + q + ℓ - s) + Lv p Ct t (j + q + ℓ - s) * Lv p Z s j
        = 0 ∧ Lv p Z s ℓ * Lv p Ct t (j + ℓ - s) + Lv p Ct t (j + ℓ - s) * Lv p Z s j = 0 := by
      constructor
      · calc _ = Lv p Ct t (j + q + ℓ - s) * (Lv p Z s ℓ + Lv p Z s j) := by ring
          _ = 0 := by rw [r1, mul_zero]
      · calc _ = Lv p Ct t (j + ℓ - s) * (Lv p Z s ℓ + Lv p Z s j) := by ring
          _ = 0 := by rw [r1, mul_zero]
    by_cases hs : (s : ZMod q) = w
    · have hv1 : Lv p C t (j + q) = 0 := hVanC hs _ (fun hh => hjw' hh.1)
      have hv2 : Lv p C t j = 0 := hVanC hs _ (fun hh => hjw hh.1)
      have hv3 : Lv p Cp t ℓ = 0 := by
        apply hVanCp hs
        rintro ⟨h1, h2⟩
        apply hjw
        linear_combination hout' - hst' - h1 + hs + ht
      rw [hv1, hv2, hv3, hZj]
      linear_combination -key.1 + key.2
    · rw [hCj, hZj, hy1 hs]
      linear_combination -key.1 + key.2
  · by_cases hs : (s : ZMod q) = w
    · have hv1 : Lv p C t (j + q) = 0 := hVanC hs _ (fun hh => hjw' hh.1)
      have hv2 : Lv p C t j = 0 := hVanC hs _ (fun hh => hjw hh.1)
      have hv3 : Lv p Cp t ℓ = 0 := by
        apply hVanCp hs
        rintro ⟨h1, h2⟩
        apply ht
        linear_combination h1 - h2
      rw [hv1, hv2, hv3, hy2 ht, hZj]
      ring
    · rw [hCj, hZj, hy1 hs, hy2 ht]

/-- **The higher terms repeat under `j ↦ j + q`** at every input `j` that is neither on the
simultaneous column (`j ≡ w`, `T ≡ w`) nor, for `j ≡ w`, on output `0 (mod q)`. -/
theorem sixTerm_periodic_good (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (s t ℓ j h T : ℤ) (hst : s + t = h + T) (hhw : (h : ZMod q) = w)
    (hZ : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = s) → Lv p Z s (y + q) = Lv p Z s y)
    (hC : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p C t (y + q) = Lv p C t y)
    (hCt : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p Ct t (y + q) = Lv p Ct t y)
    (hVanC : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p C t y = 0)
    (hVanCt : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p Ct t y = 0)
    (hVanCp : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p Cp t y = 0)
    (hRefl : ∀ a b : ℤ, a + b ≡ (w : ℤ) + s [ZMOD p] → Lv p Z s a = - Lv p Z s b)
    (hG1 : ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w))
    (hG2 : ¬ ((j : ZMod q) = w ∧ ((j + ℓ - h - T : ℤ) : ZMod q) = 0)) :
    sixTerm p Z C Ct Cp s t ℓ (j + q) = sixTerm p Z C Ct Cp s t ℓ j := by
  by_cases hjw : (j : ZMod q) = w
  · exact sixTerm_periodic Z C Ct Cp s t ℓ j h T hst hhw hZ hC hCt hVanCt
      (fun hh => hG2 ⟨hjw, hh⟩) hG1
  · by_cases hout : ((j + ℓ - h - T : ℤ) : ZMod q) = 0
    · exact sixTerm_periodic_ext Z C Ct Cp s t ℓ j h T hst hZ hC hCt hVanC hVanCp hRefl hjw hout
    · exact sixTerm_periodic Z C Ct Cp s t ℓ j h T hst hhw hZ hC hCt hVanCt hout hG1

end SkewRestorationClock.Domino
