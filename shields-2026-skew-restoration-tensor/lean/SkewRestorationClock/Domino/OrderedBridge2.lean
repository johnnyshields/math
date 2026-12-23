/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedBridge2.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedBridge1

/-!
# The higher terms of `eq:ordered-terms` repeat under translation of `j` by `q`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): "If `s ≢ w (mod q)`, the red list is periodic everywhere.  Only `c_t(j)` can
then vary ... Suppose instead that `s ≡ w`.  Then `t - T = h - s` is a positive multiple of `q`.
At reach `t ≥ q` every residue meets a missing-end zero."

`sixTerm_periodic`: for reaches `s, t` with `s + t = h + T`, `t > T` regularity of the lists
`Z_{-s}`, `C_{-t}`, `C̃_{-t}`, `C'_{-t}`, the output `j + ℓ - h - T` not `≡ 0`, and not
(`j ≡ w` and `T ≡ w`), the summand `sixTerm` at `j + q` equals the one at `j`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem periodic_int {K : Type*} {q : ℕ} {f : ℤ → K} (hf : ∀ y, f (y + q) = f y) (y k : ℤ) :
    f (y + q * k) = f y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show y + q * ((i : ℤ) + 1) = (y + q * i) + q by ring, hf, ih]
  | pred i ih =>
    have h1 := hf (y + q * (-(i : ℤ) - 1))
    rw [show y + q * (-(i : ℤ) - 1) + q = y + q * (-(i : ℤ)) by ring, ih] at h1
    exact h1.symm

variable {q w : ℕ}

theorem sixTerm_periodic (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (s t ℓ j h T : ℤ) (hst : s + t = h + T) (hhw : (h : ZMod q) = w)
    (hZ : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = s) → Lv p Z s (y + q) = Lv p Z s y)
    (hC : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p C t (y + q) = Lv p C t y)
    (hCt : ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) → Lv p Ct t (y + q) = Lv p Ct t y)
    (hVan : (s : ZMod q) = w → ∀ y : ℤ, ¬ ((y : ZMod q) = w ∧ (y : ZMod q) = t) →
      Lv p Ct t y = 0)
    (hGood : ((j + ℓ - h - T : ℤ) : ZMod q) ≠ 0)
    (hG1 : ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w)) :
    sixTerm p Z C Ct Cp s t ℓ (j + q) = sixTerm p Z C Ct Cp s t ℓ j := by
  have hst' : (s : ZMod q) + t = h + T := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod q) hst
  have hGood' : (j : ZMod q) + ℓ - h - T ≠ 0 := by exact_mod_cast hGood
  -- the two arguments with fixed output are not simultaneous
  have hy1 : Lv p Z s (j + q + ℓ - t) = Lv p Z s (j + ℓ - t) := by
    have := hZ (j + ℓ - t) (by
      rintro ⟨-, h2⟩
      apply hGood'
      push_cast at h2
      linear_combination h2 + hst')
    rw [show j + ℓ - t + (q : ℤ) = j + q + ℓ - t by ring] at this
    exact this
  have hy2 : Lv p Ct t (j + q + ℓ - s) = Lv p Ct t (j + ℓ - s) := by
    have := hCt (j + ℓ - s) (by
      rintro ⟨-, h2⟩
      apply hGood'
      push_cast at h2
      linear_combination h2 + hst')
    rw [show j + ℓ - s + (q : ℤ) = j + q + ℓ - s by ring] at this
    exact this
  unfold sixTerm
  rw [hy1, hy2]
  by_cases hEt : (j : ZMod q) = w ∧ (j : ZMod q) = t
  · -- `c_t(j)` may vary; its two coefficients agree because `z_s` is periodic everywhere
    have hsw : (s : ZMod q) ≠ w := by
      intro hs
      apply hG1
      refine ⟨hEt.1, ?_⟩
      linear_combination (-1 : ZMod q) * hst' + hs - hEt.2 + hEt.1 - hhw
    have hZall : ∀ y : ℤ, Lv p Z s (y + q) = Lv p Z s y := fun y =>
      hZ y (fun hh => hsw (hh.2.symm.trans hh.1))
    have hdvd : (q : ℤ) ∣ j - t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination hEt.2
    obtain ⟨k, hk⟩ := hdvd
    have hzz : Lv p Z s (j + ℓ - t) = Lv p Z s ℓ := by
      rw [show j + ℓ - t = ℓ + q * k by linarith]
      exact periodic_int hZall ℓ k
    have hEs : ¬ ((j : ZMod q) = w ∧ (j : ZMod q) = s) := fun hh => hsw (hh.2.symm.trans hh.1)
    rw [hzz, hZ j hEs]
    ring
  · rw [hC j hEt]
    by_cases hEs : (j : ZMod q) = w ∧ (j : ZMod q) = s
    · have hs : (s : ZMod q) = w := hEs.2.symm.trans hEs.1
      have hTw : (T : ZMod q) ≠ w := fun hh => hG1 ⟨hEs.1, hh⟩
      have h1 : Lv p Ct t ℓ = 0 := by
        apply hVan hs
        rintro ⟨h1, h2⟩
        apply hTw
        linear_combination (-1 : ZMod q) * hst' + hs - h2 + h1 - hhw
      have h2 : Lv p Ct t (j + ℓ - s) = 0 := by
        apply hVan hs
        rintro ⟨-, h2⟩
        apply hGood'
        push_cast at h2
        linear_combination h2 + hst'
      rw [h1, h2]
      ring
    · rw [hZ j hEs]

end SkewRestorationClock.Domino
