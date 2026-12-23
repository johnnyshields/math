/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedAbs3.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedAbs2

/-!
# `lem:signed`, the blue level is regular

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "It remains to consider `g` at residues `0, η` when `η ≠ 0` and the
second bracket vanishes. [...] By `eq:generate` the list is constant, and reflection gives the
opposite class.  If `η = 0`, only the permitted simultaneous exception was left."

`SignedEnv.g_grid`: `g` repeats under `q` on the grid class `w` when `s ≢ 3 w`; `SignedEnv.g_regular`:
`g (x + q) = g x` unless `x ≡ w` and `s ≡ 3 w (mod q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] [CharZero K] {p q : ℕ}

theorem class_const {F : ℤ → K} {q : ℕ} {y₀ : ℤ} (h : ∀ k : ℤ, F (y₀ + k * q + q) = F (y₀ + k * q))
    {z : ℤ} (hz : z ≡ y₀ [ZMOD q]) : F z = F y₀ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hz.symm
  have hzk : z = y₀ + k * q := by linarith
  have hstep : ∀ k : ℤ, F (y₀ + (k + 1) * q) = F (y₀ + k * q) := fun k => by
    rw [show y₀ + (k + 1) * q = y₀ + k * q + q by ring]; exact h k
  have := per_add_mul (F := fun k : ℤ => F (y₀ + k * q)) (c := 1) hstep 0 k
  rw [hzk]; simpa using this

theorem SignedEnv.g_grid (E : SignedEnv K p q) (h3 : ¬ E.s ≡ 3 * E.w [ZMOD q]) {i : ℤ}
    (hi : i ≡ E.w [ZMOD q]) : E.g (i + q) = E.g i := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast E.hq
  rcases (E.grid hi).2 with h | hbr
  · exact h
  have hmodd : ∀ (a m : ℤ), (q : ℤ) ∣ m → a + m ≡ a [ZMOD q] := fun a m hm =>
    Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hm)
  have hgrid : ∀ m : ℤ, (q : ℤ) ∣ m → E.hh + m ≡ E.w [ZMOD q] := fun m hm =>
    (hmodd E.hh m hm).trans E.hhh
  have hs2 : E.s - 2 * E.w ≡ E.s - 2 * E.w [ZMOD q] := Int.ModEq.refl _
  have hlcl : ¬ E.s - 2 * E.w ≡ E.w [ZMOD q] := by
    intro h; apply h3
    have := h.add (Int.ModEq.refl (2 * E.w))
    rw [show E.s - 2 * E.w + 2 * E.w = E.s by ring, show E.w + 2 * E.w = 3 * E.w by ring] at this
    exact this
  -- A vanishes on the reflection class
  have hAl : E.A (E.s - 2 * E.w) = 0 := by
    have h1 := hbr E.w
    rw [E.A_w, zero_add] at h1
    have : E.s - 2 * E.w ≡ E.s - i - E.w [ZMOD q] := by
      have := ((Int.ModEq.refl E.s).sub hi).sub (Int.ModEq.refl E.w)
      rw [show E.s - E.w - E.w = E.s - 2 * E.w by ring] at this
      exact this.symm
    rw [per_eq_of_modEq E.hA this]; exact h1
  have hβ0 : E.s ≡ 2 * E.w + E.b [ZMOD q] → E.β E.w + E.β (E.s - 2 * E.w) = 0 := by
    intro h
    have h1 : E.s - 2 * E.w ≡ E.b [ZMOD q] := by
      have := h.sub (Int.ModEq.refl (2 * E.w))
      rw [show 2 * E.w + E.b - 2 * E.w = E.b by ring] at this
      exact this
    have h2 := E.hβskew E.w
    rw [show E.w + E.b - E.w = E.b by ring] at h2
    rw [per_eq_of_modEq E.hβ h1, h2]; ring
  have hfi : ∀ i' : ℤ, i' ≡ E.w [ZMOD q] →
      E.f i' * (E.β E.w + E.β (E.s - 2 * E.w)) = E.f E.hh * (E.β E.w + E.β (E.s - 2 * E.w)) := by
    intro i' hi'
    by_cases hs : E.s ≡ 2 * E.w + E.b [ZMOD q]
    · rw [hβ0 hs]; ring
    · have hper : ∀ y, E.f (y + q) = E.f y := fun y => E.f_regular y (fun h => hs h.2)
      rw [per_eq_of_modEq hper (hi'.trans E.hhh.symm)]
  have hfl : ∀ l : ℤ, l ≡ E.s - 2 * E.w [ZMOD q] →
      E.f l * (E.β E.w + E.β E.w) = E.f (E.s - 2 * E.hh) * (E.β E.w + E.β E.w) := by
    intro l hl
    have hc : E.s - 2 * E.hh ≡ E.s - 2 * E.w [ZMOD q] := by
      have := (Int.ModEq.refl E.s).sub (E.hhh.mul_left 2)
      exact this
    have hnotg : ∀ y : ℤ, y ≡ E.s - 2 * E.w [ZMOD q] → ¬ y ≡ E.w [ZMOD q] := fun y hy h =>
      hlcl (hy.symm.trans h)
    have := class_const (F := E.f) (y₀ := E.s - 2 * E.hh) (q := q)
      (fun k => E.f_regular _ (fun h => hnotg _ (((hmodd _ _ (dvd_mul_of_dvd_right (dvd_refl _) k)).trans hc)) h.1)) (z := l) (hl.trans hc.symm)
    rw [this]
  have hLowC : ∀ m : ℤ, 0 ≤ m → m ≤ E.x → LowRep p E.Λ (E.hh + m) := fun m hm0 hm1 =>
    ⟨E.hh + m, Int.ModEq.refl _, by have := E.hhΛ.1; omega, by have := E.hhΛ.2; omega⟩
  have hE' : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m →
      (LowRep p E.Λ (E.hh + n) ∨ LowRep p E.Λ (E.hh + m)) →
      tripleE E.f E.g E.Θ E.β (E.hh + n) (E.hh + m) (E.s - (E.hh + n) - (E.hh + m)) =
        E.Rf (E.hh % q) (E.hh % q) := by
    intro n m hn hm hlow
    have hl : E.s - (E.hh + n) - (E.hh + m) ≡ E.s - 2 * E.w [ZMOD q] := by
      have := ((Int.ModEq.refl E.s).sub (hgrid n hn)).sub (hgrid m hm)
      simpa [two_mul, sub_sub] using this
    rw [E.hE_low _ _ (fun h => hlcl (hl.symm.trans h.2.2))
      (by rcases hlow with h | h; exacts [Or.inl h, Or.inr (Or.inl h)])]
    obtain ⟨a, ha⟩ := hn
    obtain ⟨b, hb⟩ := hm
    rw [ha, hb, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left]
  have hlow0 : LowRep p E.Λ (E.hh + 0) := hLowC 0 le_rfl E.hx0.le
  have hT := two_grid_T (K := K) E.hA E.hβ E.hhh E.hΘ E.hgref hlcl hAl hfi hfl
    (fun m => LowRep p E.Λ (E.hh + m)) hE' hlow0
  have hconst := two_grid_const E.hp E.hqp E.hxq (fun m => E.g (E.hh + m)) (fun n => E.Θ (E.hh + n))
    (fun m => by simpa [add_assoc] using E.hgp (E.hh + m)) ⟨E.hx0, E.hxp, E.hθx⟩
    (fun m => LowRep p E.Λ (E.hh + m))
    (fun n m hn hm hl => by simpa using hT n m hn hm hl) hlow0 (hLowC E.x E.hx0.le le_rfl)
    (fun m hm0 hm1 => hLowC m hm0 (by
      have : (Int.gcd E.x p : ℤ) ≤ E.x := Int.le_of_dvd E.hx0 (Int.gcd_dvd_left E.x p)
      omega)) E.hgen
  have hi' : (q : ℤ) ∣ i - E.hh := by
    have h1 := Int.modEq_iff_dvd.mp E.hhh
    have h2 := Int.modEq_iff_dvd.mp hi
    have : i - E.hh = (E.w - E.hh) - (E.w - i) := by ring
    rw [this]; exact dvd_sub h1 h2
  have h1 := hconst (i - E.hh) hi'
  have h2 := hconst (i - E.hh + q) (dvd_add hi' (dvd_refl _))
  simp only [add_zero] at h1 h2
  rw [show E.hh + (i - E.hh) = i by ring] at h1
  rw [show E.hh + (i - E.hh + q) = i + q by ring] at h2
  rw [h1, h2]

/-- **The blue level is regular**: `g (x + q) = g x` unless `x ≡ w` and `s ≡ 3 w (mod q)`. -/
theorem SignedEnv.g_regular (E : SignedEnv K p q) (x : ℤ)
    (hx : ¬ (x ≡ E.w [ZMOD q] ∧ E.s ≡ 3 * E.w [ZMOD q])) : E.g (x + q) = E.g x := by
  have hmq : ∀ a : ℤ, a - q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  by_cases h3 : E.s ≡ 3 * E.w [ZMOD q]
  · have hxg : ¬ x ≡ E.w [ZMOD q] := fun h => hx ⟨h, h3⟩
    refine E.g_period_off hxg (fun h => hxg ?_)
    have h4 : E.s - 2 * E.w ≡ E.w [ZMOD q] := by
      have := h3.sub (Int.ModEq.refl (2 * E.w))
      rw [show 3 * E.w - 2 * E.w = E.w by ring] at this
      exact this
    exact h.trans h4
  · by_cases hxg : x ≡ E.w [ZMOD q]
    · exact E.g_grid h3 hxg
    · by_cases hxs : x ≡ E.s - 2 * E.w [ZMOD q]
      · -- the partner is gridded
        have hy : E.s - E.hh - x ≡ E.w [ZMOD q] := by
          have := ((Int.ModEq.refl E.s).sub E.hhh).sub hxs
          rw [show E.s - E.w - (E.s - 2 * E.w) = E.w by ring] at this
          exact this
        have hyq := E.g_grid h3 ((hmq _).trans hy)
        rw [sub_add_cancel] at hyq
        have e1 := E.hgref (x + q)
        have e2 := E.hgref x
        rw [show E.s - E.hh - (x + q) = E.s - E.hh - x - q by ring] at e1
        linear_combination hyq - e2 + e1
      · exact E.g_period_off hxg hxs

end SkewRestorationClock.Domino
