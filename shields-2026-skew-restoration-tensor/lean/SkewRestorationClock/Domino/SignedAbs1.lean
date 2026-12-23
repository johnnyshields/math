/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedAbs1.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedEnv

/-!
# `lem:signed`, the red level is regular

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Therefore `f(i)` is constant there unless `ψ = 0`, when an exception
is allowed.  Reflection supplies the class `ψ` if nonzero.  This proves the red assertion."

`SignedEnv.nongrid` (the outputs of `signed_generic` at the nongridded classes),
`SignedEnv.grid` (`grid_regular`), and `SignedEnv.f_regular`: `f(x + q) = f(x)` unless `x ≡ w` and
`s ≡ 2w + b (mod q)` (the simultaneous class of the red level).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] [CharZero K] {p q : ℕ}

theorem SignedEnv.A_w (E : SignedEnv K p q) : E.A E.w = 0 := by
  have h := E.hAodd E.w
  rw [show 2 * E.w - E.w = E.w by ring] at h
  have : (2 : K) * E.A E.w = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- The outputs of `signed_generic` at a nongridded class. -/
theorem SignedEnv.nongrid (E : SignedEnv K p q) {y : ℤ} (hy : ¬ y ≡ E.w [ZMOD q]) :
    (E.f (y + q) = E.f y ∨ E.s - y ≡ E.w + E.b [ZMOD q]) ∧
      (E.g (y + q) = E.g y ∨ ∀ z, E.A (z + (E.s - y - 2 * E.w)) = E.A z) := by
  have hqp' : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  refine signed_generic (R := E.Rf) E.hq hqp' E.hp E.hfp E.hgp E.hA E.hβ E.hΛ ?_ E.hβsum E.hAsum
    E.hdisj (lam := E.w + E.b) E.hβskew E.hβleast E.hAodd hy
  intro i j l hi hj hl hsum hni hnj hnl hlow
  have := E.hE i j l hi hj hl hsum (fun h => hni h.1) hlow
  unfold tripleE at this ⊢
  rw [E.hΘ i hni, E.hΘ j hnj, E.hΘ l hnl] at this
  exact this

/-- `grid_regular` for the data of the step. -/
theorem SignedEnv.grid (E : SignedEnv K p q) {i : ℤ} (hi : i ≡ E.w [ZMOD q]) :
    (E.f (i + q) = E.f i ∨ ∀ d, E.β d + E.β (E.s - i - d) = 0) ∧
      (E.g (i + q) = E.g i ∨ ∀ d, E.A d + E.A (E.s - i - d) = 0) := by
  refine grid_regular (lam := E.w + E.b) E.hq E.hp E.hqp E.hgp E.hA E.hβ E.hhh E.hΘ E.A_w
    (fun y hy => (E.nongrid hy).1) E.hβskew (fun y hy => (E.nongrid hy).2) E.hgref E.hβsum
    E.hAsum E.hdisj (LowRep p E.Λ) E.Rf ?_ E.hxq ?_ E.hθx ?_ hi
  · intro i j hi hj hl hlow
    exact E.hE_low i j (fun h => hj h.2.1) hlow
  · exact ⟨E.hh + E.x, Int.ModEq.refl _, by have := E.hhΛ.1; have := E.hx0; omega, E.hhΛ.2⟩
  · intro j hj0 hjg
    refine ⟨j, Int.ModEq.refl _, hj0, ?_⟩
    have h1 : (Int.gcd E.x p : ℤ) ≤ E.x := Int.le_of_dvd E.hx0 (Int.gcd_dvd_left E.x p)
    have := E.hhΛ
    omega

/-- If `β d + β (κ - d) = 0` for all `d` and `κ ≡ w + b`... the conclusion `κ ≡ w + b (mod q)`. -/
theorem SignedEnv.beta_kappa (E : SignedEnv K p q) {κ : ℤ} (h : ∀ d, E.β d + E.β (κ - d) = 0) :
    κ ≡ E.w + E.b [ZMOD q] := by
  have h2 : ∀ y, E.β (y + (κ - (E.w + E.b))) = E.β y := by
    intro y
    have h3 := h (E.w + E.b - y)
    rw [E.hβskew y] at h3
    rw [show κ - (E.w + E.b - y) = y + (κ - (E.w + E.b)) by ring] at h3
    linear_combination h3
  have h5 := E.hβleast _ h2
  exact Int.modEq_iff_dvd.mpr (by
    have : E.w + E.b - κ = -(κ - (E.w + E.b)) := by ring
    rw [this]; exact dvd_neg.mpr h5)

/-- **The red level is regular**: `f (x + q) = f x` unless `x ≡ w` and `s ≡ 2 w + b (mod q)`. -/
theorem SignedEnv.f_regular (E : SignedEnv K p q) (x : ℤ)
    (hx : ¬ (x ≡ E.w [ZMOD q] ∧ E.s ≡ 2 * E.w + E.b [ZMOD q])) : E.f (x + q) = E.f x := by
  have hmq : ∀ a : ℤ, a - q ≡ a [ZMOD q] := fun a => Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  -- regularity at a gridded point, when the simultaneous condition fails
  have hgrid : ∀ i : ℤ, i ≡ E.w [ZMOD q] → ¬ E.s ≡ 2 * E.w + E.b [ZMOD q] →
      E.f (i + q) = E.f i := by
    intro i hi hs
    rcases (E.grid hi).1 with h | h
    · exact h
    · exfalso
      have := E.beta_kappa h
      apply hs
      have h1 : E.s - i ≡ E.w + E.b [ZMOD q] := this
      have h2 := h1.add hi
      rw [show E.s - i + i = E.s by ring] at h2
      rw [show E.w + E.b + E.w = 2 * E.w + E.b by ring] at h2
      exact h2
  by_cases hxg : x ≡ E.w [ZMOD q]
  · exact hgrid x hxg (fun hs => hx ⟨hxg, hs⟩)
  · rcases (E.nongrid hxg).1 with h | h
    · exact h
    · -- the partner of x under the reflection is gridded
      have hs : ¬ E.s ≡ 2 * E.w + E.b [ZMOD q] := by
        intro hs
        apply hxg
        have h1 : E.s - x ≡ E.w + E.b [ZMOD q] := h
        have : x ≡ E.s - (E.w + E.b) [ZMOD q] := by
          have := (Int.ModEq.refl E.s).sub h1
          rw [show E.s - (E.s - x) = x by ring] at this
          exact this
        refine this.trans ?_
        have := hs.sub (Int.ModEq.refl (E.w + E.b))
        rw [show 2 * E.w + E.b - (E.w + E.b) = E.w by ring] at this
        exact this
      have hy : E.s - E.b - x ≡ E.w [ZMOD q] := by
        have h1 : E.s - x ≡ E.w + E.b [ZMOD q] := h
        have := h1.sub_right E.b
        rw [show E.s - x - E.b = E.s - E.b - x by ring, show E.w + E.b - E.b = E.w by ring] at this
        exact this
      have hyq := hgrid (E.s - E.b - x - q) ((hmq _).trans hy) hs
      rw [sub_add_cancel] at hyq
      have e1 := E.hfref (x + q)
      have e2 := E.hfref x
      rw [show E.s - E.b - (x + q) = E.s - E.b - x - q by ring] at e1
      linear_combination hyq - e2 + e1

end SkewRestorationClock.Domino
