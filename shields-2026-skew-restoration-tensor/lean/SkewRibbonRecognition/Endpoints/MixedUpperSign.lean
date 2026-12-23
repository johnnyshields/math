-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/MixedUpperSign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/MixedUpperSign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/MixedUpperSign.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The parity core of the mixed-upper sign restriction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:mixed-upper-sign`).

The proof of `ph:mixed-upper-sign` combines three ingredients: the finite recurrences of the
actual upper compiler on `0 ≤ x ≤ w`, the singleton height `C - R = 1` at `δ - 1`, and the parity
of the exponent `|X ∩ [β, s)| + |Y ∩ [t, y)|` of the sign ratio of the two cofactors.  This module
proves the arithmetic that turns the recurrences into the two strict inequalities between the
contacts, with the flag sets `X`, `Y` as finite sets of positions and the contacts `a = t_Ω`,
`b = s_Ω`.  The window sums are exposed as `win`, so that the evenness hypothesis can be supplied
by the cofactor sign theory directly in the form the paper states it.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Finset

/-- The `0/1` indicator of membership in a flag set. -/
def ind (S : Finset ℕ) (x : ℕ) : ℤ := if x ∈ S then 1 else 0

/-- The number of flags of `S` in the window `[a, a + δ)`. -/
def win (S : Finset ℕ) (a δ : ℕ) : ℤ := ∑ x ∈ Ico a (a + δ), ind S x

/-- The indicator of the two contacts `a`, `b`. -/
def contacts (a b x : ℕ) : ℤ := (if x = a then 1 else 0) + (if x = b then 1 else 0)

theorem win_eq_card (S : Finset ℕ) (a δ : ℕ) : win S a δ = ((S ∩ Ico a (a + δ)).card : ℤ) := by
  simp [win, ind, Finset.inter_comm]

theorem ind_le_one (S : Finset ℕ) (x : ℕ) : ind S x ≤ 1 := by unfold ind; split_ifs <;> omega

theorem ind_nonneg (S : Finset ℕ) (x : ℕ) : 0 ≤ ind S x := by unfold ind; split_ifs <;> omega

/-- A window of length `δ` slides along a recurrence `f (x + δ) = f x + g x` by the accumulated
defect. -/
theorem win_slide (f g : ℕ → ℤ) (δ w : ℕ) (hrec : ∀ x ≤ w, f (x + δ) = f x + g x) :
    ∀ a ≤ w + 1, ∑ x ∈ Ico a (a + δ), f x = ∑ x ∈ Ico 0 δ, f x + ∑ x ∈ range a, g x := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    have h := ih (by omega)
    have h1 : ∑ x ∈ Ico (a + 1) (a + 1 + δ), f x
        = ∑ x ∈ Ico a (a + δ), f x - f a + f (a + δ) := by
      have e1 : ∑ x ∈ Ico a (a + δ + 1), f x
          = ∑ x ∈ Ico a (a + δ), f x + f (a + δ) := Finset.sum_Ico_succ_top (by omega) _
      have e2 : ∑ x ∈ Ico a (a + δ + 1), f x
          = f a + ∑ x ∈ Ico (a + 1) (a + δ + 1), f x := Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have : a + 1 + δ = a + δ + 1 := by omega
      rw [this]; linarith
    rw [h1, h, Finset.sum_range_succ, hrec a (by omega)]
    ring

theorem sum_contacts (a b t : ℕ) :
    ∑ x ∈ range t, contacts a b x = (if a < t then 1 else 0) + (if b < t then 1 else 0) := by
  unfold contacts
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- `ph:mixed-upper-sign`, type `(d)`: the contacts `t_Ω = a < b = s_Ω` of the upper straddle the
central contact `t`.  The recurrences are those of the upper compiler on `0 ≤ x ≤ w`, `hCR` is
the singleton height `C - R = 1`, `hy` says `y = δ + t` is an actual column, and `heven` is the
parity of the exponent of the sign ratio of the two cofactors. -/
theorem mixed_sign_d (Xs Ys : Finset ℕ) (δ w a b β t : ℕ) (hab : a < b) (ht : t ≤ w)
    (hβ : β ≤ w)
    (hX : ∀ x ≤ w, x + δ ∈ Xs ↔ x ∈ Xs)
    (hY : ∀ x ≤ w, ind Ys (x + δ) = ind Ys x - contacts a b x)
    (hCR : win Ys 0 δ = win Xs 0 δ + 1)
    (hy : δ + t ∈ Ys)
    (heven : Even (win Xs β δ + win Ys t δ)) :
    a < t ∧ t < b := by
  have hXrec : ∀ x ≤ w, ind Xs (x + δ) = ind Xs x + 0 := by
    intro x hx; simp [ind, hX x hx]
  have hXw := win_slide (ind Xs) (fun _ => 0) δ w hXrec β (by omega)
  have hYw := win_slide (ind Ys) (fun x => - contacts a b x) δ w
    (fun x hx => by rw [hY x hx]; ring) t (by omega)
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at hXw hYw
  rw [sum_contacts] at hYw
  have hty := hY t ht
  rw [add_comm t δ] at hty
  have h1 : ind Ys (δ + t) = 1 := by simp [ind, hy]
  have hle := ind_le_one Ys t
  have hc : contacts a b t = 0 := by
    have := ind_nonneg Xs 0
    unfold contacts at *
    split_ifs at * <;> omega
  have hta : t ≠ a := by
    intro h; unfold contacts at hc; simp only [h, ↓reduceIte] at hc; split_ifs at hc <;> omega
  have htb : t ≠ b := by
    intro h; unfold contacts at hc; simp only [h, ↓reduceIte] at hc; split_ifs at hc <;> omega
  unfold win at heven
  rw [hXw, hYw] at heven
  obtain ⟨r, hr⟩ := heven
  unfold win at hCR
  simp only [zero_add, Nat.Ico_zero_eq_range] at hCR
  by_cases h2 : a < t <;> by_cases h3 : b < t <;> simp [h2, h3] at hr <;> omega

/-- `ph:mixed-upper-sign`, type `(c)`: the contacts straddle `β = s - δ`.  `hβrow` says `β` is an
actual row and `heven` is the parity of the exponent of the sign ratio. -/
theorem mixed_sign_c (Xs Ys : Finset ℕ) (δ w a b β t : ℕ) (hab : a < b) (ht : t ≤ w)
    (hβ : β ≤ w)
    (hX : ∀ x ≤ w, ind Xs (x + δ) = ind Xs x + contacts a b x)
    (hY : ∀ x ≤ w, x + δ ∈ Ys ↔ x ∈ Ys)
    (hCR : win Ys 0 δ = win Xs 0 δ + 1)
    (hβrow : β ∈ Xs)
    (heven : Even (win Xs β δ + win Ys t δ)) :
    a < β ∧ β < b := by
  have hYrec : ∀ x ≤ w, ind Ys (x + δ) = ind Ys x + 0 := by
    intro x hx; simp [ind, hY x hx]
  have hYw := win_slide (ind Ys) (fun _ => 0) δ w hYrec t (by omega)
  have hXw := win_slide (ind Xs) (fun x => contacts a b x) δ w hX β (by omega)
  simp only [Finset.sum_const_zero, add_zero] at hYw
  rw [sum_contacts] at hXw
  have hbeta := hX β hβ
  have h1 : ind Xs β = 1 := by simp [ind, hβrow]
  have hle := ind_le_one Xs (β + δ)
  have hc : contacts a b β = 0 := by
    have := ind_nonneg Xs (β + δ)
    unfold contacts at *
    split_ifs at * <;> omega
  have hβa : β ≠ a := by
    intro h; unfold contacts at hc; simp only [h, ↓reduceIte] at hc; split_ifs at hc <;> omega
  have hβb : β ≠ b := by
    intro h; unfold contacts at hc; simp only [h, ↓reduceIte] at hc; split_ifs at hc <;> omega
  unfold win at heven
  rw [hXw, hYw] at heven
  obtain ⟨r, hr⟩ := heven
  unfold win at hCR
  simp only [zero_add, Nat.Ico_zero_eq_range] at hCR
  by_cases h2 : a < β <;> by_cases h3 : b < β <;> simp [h2, h3] at hr <;> omega

/-- The case `s = v`, `t = 0` is impossible for a type `(d)` upper. -/
theorem mixed_sign_d_not_corner (Xs Ys : Finset ℕ) (δ w a b β : ℕ) (hab : a < b)
    (hβ : β ≤ w)
    (hX : ∀ x ≤ w, x + δ ∈ Xs ↔ x ∈ Xs)
    (hY : ∀ x ≤ w, ind Ys (x + δ) = ind Ys x - contacts a b x)
    (hCR : win Ys 0 δ = win Xs 0 δ + 1)
    (hy : δ + 0 ∈ Ys)
    (heven : Even (win Xs β δ + win Ys 0 δ)) : False := by
  have := mixed_sign_d Xs Ys δ w a b β 0 hab (Nat.zero_le _) hβ hX hY hCR hy heven
  omega

/-- The case `s = v`, `t = 0` is impossible for a type `(c)` upper: here `β = s - δ = w`. -/
theorem mixed_sign_c_not_corner (Xs Ys : Finset ℕ) (δ w a b t : ℕ) (hab : a < b) (hbw : b ≤ w)
    (ht : t ≤ w)
    (hX : ∀ x ≤ w, ind Xs (x + δ) = ind Xs x + contacts a b x)
    (hY : ∀ x ≤ w, x + δ ∈ Ys ↔ x ∈ Ys)
    (hCR : win Ys 0 δ = win Xs 0 δ + 1)
    (hβrow : w ∈ Xs)
    (heven : Even (win Xs w δ + win Ys t δ)) : False := by
  have := mixed_sign_c Xs Ys δ w a b w t hab ht le_rfl hX hY hCR hβrow heven
  omega

end SkewRibbonRecognition.Endpoints
