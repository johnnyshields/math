/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Levels

/-!
# The age equation

The two forms of `lem:age`, and the pure equation following `eq:pure-mixed`.

The age equation is `(A i + A j) * W (i + j) = A i * W j + A j * W i`.

* `age_eq_zero`: all arguments available, `A` supported on a set closed under `i ↦ M - i` and
  generating `ZMod M`.
* `age_eq_zero_of_skew`: the argument `M - 1` omitted (it is retained as a landing), with
  `A` skew and `A 1 ≠ 0`.
* `pureMixed_eq_zero`: the equation for `i, j ≥ 1` with `A i * W i = 0` forces `W i = 0` below
  the final position.
-/

namespace SkewExistenceAyb

variable {K : Type*} [Field K]

omit [Field K] in
/-- A list of period `h` below `M` takes at `x` its value at `x % h`. -/
private theorem apply_mod_of_periodic {W : ℕ → K} {M h : ℕ}
    (hper : ∀ x, x + h < M → W (x + h) = W x) (x : ℕ) (hx : x < M) : W x = W (x % h) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos h with hh | hh
    · simp [hh]
    rcases Nat.lt_or_ge x h with hxh | hxh
    · rw [Nat.mod_eq_of_lt hxh]
    · have h1 := hper (x - h) (by omega)
      rw [Nat.sub_add_cancel hxh] at h1
      rw [h1, ih (x - h) (by omega) (by omega), ← Nat.mod_eq_sub_mod hxh]

/-- Reduction to a period: if `W` has period `h` below `M`, the additions of `i` from `[0, h)`
fit, and each such addition preserves the nonzero levels, then adding `i` preserves `W`
wherever it fits. -/
private theorem step_of_period {W : ℕ → K} {M h i : ℕ} (h0 : 0 < h) (hhi : h + i ≤ M)
    (hper : ∀ x, x + h < M → W (x + h) = W x)
    (hlev : ∀ x, x < h → W x ≠ 0 → W (x + i) = W x) (x : ℕ) (hx : x + i < M) :
    W (x + i) = W x := by
  have : NeZero h := ⟨h0.ne'⟩
  have hmod : ∀ y, y < h → W (y + i) = W ((y + i) % h) := fun y hy =>
    apply_mod_of_periodic hper (y + i) (by omega)
  have hval : ∀ z : ZMod h, (z + (i : ZMod h)).val = (z.val + i) % h := fun z => by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  have key := comp_eq_of_injective_of_ne_zero (fun z : ZMod h => W z.val)
    (σ := fun z => z + (i : ZMod h)) (add_left_injective _) (fun z hz => by
      simp only [hval, ← hmod _ z.val_lt]
      exact hlev _ z.val_lt hz)
  have hr : x % h < h := Nat.mod_lt _ h0
  have hk := key (x : ZMod h)
  simp only [hval, ZMod.val_natCast] at hk
  rw [← hmod _ hr] at hk
  rw [apply_mod_of_periodic hper (x + i) hx, apply_mod_of_periodic hper x (by omega), ← hk,
    hmod _ hr, Nat.mod_add_mod]

/-- **`lem:age`**, first form.  If `A 0 = W 0 = 0`, the support of `A` below `M` is closed under
`i ↦ M - i` and generates `ZMod M`, and the age equation holds whenever `i + j ≤ M - 1`, then
`W` vanishes below `M`. -/
theorem age_eq_zero {M : ℕ} (hM : 3 ≤ M) {A W : ℕ → K} (hA0 : A 0 = 0) (hW0 : W 0 = 0)
    (hsymm : ∀ i, 0 < i → i < M → A i ≠ 0 → A (M - i) ≠ 0)
    (hgen : AddSubgroup.closure {z : ZMod M | ∃ i, i < M ∧ A i ≠ 0 ∧ (i : ZMod M) = z} = ⊤)
    (heq : ∀ i j, i + j < M → (A i + A j) * W (i + j) = A i * W j + A j * W i) :
    ∀ i, i < M → W i = 0 := by
  have : NeZero M := ⟨by omega⟩
  have hact : ∀ i, i < M → A i ≠ 0 → W i = 0 := fun i hi hA => by
    have h := heq i 0 (by omega)
    simp only [hA0, hW0, add_zero, mul_zero, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hA
  have hpos : ∀ i, A i ≠ 0 → 0 < i := fun i hA => Nat.pos_of_ne_zero fun h => hA (h ▸ hA0)
  -- a failing active step needs an active start and a nonzero landing
  have hfail : ∀ i x, x + i < M → A i ≠ 0 → W (x + i) ≠ W x →
      A x ≠ 0 ∧ W (x + i) ≠ 0 := by
    intro i x hx hA hne
    have h := heq i x (by omega)
    rw [hact i (by omega) hA, mul_zero, add_zero, add_comm i x] at h
    have hAx : A x ≠ 0 := fun h0 => by
      rw [h0, add_zero] at h
      exact hne (mul_left_cancel₀ hA h)
    refine ⟨hAx, fun h0 => hne ?_⟩
    rw [h0, hact x (by omega) hAx]
  have hstep : ∀ i, i < M → A i ≠ 0 → ∀ x, x + i < M → W (x + i) = W x := by
    by_contra hcon
    have hex : ∃ i, i < M ∧ A i ≠ 0 ∧ ∃ x, x + i < M ∧ W (x + i) ≠ W x := by
      by_contra h'
      exact hcon fun i hi hA x hx => by_contra fun hne => h' ⟨i, hi, hA, x, hx, hne⟩
    classical
    obtain ⟨hiM, hAi, x, hxM, hxne⟩ := Nat.find_spec hex
    have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
    set i := Nat.find hex with hi
    have hi0 := hpos i hAi
    have hAh := hsymm i hi0 hiM hAi
    have hWh : W (M - i) = 0 := hact _ (by omega) hAh
    have hper : ∀ y, y + (M - i) < M → W (y + (M - i)) = W y := by
      intro y hy
      by_contra hne
      obtain ⟨hAy, hWy⟩ := hfail _ y hy hAh hne
      have hy0 := hpos y hAy
      refine hmin y (by omega) ⟨by omega, hAy, M - i, by omega, ?_⟩
      rw [add_comm, hWh]
      exact hWy
    refine hxne (step_of_period (h := M - i) (by omega) (by omega) hper (fun y hy hWy => ?_) x hxM)
    by_contra hne
    exact hWy (hact y (by omega) (hfail i y (by omega) hAi hne).1)
  have hconst := eq_of_closure_eq_top_of_add_invariant (f := fun z : ZMod M => W z.val) hgen
    (by
      rintro s ⟨i, hiM, hAi, rfl⟩ z
      have hzM := z.val_lt
      have hv : (z + (i : ZMod M)).val = (z.val + i) % M := by
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      change W (z + (i : ZMod M)).val = W z.val
      rw [hv]
      rcases Nat.lt_or_ge (z.val + i) M with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
        exact hstep i hiM hAi _ hlt
      · have hi0 := hpos i hAi
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        have h := hstep (M - i) (by omega) (hsymm i hi0 hiM hAi) (z.val + i - M) (by omega)
        rw [← h]
        congr 1
        omega)
  intro i hi
  have h := hconst (i : ZMod M) 0
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero, hW0] using h

variable [CharZero K]

/-- **`lem:age`**, second form.  `A` is skew under `i ↦ M - i` and `A 1 ≠ 0`; the age equation is
used only with arguments `i, j ≤ M - 2`.  Then `W` vanishes below `M`, including at the landing
`M - 1`. -/
theorem age_eq_zero_of_skew {M : ℕ} (hM : 3 ≤ M) {A W : ℕ → K} (hA0 : A 0 = 0) (hW0 : W 0 = 0)
    (hskew : ∀ i, 0 < i → i < M → A (M - i) = -A i) (hA1 : A 1 ≠ 0)
    (heq : ∀ i j, i + 2 ≤ M → j + 2 ≤ M → i + j < M →
      (A i + A j) * W (i + j) = A i * W j + A j * W i) :
    ∀ i, i < M → W i = 0 := by
  have hact : ∀ i, i + 2 ≤ M → A i ≠ 0 → W i = 0 := fun i hi hA => by
    have h := heq i 0 hi (by omega) (by omega)
    simp only [hA0, hW0, add_zero, mul_zero, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hA
  have hW1 : W 1 = 0 := hact 1 (by omega) hA1
  by_cases hint : ∀ t, 2 ≤ t → t + 2 ≤ M → A t = 0
  · have hW2 : W 2 = 0 := by
      have h := heq 1 1 (by omega) (by omega) (by omega)
      rw [hW1, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left fun h2 => by
        rw [← two_mul] at h2
        exact hA1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hchain : ∀ j, 2 ≤ j → j < M → W j = 0 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => hW2
      | succ j hj ih =>
        intro hjM
        have h := heq 1 j (by omega) (by omega) (by omega)
        rw [hint j hj (by omega), ih (by omega), hW1, mul_zero, zero_mul, add_zero, add_zero,
          add_comm 1 j] at h
        exact (mul_eq_zero.1 h).resolve_left hA1
    intro i hi
    match i, hi with
    | 0, _ => exact hW0
    | 1, _ => exact hW1
    | j + 2, hj => exact hchain (j + 2) (by omega) hj
  · have hex : ∃ t, 2 ≤ t ∧ t + 2 ≤ M ∧ A t ≠ 0 ∧ A t ≠ A 1 := by
      by_contra h
      apply hint
      intro t ht htM
      by_contra h0
      have h1 : A t = A 1 := by_contra fun hne => h ⟨t, ht, htM, h0, hne⟩
      have hs : A (M - t) = -A 1 := by rw [hskew t (by omega) (by omega), h1]
      have h2 : A (M - t) = A 1 := by_contra fun hne =>
        h ⟨M - t, by omega, by omega, by rw [hs]; exact neg_ne_zero.2 hA1, hne⟩
      rw [hs, neg_eq_iff_add_eq_zero, ← two_mul] at h2
      exact hA1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)
    classical
    obtain ⟨ht2, htM, hAt, htne⟩ := Nat.find_spec hex
    have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
    set t := Nat.find hex with ht
    have hAh : A (M - t) = -A t := hskew t (by omega) (by omega)
    have hWh : W (M - t) = 0 := hact _ (by omega) (by rw [hAh]; exact neg_ne_zero.2 hAt)
    have hper : ∀ x, x + (M - t) < M → W (x + (M - t)) = W x := by
      intro x hx
      have h := heq x (M - t) (by omega) (by omega) hx
      rw [hWh, mul_zero, zero_add] at h
      by_cases hAx : A x = 0
      · rw [hAx, zero_add] at h
        exact mul_left_cancel₀ (by rw [hAh]; exact neg_ne_zero.2 hAt) h
      · have hWx := hact x (by omega) hAx
        have hx0 : x ≠ 0 := fun h0 => hAx (h0 ▸ hA0)
        have hAx1 : A x = A 1 := by
          rcases eq_or_ne x 1 with h1 | h1
          · rw [h1]
          · by_contra hne
            exact hmin x (by omega) ⟨by omega, by omega, hAx, hne⟩
        rw [hWx, mul_zero] at h
        rw [hWx]
        refine (mul_eq_zero.1 h).resolve_left fun h2 => htne ?_
        rw [hAx1, hAh, ← sub_eq_add_neg, sub_eq_zero] at h2
        exact h2.symm
    have hone : ∀ x, x + 1 < M → W (x + 1) = W x :=
      step_of_period (h := M - t) (by omega) (by omega) hper (fun x hx hWx => by
        have hAx : A x = 0 := by_contra fun h => hWx (hact x (by omega) h)
        have h := heq 1 x (by omega) (by omega) (by omega)
        rw [hAx, hW1, add_zero, zero_mul, add_zero, add_comm 1 x] at h
        exact mul_left_cancel₀ hA1 h)
    intro i hi
    induction i with
    | zero => exact hW0
    | succ n ih => rw [hone n hi, ih (by omega)]

/-- **The pure equation** (following `eq:pure-mixed`).  If `A i * W i = 0` for `1 ≤ i ≤ L`, the
age equation holds for `i, j ≥ 1` with `i + j ≤ L`, and `A 1 ≠ 0`, then `W i = 0` for
`1 ≤ i < L`. -/
theorem pureMixed_eq_zero {L : ℕ} {A W : ℕ → K}
    (hzero : ∀ i, 1 ≤ i → i ≤ L → A i * W i = 0)
    (heq : ∀ i j, 1 ≤ i → 1 ≤ j → i + j ≤ L → (A i + A j) * W (i + j) = A i * W j + A j * W i)
    (hA1 : A 1 ≠ 0) : ∀ i, 1 ≤ i → i < L → W i = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 hdL
    by_contra hWd
    have hAd : A d = 0 := (mul_eq_zero.1 (hzero d hd1 (by omega))).resolve_right hWd
    have hanti : ∀ i, 1 ≤ i → i < d → A i + A (d - i) = 0 := by
      intro i hi hid
      have h := heq i (d - i) hi (by omega) (by omega)
      rw [Nat.add_sub_cancel' hid.le, ih (d - i) (by omega) (by omega) (by omega),
        ih i hid hi (by omega), mul_zero, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right hWd
    have hW1 : W 1 = 0 := (mul_eq_zero.1 (hzero 1 le_rfl (by omega))).resolve_left hA1
    have h2A : A 1 + A 1 ≠ 0 := fun h => by
      rw [← two_mul] at h
      exact hA1 ((mul_eq_zero.1 h).resolve_left two_ne_zero)
    have hd3 : 3 ≤ d := by
      rcases eq_or_ne d 1 with h | h
      · exact absurd (h ▸ hW1) hWd
      rcases eq_or_ne d 2 with h2 | h2
      · exact absurd (by simpa [h2] using hanti 1 le_rfl (by omega)) h2A
      omega
    have hsucc : W (d + 1) = W d := by
      have h := heq 1 d le_rfl (by omega) (by omega)
      rw [hAd, hW1, add_zero, zero_mul, add_zero, add_comm 1 d] at h
      exact mul_left_cancel₀ hA1 h
    have hshift : ∀ i, 2 ≤ i → i < d → A i = A (i - 1) := by
      intro i hi hid
      have h := heq i (d + 1 - i) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega : i ≤ d + 1),
        ih (d + 1 - i) (by omega) (by omega) (by omega), ih i hid (by omega) (by omega),
        mul_zero, mul_zero, add_zero, hsucc] at h
      have h1 := (mul_eq_zero.1 h).resolve_right hWd
      have h2 := hanti (i - 1) (by omega) (by omega)
      rw [show d - (i - 1) = d + 1 - i by omega] at h2
      linear_combination h1 - h2
    have hconst : ∀ i, 1 ≤ i → i < d → A i = A 1 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => rfl
      | succ n hn ihn =>
        intro hnd
        rw [hshift (n + 1) (by omega) hnd, Nat.add_sub_cancel, ihn (by omega)]
    have h := hanti 1 le_rfl (by omega)
    rw [hconst (d - 1) (by omega) (by omega)] at h
    exact h2A h

end SkewExistenceAyb
