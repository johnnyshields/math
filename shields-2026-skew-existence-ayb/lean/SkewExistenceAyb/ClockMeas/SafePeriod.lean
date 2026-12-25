/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The safe period of the post-span lift

The paragraph following `eq:safe-postspan` in `subsec:clock-low` of
`shields-2026-skew-existence-ayb.tex`.  `v` is the completed leading cycle, of period `L` and odd
about `ρ` (`v (ρ - x) = -v x`).  The literal list agrees with it except at `0`, where it vanishes.
A position is safe when it is zero or off the class of `ρ` mod `L`, and on two safe positions with
a fitting sum `(u i + u j) Z (i + j) = u i Z j + u j Z i`.  Then `Z (j + L) = Z j` at every safe
`j` with `j + L` still in the window.
-/

namespace SkewExistenceAyb.ClockMeas

variable {K : Type*} [Field K]

/-- The literal leading list: the completed cycle with its value at zero removed. -/
def literal (v : ℤ → K) (i : ℤ) : K := if i = 0 then 0 else v i

/-- A safe position: zero, or off the class of `ρ` mod `L`. -/
def Safe (L ρ i : ℤ) : Prop := i = 0 ∨ ¬L ∣ i - ρ

/-- `eq:safe-postspan` on the window `[-e, T]`. -/
def SafeEq (v Z : ℤ → K) (L ρ e T : ℤ) : Prop :=
  ∀ i j, Safe L ρ i → Safe L ρ j → -e ≤ i → -e ≤ j → i ≤ T → j ≤ T → -e ≤ i + j → i + j ≤ T →
    (literal v i + literal v j) * Z (i + j) = literal v i * Z j + literal v j * Z i

variable {v Z : ℤ → K} {L ρ e T : ℤ}

/-- **Every active safe site carries the value at zero.** -/
theorem active_eq_zero (heq : SafeEq v Z L ρ e T) {i : ℤ} (s : Safe L ρ i) (ei : -e ≤ i)
    (iT : i ≤ T) (e0 : 0 ≤ e) (T0 : 0 ≤ T) (a : literal v i ≠ 0) : Z i = Z 0 := by
  by_cases h : i = 0
  · rw [h]
  have z : literal v 0 = 0 := ite_eq_left rfl
  have q := heq i 0 s (Or.inl rfl) ei (by omega) iT T0 (by omega) (by omega)
  rw [z, add_zero, add_zero, zero_mul, add_zero] at q
  exact mul_left_cancel₀ a q

private theorem safe_add {i : ℤ} (nρ : ¬L ∣ ρ) (s : Safe L ρ i) : Safe L ρ (i + L) := by
  refine Or.inr fun d => ?_
  have d' : L ∣ i - ρ := by
    have := dvd_sub d (dvd_refl L)
    rwa [show i + L - ρ - L = i - ρ by ring] at this
  rcases s with rfl | s
  · exact nρ (by simpa using dvd_neg.2 d')
  · exact s d'

private theorem safe_L (nρ : ¬L ∣ ρ) : Safe L ρ L := by
  simpa using safe_add nρ (Or.inl rfl : Safe L ρ 0)

/-- **The safe period when the completed level at zero is not zero**, by the active shift `L`. -/
theorem safe_period_of_ne (heq : SafeEq v Z L ρ e T) (per : ∀ x, v (x + L) = v x)
    (L0 : 0 < L) (e0 : 0 ≤ e) (nρ : ¬L ∣ ρ) (v0 : v 0 ≠ 0) (LT : L ≤ T) {t : ℤ}
    (s : Safe L ρ t) (et : -e ≤ t) (tT : t + L ≤ T) : Z (t + L) = Z t := by
  have vL : v L = v 0 := by simpa using per 0
  have uL : literal v L = v 0 := by rw [literal, ite_eq_right L0.ne', vL]
  have ZL : Z L = Z 0 :=
    active_eq_zero heq (safe_L nρ) (by omega) LT e0 (by omega) (by rw [uL]; exact v0)
  by_cases h0 : t = 0
  · rw [h0, zero_add, ZL]
  by_cases h1 : t + L = 0
  · have vt : v t = v 0 := by rw [← per t, h1]
    rw [h1]
    have a : literal v t ≠ 0 := by rw [literal, ite_eq_right h0, vt]; exact v0
    exact (active_eq_zero heq s et (by omega) e0 (by omega) a).symm
  have u1 : literal v t = v t := ite_eq_right h0
  have u2 : literal v (t + L) = v t := by rw [literal, ite_eq_right h1, per]
  by_cases vt : v t = 0
  · have q := heq t L s (safe_L nρ) et (by omega) (by omega) LT (by omega) tT
    rw [u1, uL, vt, zero_add, zero_mul, zero_add] at q
    exact mul_left_cancel₀ v0 q
  · rw [active_eq_zero heq (safe_add nρ s) (by omega) tT e0 (by omega) (by rw [u2]; exact vt),
      active_eq_zero heq s et (by omega) e0 (by omega) (by rw [u1]; exact vt)]

section Zero

/-- With `v 0 = 0` the literal list is the completed one. -/
theorem literal_of_zero (v0 : v 0 = 0) (i : ℤ) : literal v i = v i := by
  unfold literal
  split_ifs with h
  · rw [h, v0]
  · rfl

/-- **The common landing**: the period up to `T - L - t`, from one active safe shift `t`. -/
theorem safe_period_low (heq : SafeEq v Z L ρ e T) (per : ∀ x, v (x + L) = v x)
    (L0 : 0 < L) (e0 : 0 ≤ e) (v0 : v 0 = 0) {t j : ℤ} (t0 : 0 < t) (st : Safe L ρ t)
    (stL : Safe L ρ (t + L)) (vt : v t ≠ 0) (sj : Safe L ρ j) (sjL : Safe L ρ (j + L))
    (ej : -e ≤ j) (tT : t + L ≤ T) (jT : j + L + t ≤ T) : Z (j + L) = Z j := by
  have lit := literal_of_zero v0
  have Zt : Z t = Z 0 := active_eq_zero heq st (by omega) (by omega) e0 (by omega)
    (by rw [lit]; exact vt)
  have ZtL : Z (t + L) = Z 0 :=
    active_eq_zero heq stL (by omega) tT e0 (by omega) (by rw [lit, per]; exact vt)
  have a := heq (t + L) j stL sj (by omega) ej tT (by omega) (by omega) (by omega)
  have b := heq t (j + L) st sjL (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [lit, lit, per, ZtL, show t + L + j = t + (j + L) by ring] at a
  rw [lit, lit, per, Zt] at b
  refine mul_left_cancel₀ vt ?_
  linear_combination a - b

/-- **The splitting shift.**  `L` is the least period of the odd cycle `v`.  Every `j` off
the class of `ρ` has an active `i` in `(0, L)` with `j - i` off that class and
`v i + v (j - i) ≠ 0`. -/
theorem exists_split [CharZero K] (per : ∀ x, v (x + L) = v x) (L0 : 0 < L)
    (odd : ∀ x, v (ρ - x) = -v x) (least : ∀ τ, (∀ x, v (x + τ) = v x) → L ∣ τ)
    (v0 : v 0 = 0) {j : ℤ} (sj : ¬L ∣ j - ρ) :
    ∃ i, 0 < i ∧ i < L ∧ v i ≠ 0 ∧ ¬L ∣ j - i - ρ ∧ v i + v (j - i) ≠ 0 := by
  by_contra no
  have perZ : ∀ k x : ℤ, v (x + k * L) = v x := fun k x =>
    Function.Periodic.int_mul (f := v) (c := L) per k x
  have perm : ∀ x, v (x % L) = v x := fun x => by
    rw [← perZ (x / L) (x % L), Int.emod_add_ediv_mul]
  set τ := ρ - j with hτ
  -- every occupied level is preserved, except possibly at `j - ρ`
  have keep : ∀ x, v x ≠ 0 → ¬L ∣ j - x - ρ → v (x + τ) = v x := by
    intro x vx sx
    have vi : v (x % L) ≠ 0 := by rwa [perm]
    have i0 : 0 < x % L := by
      refine lt_of_le_of_ne (Int.emod_nonneg _ L0.ne') fun h => vi ?_
      rw [← h, v0]
    have si : ¬L ∣ j - x % L - ρ := fun d => sx (by
      have := dvd_sub d (Int.dvd_self_sub_emod (x := x) (m := L))
      rwa [show j - x % L - ρ - (x - x % L) = j - x - ρ by ring] at this)
    have sum : v (x % L) + v (j - x % L) = 0 := by
      by_contra c
      exact no ⟨x % L, i0, Int.emod_lt_of_pos _ L0, vi, si, c⟩
    have e1 : v (j - x % L) = v (j - x) := by
      rw [← perZ (x / L) (j - x), show j - x + x / L * L = j - x % L by
        rw [Int.emod_def]; ring]
    have e2 : v (x + τ) = -v (j - x) := by
      rw [← odd, show ρ - (j - x) = x + τ by rw [hτ]; ring]
    rw [perm, e1] at sum
    rw [e2]
    exact (eq_neg_of_add_eq_zero_left sum).symm
  -- so the exceptional position carries no level
  have exc : ∀ x, L ∣ j - x - ρ → v x = 0 := by
    intro x0 d
    by_contra c
    have : NeZero L.toNat := ⟨by omega⟩
    have cast : ((L.toNat : ℕ) : ℤ) = L := Int.toNat_of_nonneg L0.le
    let w : ZMod L.toNat → K := fun a => v (a.val : ℤ)
    have wv : ∀ x : ℤ, w (x : ZMod L.toNat) = v x := fun x => by
      simp only [w]
      rw [ZMod.val_intCast, cast, perm]
    have surj : ∀ a : ZMod L.toNat, ((a.val : ℤ) : ZMod L.toNat) = a := fun a => by
      push_cast
      exact ZMod.natCast_zmod_val a
    -- the opposite level is invariant
    have opp : ∀ a : ZMod L.toNat, w a = -v x0 → w (a + (τ : ZMod L.toNat)) = -v x0 := by
      intro a ha
      have ha' : v (a.val : ℤ) = -v x0 := ha
      have ne : ¬L ∣ j - (a.val : ℤ) - ρ := fun d' => by
        have dd : L ∣ (a.val : ℤ) - x0 := by
          have := dvd_sub d d'
          rwa [show j - x0 - ρ - (j - (a.val : ℤ) - ρ) = (a.val : ℤ) - x0 by ring] at this
        have : v (a.val : ℤ) = v x0 := by
          obtain ⟨k, hk⟩ := dd
          rw [show (a.val : ℤ) = x0 + k * L by rw [mul_comm]; omega, perZ]
        exact c (self_eq_neg.1 (this.symm.trans ha'))
      have := wv ((a.val : ℤ) + τ)
      rw [Int.cast_add, surj] at this
      rw [this, keep _ (by rw [ha']; exact neg_ne_zero.2 c) ne, ha']
    have inv : ∀ a : ZMod L.toNat, w (a + (τ : ZMod L.toNat)) = -v x0 → w a = -v x0 := by
      classical
      intro a ha
      let N := Finset.univ.filter fun a : ZMod L.toNat => w a = -v x0
      have sub : N.map (addRightEmbedding (τ : ZMod L.toNat)) ⊆ N := by
        intro b hb
        obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 hb
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, opp a' (Finset.mem_filter.1 ha').2⟩
      have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_map _).ge
      have m : a + (τ : ZMod L.toNat) ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
      rw [← eq] at m
      obtain ⟨a', ha', e⟩ := Finset.mem_map.1 m
      have : a' = a := add_right_cancel e
      exact this ▸ (Finset.mem_filter.1 ha').2
    -- the landing of the exceptional position is zero, which carries no level
    have land : L ∣ x0 + τ := by
      rw [show x0 + τ = -(j - x0 - ρ) by rw [hτ]; ring]
      exact dvd_neg.2 d
    have z : v (x0 + τ) = 0 := by
      obtain ⟨k, hk⟩ := land
      rw [show x0 + τ = 0 + k * L by rw [hk]; ring, perZ, v0]
    have mirror : v (ρ - x0) = -v x0 := odd x0
    have r : w ((ρ - x0 - τ : ℤ) : ZMod L.toNat) = -v x0 := by
      refine inv _ ?_
      rw [← Int.cast_add, sub_add_cancel, wv, mirror]
    rw [wv, show ρ - x0 - τ = ρ - (x0 + τ) by ring, odd, z, neg_zero] at r
    exact c (neg_eq_zero.1 r.symm)
  have active : ∀ x, v x ≠ 0 → v (x + τ) = v x := fun x vx =>
    keep x vx fun d => vx (exc x d)
  -- a shift preserving every occupied level is a period
  have all : ∀ x, v (x + τ) = v x := by
    classical
    have : NeZero L.toNat := ⟨by omega⟩
    have cast : ((L.toNat : ℕ) : ℤ) = L := Int.toNat_of_nonneg L0.le
    let w : ZMod L.toNat → K := fun a => v (a.val : ℤ)
    have wv : ∀ x : ℤ, w (x : ZMod L.toNat) = v x := fun x => by
      simp only [w]
      rw [ZMod.val_intCast, cast, perm]
    have step : ∀ a : ZMod L.toNat, w a ≠ 0 → w (a + (τ : ZMod L.toNat)) = w a := by
      intro a ha
      have s : ((a.val : ℤ) : ZMod L.toNat) = a := by
        push_cast
        exact ZMod.natCast_zmod_val a
      have := wv ((a.val : ℤ) + τ)
      rw [Int.cast_add, s] at this
      rw [this]
      exact active _ ha
    let N := Finset.univ.filter fun a : ZMod L.toNat => w a ≠ 0
    have sub : N.map (addRightEmbedding (τ : ZMod L.toNat)) ⊆ N := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      have ha' := (Finset.mem_filter.1 ha).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        change w (a + (τ : ZMod L.toNat)) ≠ 0
        rw [step a ha']
        exact ha'⟩
    have eq := Finset.eq_of_subset_of_card_le sub (Finset.card_map _).ge
    intro x
    by_cases h : v (x + τ) = 0
    · rw [h]
      by_contra c
      have := active x (Ne.symm c)
      exact c (this.symm.trans h).symm
    · have m : ((x + τ : ℤ) : ZMod L.toNat) ∈ N :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [wv]⟩
      rw [← eq] at m
      obtain ⟨a, ha, e⟩ := Finset.mem_map.1 m
      have ax : a = (x : ZMod L.toNat) := add_right_cancel (b := (τ : ZMod L.toNat)) (by
        rw [← Int.cast_add]; exact e)
      have := (Finset.mem_filter.1 ha).2
      rw [ax, wv] at this
      exact active x this
  have d := least τ all
  refine sj ?_
  rw [show j - ρ = -τ by rw [hτ]; ring]
  exact dvd_neg.2 d

/-- **The safe period when the completed level at zero vanishes.**  `t` is a small active shift
with `-e ≤ t - L`, and `L` is the least period. -/
theorem safe_period_of_eq [CharZero K] (heq : SafeEq v Z L ρ e T) (per : ∀ x, v (x + L) = v x)
    (L0 : 0 < L) (e0 : 0 ≤ e) (v0 : v 0 = 0) (odd : ∀ x, v (ρ - x) = -v x)
    (least : ∀ τ, (∀ x, v (x + τ) = v x) → L ∣ τ) {t : ℤ} (t0 : 0 < t) (tL : t < L)
    (vt : v t ≠ 0) (fit : 3 * L ≤ T) {j : ℤ} (sj : ¬L ∣ j - ρ) (ej : -e ≤ j)
    (jT : j + L ≤ T) : Z (j + L) = Z j := by
  have lit := literal_of_zero v0
  have perZ : ∀ k x : ℤ, v (x + k * L) = v x := fun k x =>
    Function.Periodic.int_mul (f := v) (c := L) per k x
  have shift : ∀ x : ℤ, ¬L ∣ x - ρ → ¬L ∣ x + L - ρ := fun x s d => s (by
    have := dvd_sub d (dvd_refl L)
    rwa [show x + L - ρ - L = x - ρ by ring] at this)
  -- an active position is off the class of `ρ`
  have off : ∀ x, v x ≠ 0 → ¬L ∣ x - ρ := by
    intro x vx ⟨k, hk⟩
    have : v (ρ - x) = 0 := by
      rw [show ρ - x = 0 + (-k) * L by rw [neg_mul, mul_comm]; omega, perZ, v0]
    rw [odd] at this
    exact vx (neg_eq_zero.1 this)
  have key : ∀ n : ℕ, ∀ j : ℤ, (j + e).toNat = n → ¬L ∣ j - ρ → -e ≤ j → j + L ≤ T →
      Z (j + L) = Z j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro j hn sj ej jT
    by_cases low : j + L + t ≤ T
    · exact safe_period_low heq per L0 e0 v0 t0 (Or.inr (off t vt))
        (Or.inr (shift t (off t vt))) vt (Or.inr sj) (Or.inr (shift j sj)) ej (by omega) low
    by_cases vj : v j = 0
    · obtain ⟨i, i0, iL, vi, sji, sum⟩ := exists_split per L0 odd least v0 sj
      have si := off i vi
      have prev : Z (j - i + L) = Z (j - i) :=
        ih (j - i + e).toNat (by omega) (j - i) rfl sji (by omega) (by omega)
      have a := heq i (j - i) (Or.inr si) (Or.inr sji) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      have b := heq i (j - i + L) (Or.inr si) (Or.inr (shift _ sji)) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [lit, lit, show i + (j - i) = j by ring] at a
      rw [lit, lit, per, prev, show i + (j - i + L) = j + L by ring] at b
      exact mul_left_cancel₀ sum (b.trans a.symm)
    · rw [active_eq_zero heq (Or.inr (shift j sj)) (by omega) jT e0 (by omega)
        (by rw [lit, per]; exact vj),
        active_eq_zero heq (Or.inr sj) ej (by omega) e0 (by omega) (by rw [lit]; exact vj)]
  exact key _ j rfl sj ej jT

end Zero

/-- **The safe period**, in both cases of the completed level at zero.  A small active shift `t`
is used only when that level vanishes. -/
theorem safe_period [CharZero K] (heq : SafeEq v Z L ρ e T) (per : ∀ x, v (x + L) = v x)
    (L0 : 0 < L) (e0 : 0 ≤ e) (odd : ∀ x, v (ρ - x) = -v x)
    (least : ∀ τ, (∀ x, v (x + τ) = v x) → L ∣ τ) (small : v 0 = 0 → ∃ t, 0 < t ∧ t < L ∧ v t ≠ 0)
    (fit : 3 * L ≤ T) {j : ℤ} (s : Safe L ρ j) (nj : ¬L ∣ j - ρ ∨ v 0 ≠ 0) (ej : -e ≤ j)
    (jT : j + L ≤ T) : Z (j + L) = Z j := by
  by_cases v0 : v 0 = 0
  · obtain ⟨t, t0, tL, vt⟩ := small v0
    exact safe_period_of_eq heq per L0 e0 v0 odd least t0 tL vt fit (nj.resolve_right
      (not_not.2 v0)) ej jT
  · have nρ : ¬L ∣ ρ := by
      rintro ⟨k, hk⟩
      have h : v ρ = v 0 := by
        have := Function.Periodic.int_mul (f := v) (c := L) per k 0
        rwa [zero_add, Int.cast_id, mul_comm, ← hk] at this
      have o := odd 0
      rw [sub_zero, h] at o
      exact v0 (self_eq_neg.1 o)
    exact safe_period_of_ne heq per L0 e0 nρ v0 (by omega) s ej jT

/-- A leading cycle satisfying every hypothesis of `safe_period_of_eq`: `L = 5`, `ρ = 1`, levels
`1` at `2` and `-1` at `4`; with constant `Z` the equation holds. -/
example : ∃ v Z : ℤ → ℚ, (∀ x, v (x + 5) = v x) ∧ v 0 = 0 ∧ (∀ x, v (1 - x) = -v x) ∧
    (∀ τ, (∀ x, v (x + τ) = v x) → (5 : ℤ) ∣ τ) ∧ v 2 ≠ 0 ∧ SafeEq v Z 5 1 4 20 := by
  let v : ℤ → ℚ := fun x => if x % 5 = 2 then 1 else if x % 5 = 4 then -1 else 0
  refine ⟨v, fun _ => 1, fun x => ?_, ?_, fun x => ?_, fun τ h => ?_, ?_, ?_⟩
  · simp only [v, Int.add_emod_right]
  · simp [v]
  · have a : (1 - x) % 5 = 2 ↔ x % 5 = 4 := by omega
    have b : (1 - x) % 5 = 4 ↔ x % 5 = 2 := by omega
    simp only [v, a, b]
    split_ifs <;> first | omega | norm_num
  · have h2 := h 2
    have e : v 2 = 1 := by simp [v]
    rw [e] at h2
    simp only [v] at h2
    split_ifs at h2 with c c'
    · omega
    · norm_num at h2
    · norm_num at h2
  · simp [v]
  · intro i j _ _ _ _ _ _ _ _
    simp only [mul_one]

end SkewExistenceAyb.ClockMeas
