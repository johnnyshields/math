/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedPersist.lean (closure of the clock's thm_pitch)
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic

/-!
# The one-ended persistence lemma of `lem:ordered-step`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:one-ended`, `eq:persistence`).

`PersistEnv`: lists `d`, `θ` on `ℤ`, periodic of period `p`; a scalar `a = a_0`; the available
active shifts `Av` (multiples `n` of `q` in `(0, p)` with `θ_n ≠ 0`; every active shift is available
except possibly `p - q`) which together with `p` generate `qℤ`; `d_0 = 0`; and the two relations
`(a + θ_x) d_x = 0`, `(θ_n - a) d_x = (θ_n + θ_x)(d_{x+n} - d_n)`.
`PersistEnv.d_eq_zero`: then `d_x = 0` for every multiple `x` of `q`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

theorem periodicZ {K : Type*} {m : ℕ} {f : ℤ → K} (hf : ∀ y, f (y + m) = f y) (y k : ℤ) :
    f (y + m * k) = f y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show y + m * ((i : ℤ) + 1) = (y + m * i) + m by ring, hf, ih]
  | pred i ih =>
    have h1 := hf (y + m * (-(i : ℤ) - 1))
    rw [show y + m * (-(i : ℤ) - 1) + m = y + m * (-(i : ℤ)) by ring, ih] at h1
    exact h1.symm

/-- **The data of the one-ended persistence step.** -/
structure PersistEnv (K : Type*) [Field K] (p q : ℕ) where
  d : ℤ → K
  θ : ℤ → K
  a : K
  Av : ℤ → Prop
  hq : 0 < q
  hqp : q ∣ p
  hqlt : q < p
  hdp : ∀ x, d (x + p) = d x
  hθp : ∀ x, θ (x + p) = θ x
  hAv : ∀ n, Av n → (q : ℤ) ∣ n ∧ 0 < n ∧ n < p ∧ θ n ≠ 0
  hunav : ∀ n, (q : ℤ) ∣ n → 0 < n → n < p → θ n ≠ 0 → ¬ Av n → n = p - q
  hgen : ∀ y : ℤ, (q : ℤ) ∣ y → y ∈ AddSubgroup.closure (insert (p : ℤ) {n | Av n})
  h0 : d 0 = 0
  P1 : ∀ x : ℤ, (q : ℤ) ∣ x → (a + θ x) * d x = 0
  P2 : ∀ n, Av n → ∀ x : ℤ, (q : ℤ) ∣ x → (θ n - a) * d x = (θ n + θ x) * (d (x + n) - d n)

variable {K : Type*} [Field K] {p q : ℕ}

namespace PersistEnv

theorem d_per (E : PersistEnv K p q) (x k : ℤ) : E.d (x + p * k) = E.d x :=
  periodicZ E.hdp x k

theorem θ_per (E : PersistEnv K p q) (x k : ℤ) : E.θ (x + p * k) = E.θ x :=
  periodicZ E.hθp x k

/-- **`a_0 = 0`.** -/
theorem d_eq_zero_of_a_zero [CharZero K] (E : PersistEnv K p q) (ha : E.a = 0) :
    ∀ x : ℤ, (q : ℤ) ∣ x → E.d x = 0 := by
  have hpq : (0 : ℤ) < p := by have := E.hq; have := E.hqlt; omega
  have hdn : ∀ n, E.Av n → E.d n = 0 := by
    intro n hn
    have := E.P1 n (E.hAv n hn).1
    rw [ha, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left (E.hAv n hn).2.2.2
  have hθ0 : ∀ x : ℤ, (q : ℤ) ∣ x → E.d x ≠ 0 → E.θ x = 0 := by
    intro x hx hd
    have := E.P1 x hx
    rw [ha, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hd
  have hstep : ∀ n, E.Av n → ∀ x : ℤ, (q : ℤ) ∣ x → E.d x ≠ 0 → E.d (x + n) = E.d x := by
    intro n hn x hx hd
    have h2 := E.P2 n hn x hx
    rw [ha, hdn n hn, hθ0 x hx hd] at h2
    simp only [sub_zero, add_zero] at h2
    have hθn := (E.hAv n hn).2.2.2
    exact (mul_left_cancel₀ hθn h2).symm
  let H : AddSubgroup ℤ :=
    { carrier := {g | (q : ℤ) ∣ g ∧ ∀ x : ℤ, (q : ℤ) ∣ x → E.d x ≠ 0 → E.d (x + g) = E.d x}
      zero_mem' := ⟨dvd_zero _, fun x _ _ => by simp⟩
      add_mem' := by
        rintro g g' ⟨hg, hg'⟩ ⟨hh, hh'⟩
        refine ⟨dvd_add hg hh, fun x hx hd => ?_⟩
        have e1 := hg' x hx hd
        have e2 := hh' (x + g) (dvd_add hx hg) (by rw [e1]; exact hd)
        rw [← add_assoc, e2, e1]
      neg_mem' := by
        rintro g ⟨hg, hg'⟩
        refine ⟨(dvd_neg).mpr hg, fun x hx hd => ?_⟩
        have iter : ∀ k : ℕ, E.d (x + k * g) = E.d x := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have := hg' (x + k * g) (dvd_add hx (dvd_mul_of_dvd_right hg _)) (by rw [ih]; exact hd)
            rw [show x + ((k + 1 : ℕ) : ℤ) * g = x + k * g + g by push_cast; ring, this, ih]
        have h1 := iter (p - 1)
        have h2 := E.d_per (x + ((p - 1 : ℕ) : ℤ) * g) (-g)
        have e : x + ((p - 1 : ℕ) : ℤ) * g + p * (-g) = x + -g := by
          have : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
          rw [this]; ring
        rw [e] at h2
        rw [h2, h1] }
  have hle : AddSubgroup.closure (insert (p : ℤ) {n | E.Av n}) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro g hg
    rcases hg with rfl | hg
    · exact ⟨by exact_mod_cast E.hqp, fun x _ _ => E.hdp x⟩
    · exact ⟨(E.hAv g hg).1, fun x hx hd => hstep g hg x hx hd⟩
  intro x₀ hx₀
  by_contra hne
  have hmem := hle (E.hgen (-x₀) ((dvd_neg).mpr hx₀))
  have := hmem.2 x₀ hx₀ hne
  rw [add_neg_cancel, E.h0] at this
  exact hne this.symm


/-- A multiple of `q` is congruent mod `p` to one in `[0, p)`, with the same `d`, `θ`. -/
theorem reduce (E : PersistEnv K p q) {x : ℤ} (hx : (q : ℤ) ∣ x) :
    ∃ x' : ℤ, 0 ≤ x' ∧ x' < p ∧ E.d x' = E.d x ∧ E.θ x' = E.θ x ∧ (q : ℤ) ∣ x' ∧
      ∃ k : ℤ, x = x' + p * k := by
  have hpq : (0 : ℤ) < p := by have := E.hq; have := E.hqlt; omega
  have hqp : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  have hdecomp := Int.emod_add_mul_ediv x p
  refine ⟨x % p, Int.emod_nonneg _ hpq.ne', Int.emod_lt_of_pos _ hpq, ?_, ?_, ?_, x / p, by linarith⟩
  · have := E.d_per (x % p) (x / p); rw [hdecomp] at this; exact this.symm
  · have := E.θ_per (x % p) (x / p); rw [hdecomp] at this; exact this.symm
  · have : x % p = x - p * (x / p) := by linarith
    rw [this]
    exact dvd_sub hx (dvd_mul_of_dvd_left hqp _)

theorem av_d_zero [CharZero K] (E : PersistEnv K p q) (hne : E.a ≠ 0) :
    ∀ n, E.Av n → E.d n = 0 := by
  intro n hn
  by_contra hδ
  have hpq : 0 < p := lt_trans E.hq E.hqlt
  have h2a : (-E.a + -E.a) ≠ 0 := by
    intro h
    have : (2 : K) * E.a = 0 := by linear_combination -h
    exact hne ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hθn : E.θ n = -E.a := by
    have := E.P1 n (E.hAv n hn).1
    have h3 := (mul_eq_zero.mp this).resolve_right hδ
    linear_combination h3
  have chain : ∀ j : ℕ, E.d (((j + 1 : ℕ) : ℤ) * n) = ((j + 1 : ℕ) : K) * E.d n := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hxq : (q : ℤ) ∣ ((j + 1 : ℕ) : ℤ) * n := dvd_mul_of_dvd_right (E.hAv n hn).1 _
      have hdx : E.d (((j + 1 : ℕ) : ℤ) * n) ≠ 0 := by
        rw [ih]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)) hδ
      have hθx : E.θ (((j + 1 : ℕ) : ℤ) * n) = -E.a := by
        have := E.P1 _ hxq
        have h3 := (mul_eq_zero.mp this).resolve_right hdx
        linear_combination h3
      have h2 := E.P2 n hn _ hxq
      rw [hθn, hθx, ih, show ((j + 1 : ℕ) : ℤ) * n + n = ((j + 1 + 1 : ℕ) : ℤ) * n by
        push_cast; ring] at h2
      have h4 : (-E.a + -E.a) * ((((j + 1 + 1 : ℕ) : K) * E.d n) - (((j + 1 + 1 : ℕ) : K) * E.d n)) = 0 := by
        ring
      have h5 : (-E.a + -E.a) * (E.d (((j + 1 + 1 : ℕ) : ℤ) * n) - ((j + 1 + 1 : ℕ) : K) * E.d n) = 0 := by
        push_cast at h2 ⊢
        linear_combination -h2
      have h6 := (mul_eq_zero.mp h5).resolve_left h2a
      exact sub_eq_zero.mp h6
  have h1 := chain (p - 1)
  rw [Nat.sub_add_cancel hpq] at h1
  have h2 := E.d_per 0 n
  rw [zero_add, E.h0] at h2
  rw [h2] at h1
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpq.ne'
  exact hδ ((mul_eq_zero.mp h1.symm).resolve_left hp0)


/-- For `a_0 ≠ 0`, a nonzero `d_x` lives on `θ = -a` and is reduced mod `p` to an unavailable
shift, which is `p - q`. -/
theorem d_ne_zero_class [CharZero K] (E : PersistEnv K p q) (hne : E.a ≠ 0) {y : ℤ}
    (hy : (q : ℤ) ∣ y) (hdy : E.d y ≠ 0) : ∃ k : ℤ, y = (p - q) + p * k := by
  obtain ⟨y', h0', hlt', hd', hθ', hq', k, hk⟩ := E.reduce hy
  have hd1 : E.d y' ≠ 0 := by rwa [hd']
  have hθ1 : E.θ y' = -E.a := by
    have := (mul_eq_zero.mp (E.P1 y' hq')).resolve_right hd1
    linear_combination this
  have hy'0 : 0 < y' := lt_of_le_of_ne h0' (fun h => hd1 (h ▸ E.h0))
  have hθne : E.θ y' ≠ 0 := by rw [hθ1]; exact neg_ne_zero.mpr hne
  by_cases hav : E.Av y'
  · exact absurd (E.av_d_zero hne y' hav) hd1
  · have := E.hunav y' hq' hy'0 hlt' hθne hav
    exact ⟨k, by rw [hk, this]⟩

theorem d_eq_zero_of_a_ne [CharZero K] (E : PersistEnv K p q) (hne : E.a ≠ 0) :
    ∀ x : ℤ, (q : ℤ) ∣ x → E.d x = 0 := by
  have hpq : (0 : ℤ) < p := by have := E.hq; have := E.hqlt; omega
  have hqp : (q : ℤ) ∣ p := by exact_mod_cast E.hqp
  have hq0 : (0 : ℤ) < q := by exact_mod_cast E.hq
  have hqlt : (q : ℤ) < p := by exact_mod_cast E.hqlt
  have h2a : (-E.a + -E.a) ≠ 0 := by
    intro h
    have : (2 : K) * E.a = 0 := by linear_combination -h
    exact hne ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  intro x hx
  by_contra hdx
  obtain ⟨k0, hk0⟩ := E.d_ne_zero_class hne hx hdx
  have hδ : E.d (-(q : ℤ)) ≠ 0 := by
    have h1 := E.d_per x (-(k0 + 1))
    rw [show x + p * (-(k0 + 1)) = -(q : ℤ) by rw [hk0]; ring] at h1
    rw [h1]; exact hdx
  have hθq : E.θ (-(q : ℤ)) = -E.a := by
    have hd2 := (mul_eq_zero.mp (E.P1 _ (dvd_neg.mpr dvd_rfl))).resolve_right hδ
    linear_combination hd2
  have hDonly : ∀ y : ℤ, (q : ℤ) ∣ y → E.d y ≠ 0 → ∃ k : ℤ, y = (p - q) + p * k :=
    fun y hy hdy => E.d_ne_zero_class hne hy hdy
  -- an unavailable shift `p - q` is the only possibility for `D`
  have hex : ∃ n, E.Av n := by
    by_contra hno
    push_neg at hno
    have hle : AddSubgroup.closure (insert (p : ℤ) {n | E.Av n}) ≤ AddSubgroup.zmultiples (p : ℤ) := by
      rw [AddSubgroup.closure_le]
      intro g hg
      rcases hg with rfl | hg
      · exact AddSubgroup.mem_zmultiples _
      · exact absurd hg (hno g)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hle (E.hgen q dvd_rfl))
    have hdv : (p : ℤ) ∣ q := ⟨k, by simpa [mul_comm] using hk.symm⟩
    have := Int.le_of_dvd hq0 hdv
    omega
  have facts : ∀ n, E.Av n → E.θ n = E.a ∧ E.θ (-(q : ℤ) - n) = -E.θ n := by
    intro n hn
    obtain ⟨hnq, hn0, hnp, hθnz⟩ := E.hAv n hn
    have hdn0 := E.av_d_zero hne n hn
    have hd1 : E.d (-(q : ℤ) - n) = 0 := by
      by_contra h
      obtain ⟨k, hk⟩ := hDonly _ (dvd_sub (dvd_neg.mpr dvd_rfl) hnq) h
      have h1 : (p : ℤ) * (k + 1) < 0 := by nlinarith
      have h2 : (p : ℤ) * (k + 1) > -p := by nlinarith
      have h3 : k + 1 < 0 := by by_contra hh; push_neg at hh; nlinarith
      have h4 : k + 1 > -1 := by by_contra hh; push_neg at hh; nlinarith
      omega
    have hd2 : E.d (-(q : ℤ) + n) = 0 := by
      by_contra h
      obtain ⟨k, hk⟩ := hDonly _ (dvd_add (dvd_neg.mpr dvd_rfl) hnq) h
      have h1 : (p : ℤ) * (k + 1) > 0 := by nlinarith
      have h2 : (p : ℤ) * (k + 1) < p := by nlinarith
      have h3 : k + 1 > 0 := by by_contra hh; push_neg at hh; nlinarith
      have h4 : k + 1 < 1 := by by_contra hh; push_neg at hh; nlinarith
      omega
    have e1 := E.P2 n hn (-(q : ℤ) - n) (dvd_sub (dvd_neg.mpr dvd_rfl) hnq)
    rw [hd1, hdn0, show -(q : ℤ) - n + n = -(q : ℤ) by ring] at e1
    have e2 := E.P2 n hn (-(q : ℤ)) (dvd_neg.mpr dvd_rfl)
    rw [hdn0, hθq, show -(q : ℤ) + n = -(q : ℤ) + n by ring, hd2] at e2
    refine ⟨?_, ?_⟩
    · have h5 : (E.θ n - E.a) * E.d (-(q : ℤ)) = 0 := by rw [e2]; ring
      have := (mul_eq_zero.mp h5).resolve_right hδ
      linear_combination this
    · have h5 : (E.θ n + E.θ (-(q : ℤ) - n)) * E.d (-(q : ℤ)) = 0 := by
        rw [sub_zero, mul_zero] at e1
        simpa [sub_zero] using e1.symm
      have := (mul_eq_zero.mp h5).resolve_right hδ
      linear_combination this
  obtain ⟨n, hn⟩ := hex
  obtain ⟨hnq, hn0, hnp, hθnz⟩ := E.hAv n hn
  obtain ⟨hθna, hθm⟩ := facts n hn
  have hnne : n ≠ p - q := by
    intro h
    have := E.av_d_zero hne n hn
    rw [h] at this
    apply hδ
    have h1 := E.d_per (p - q : ℤ) (-1)
    rw [show (p : ℤ) - q + p * (-1) = -(q : ℤ) by ring] at h1
    rw [h1]; exact this
  have hnle : n ≤ p - q := by
    obtain ⟨c, hc⟩ := dvd_sub hqp hnq
    have : (0 : ℤ) < p - n := by omega
    have := Int.le_of_dvd this (dvd_sub hqp hnq)
    omega
  have hm : E.Av (p - q - n) := by
    by_contra hm
    have hθm' : E.θ (p - q - n) = -E.a := by
      have := E.θ_per (-(q : ℤ) - n) 1
      rw [show -(q : ℤ) - n + p * 1 = p - q - n by ring] at this
      rw [this, hθm, hθna]
    apply hnne
    have := E.hunav (p - q - n) (dvd_sub (dvd_sub hqp dvd_rfl) hnq) (by omega) (by omega)
      (by rw [hθm']; exact neg_ne_zero.mpr hne) hm
    omega
  have hθm2 := (facts (p - q - n) hm).1
  have hθm' : E.θ (p - q - n) = -E.a := by
    have := E.θ_per (-(q : ℤ) - n) 1
    rw [show -(q : ℤ) - n + p * 1 = p - q - n by ring] at this
    rw [this, hθm, hθna]
  exact h2a (by rw [hθm'] at hθm2; linear_combination hθm2)

/-- **The one-ended persistence lemma.** -/
theorem d_eq_zero [CharZero K] (E : PersistEnv K p q) : ∀ x : ℤ, (q : ℤ) ∣ x → E.d x = 0 := by
  by_cases ha : E.a = 0
  · exact E.d_eq_zero_of_a_zero ha
  · exact E.d_eq_zero_of_a_ne ha

end PersistEnv

end SkewRestorationClock.Domino
