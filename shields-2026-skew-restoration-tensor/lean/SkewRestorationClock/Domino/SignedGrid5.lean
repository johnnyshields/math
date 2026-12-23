/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedGrid5.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedGrid4

/-!
# `lem:signed`, two gridded arguments

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`, `eq:two-grid`): "Write `G_n = g(h + n)`. [...] At `n = m = 0` the
constant is zero.  Input `h` is low, so `n = 0` gives `G_m = G_0` at each active `m`.  Taking
`n = x`, if `G_m ≠ G_0` then `θ_m = 0` and `G_{m+x} = G_m`.  Each such value persists on its entire
orbit, so the complementary level is invariant too.  This gives period `d_0`.  For another active
`n`, take the low representatives of the input `h + m` in `[0, d_0 - 1]`. [...] By `eq:generate` the
list is constant."

`two_grid_const`: from
`θ_n (G_m - G_{m+n}) + θ_m (G_n - G_{m+n}) = 0` (for `n, m ∈ q ℤ` with one of `h + n`, `h + m` low), a
low active `x`, low representatives `[0, gcd(x, p))`, and generation by the active shifts and `p`,
the list `G` is constant on `q ℤ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K]

theorem two_grid_const {p q : ℕ} (hp : 0 < p) (hqp : q ∣ p) {x : ℤ} (hxq : (q : ℤ) ∣ x)
    (G θ : ℤ → K) (hGp : ∀ m, G (m + p) = G m)
    (hx : 0 < x ∧ x < p ∧ θ x ≠ 0)
    (LowC : ℤ → Prop)
    (hT : ∀ n m : ℤ, (q : ℤ) ∣ n → (q : ℤ) ∣ m → (LowC n ∨ LowC m) →
      θ n * (G m - G (m + n)) + θ m * (G n - G (m + n)) = 0)
    (hlow0 : LowC 0) (hlowx : LowC x) (hlowd : ∀ m : ℤ, 0 ≤ m → m < Int.gcd x p → LowC m)
    (hgen : ∀ y : ℤ, (q : ℤ) ∣ y →
      y ∈ AddSubgroup.closure (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ θ n ≠ 0 ∧ (q : ℤ) ∣ n})) :
    ∀ m : ℤ, (q : ℤ) ∣ m → G m = G 0 := by
  classical
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  -- P1: θ m ≠ 0 forces G m = G 0
  have P1 : ∀ m : ℤ, (q : ℤ) ∣ m → θ m ≠ 0 → G m = G 0 := by
    intro m hm hθm
    have := hT 0 m (dvd_zero _) hm (Or.inl hlow0)
    simp only [zero_add, sub_self, mul_zero, add_zero] at this
    have h2 : θ m * (G 0 - G m) = 0 := by linear_combination this
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hθm)).symm
  -- P2: the orbit step
  have P2 : ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 → G (m + x) = G m := by
    intro m hm hGm
    have hθm : θ m = 0 := by
      by_contra h; exact hGm (P1 m hm h)
    have := hT x m hxq hm (Or.inl hlowx)
    rw [hθm, zero_mul, add_zero] at this
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx.2.2)).symm
  -- the orbit of a nonconstant value
  have orb : ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 → ∀ k : ℕ, G (m + k * x) = G m ∧ (q : ℤ) ∣ m + k * x := by
    intro m hm hGm k
    induction k with
    | zero => simp [hm]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hne : G (m + k * x) ≠ G 0 := by rw [h1]; exact hGm
      have := P2 _ h2 hne
      refine ⟨?_, ?_⟩
      · rw [show m + ((k + 1 : ℕ) : ℤ) * x = m + k * x + x by push_cast; ring, this, h1]
      · rw [show m + ((k + 1 : ℕ) : ℤ) * x = m + k * x + x by push_cast; ring]
        exact dvd_add h2 hxq
  -- gcd data
  set d : ℕ := Int.gcd x p with hd
  have hdp : (d : ℤ) ∣ p := Int.gcd_dvd_right x p
  have hdx : (d : ℤ) ∣ x := Int.gcd_dvd_left x p
  obtain ⟨p', hp'⟩ := hdp
  obtain ⟨x', hx'⟩ := hdx
  have hqd0 : (q : ℤ) ∣ (d : ℤ) := by
    have : q ∣ Int.gcd x p := Int.dvd_gcd hxq (by exact_mod_cast hqp : (q : ℤ) ∣ (p : ℤ))
    exact_mod_cast this
  have hdpos : 0 < (d : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_right x (by exact_mod_cast hp.ne')
  have hp'pos : 0 < p' := by
    have : 0 < (d : ℤ) * p' := by rw [← hp']; exact hpZ
    exact pos_of_mul_pos_right this hdpos.le
  have hB := Int.gcd_eq_gcd_ab x p
  -- period d on nonconstant values
  have per_d : ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 → G (m + d) = G m := by
    intro m hm hGm
    set a := Int.gcdA x p with ha
    set b := Int.gcdB x p with hb
    set a' := a % p' with ha'
    have ha'nn : 0 ≤ a' := Int.emod_nonneg _ hp'pos.ne'
    have hadiv : a' + p' * (a / p') = a := by
      have := Int.mul_ediv_add_emod a p'
      linarith
    have hdecomp : (d : ℤ) = a' * x + p * (x' * (a / p') + b) := by
      have h1 : (d : ℤ) = x * a + p * b := hB
      have h2 : p' * x = p * x' := by
        calc p' * x = p' * (d * x') := by rw [← hx']
          _ = (d * p') * x' := by ring
          _ = p * x' := by rw [← hp']
      calc (d : ℤ) = x * (a' + p' * (a / p')) + p * b := by rw [hadiv]; exact h1
        _ = a' * x + (p' * x) * (a / p') + p * b := by ring
        _ = a' * x + p * (x' * (a / p') + b) := by rw [h2]; ring
    have hnat : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg ha'nn
    have h3 := (orb m hm hGm a'.toNat).1
    rw [hnat] at h3
    have hper := per_add_mul (F := G) (c := (p : ℤ)) hGp (m + a' * x) (x' * (a / p') + b)
    rw [show m + (d : ℤ) = m + a' * x + (x' * (a / p') + b) * p by rw [hdecomp]; ring, hper, h3]
  -- orbit of d
  have orb_d : ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 → ∀ k : ℕ, G (m + k * d) = G m ∧ (q : ℤ) ∣ m + k * d := by
    intro m hm hGm k
    induction k with
    | zero => simp [hm]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hne : G (m + k * d) ≠ G 0 := by rw [h1]; exact hGm
      have := per_d _ h2 hne
      refine ⟨?_, ?_⟩
      · rw [show m + ((k + 1 : ℕ) : ℤ) * d = m + k * d + d by push_cast; ring, this, h1]
      · rw [show m + ((k + 1 : ℕ) : ℤ) * d = m + k * d + d by push_cast; ring]
        exact dvd_add h2 hqd0
  -- the complementary level is invariant too
  have per_all : ∀ m : ℤ, (q : ℤ) ∣ m → G (m + d) = G m := by
    intro m hm
    by_cases hGm : G m ≠ G 0
    · exact per_d m hm hGm
    · push Not at hGm
      by_contra hne
      have hne' : G (m + d) ≠ G 0 := by
        intro h; apply hne; rw [h, hGm]
      have hm' : (q : ℤ) ∣ m + d := dvd_add hm hqd0
      -- m = (m + d) + (p' - 1) d - p
      have hk := (orb_d (m + d) hm' hne' (p'.toNat - 1)).1
      have hp'nat : ((p'.toNat : ℕ) : ℤ) = p' := Int.toNat_of_nonneg hp'pos.le
      have hcast : (((p'.toNat - 1 : ℕ)) : ℤ) = p' - 1 := by
        have : 1 ≤ p'.toNat := by omega
        push_cast [Nat.cast_sub this, hp'nat]; ring
      rw [hcast] at hk
      have hper := per_add_mul (F := G) (c := (p : ℤ)) hGp (m + d + (p' - 1) * d) (-1)
      have e : m + d + (p' - 1) * d + (-1) * p = m := by rw [hp']; ring
      rw [e] at hper
      have : G m = G (m + d) := by
        rw [hper, hk]
      exact hne' (by rw [← this]; exact hGm)
  have hGdAny : ∀ y : ℤ, (q : ℤ) ∣ y → ∀ t : ℤ, G (y + t * d) = G y := by
    intro y hy
    have hstep : ∀ t : ℤ, G (y + (t + 1) * d) = G (y + t * d) := fun t => by
      have := per_all (y + t * d) (dvd_add hy (dvd_mul_of_dvd_right hqd0 t))
      rw [show y + (t + 1) * d = y + t * d + d by ring]; exact this
    intro t
    have := per_add_mul (F := fun t : ℤ => G (y + t * d)) (c := 1) hstep 0 t
    simpa using this
  -- invariance under an active shift n
  have P4 : ∀ n : ℤ, 0 < n → n < p → (q : ℤ) ∣ n → θ n ≠ 0 → ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 →
      G (m + n) = G m := by
    intro n hn0 hnp hnq hθn m hm hGm
    set m₀ := m % (d : ℤ) with hm₀
    have hm₀nn : 0 ≤ m₀ := Int.emod_nonneg _ hdpos.ne'
    have hm₀lt : m₀ < d := Int.emod_lt_of_pos _ hdpos
    have hmd : m₀ + d * (m / d) = m := by
      have := Int.mul_ediv_add_emod m d
      linarith
    have hm₀q : (q : ℤ) ∣ m₀ := by
      have : m₀ = m - d * (m / d) := by linarith
      rw [this]; exact dvd_sub hm (dvd_mul_of_dvd_left hqd0 _)
    have hGm₀ : G m₀ = G m := by
      have := hGdAny m₀ hm₀q (m / d)
      rw [show m₀ + m / d * d = m by rw [mul_comm]; exact hmd] at this
      exact this.symm
    have hS₀ : G m₀ ≠ G 0 := by rw [hGm₀]; exact hGm
    have hθm₀ : θ m₀ = 0 := by
      by_contra h; exact hS₀ (P1 m₀ hm₀q h)
    have hlow : LowC m₀ := hlowd m₀ hm₀nn hm₀lt
    have := hT n m₀ hnq hm₀q (Or.inr hlow)
    rw [hθm₀, zero_mul, add_zero] at this
    have h1 : G (m₀ + n) = G m₀ := (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθn)).symm
    have h2 := hGdAny (m₀ + n) (dvd_add hm₀q hnq) (m / d)
    have e : m₀ + n + m / d * d = m + n := by
      have : m₀ + m / d * d = m := by rw [mul_comm]; exact hmd
      linarith
    rw [e] at h2
    rw [h2, h1, hGm₀]
  -- the subgroup of translations fixing the nonconstant values
  let C : Set ℤ := {y | (q : ℤ) ∣ y ∧ ∀ m : ℤ, (q : ℤ) ∣ m → G m ≠ G 0 → G (m + y) = G m}
  have hCadd : ∀ y₁ y₂, y₁ ∈ C → y₂ ∈ C → y₁ + y₂ ∈ C := by
    intro y₁ y₂ h₁ h₂
    refine ⟨dvd_add h₁.1 h₂.1, fun m hm hGm => ?_⟩
    have e1 := h₁.2 m hm hGm
    have hm1 : (q : ℤ) ∣ m + y₁ := dvd_add hm h₁.1
    have hG1 : G (m + y₁) ≠ G 0 := by rw [e1]; exact hGm
    rw [← add_assoc, h₂.2 _ hm1 hG1, e1]
  have hCmul : ∀ (k : ℕ) y, y ∈ C → (k : ℤ) * y ∈ C := by
    intro k y hy
    induction k with
    | zero => exact ⟨by simp, fun m _ _ => by simp⟩
    | succ k ih =>
      have := hCadd _ _ ih hy
      rwa [show ((k + 1 : ℕ) : ℤ) * y = k * y + y by push_cast; ring]
  have hCneg : ∀ y, y ∈ C → -y ∈ C := by
    intro y hy
    refine ⟨dvd_neg.mpr hy.1, fun m hm hGm => ?_⟩
    have hk := (hCmul (p - 1) y hy).2 m hm hGm
    have hcast : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by
      have : 1 ≤ p := hp
      push_cast [Nat.cast_sub this]; ring
    rw [hcast] at hk
    have hper := per_add_mul (F := G) (c := (p : ℤ)) hGp (m + ((p : ℤ) - 1) * y) (-y)
    have e : m + ((p : ℤ) - 1) * y + (-y) * p = m + -y := by ring
    rw [e] at hper
    rw [hper, hk]
  let H : AddSubgroup ℤ :=
    { carrier := C
      add_mem' := fun {a b} ha hb => hCadd a b ha hb
      zero_mem' := ⟨dvd_zero _, fun m _ _ => by simp⟩
      neg_mem' := fun {a} ha => hCneg a ha }
  have hclos : AddSubgroup.closure (insert (p : ℤ) {n : ℤ | 0 < n ∧ n < p ∧ θ n ≠ 0 ∧ (q : ℤ) ∣ n}) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro y hy
    rcases hy with rfl | ⟨hy0, hyp, hθy, hyq⟩
    · exact ⟨by exact_mod_cast hqp, fun m _ _ => hGp m⟩
    · exact ⟨hyq, fun m hm hGm => P4 y hy0 hyp hyq hθy m hm hGm⟩
  intro m hm
  by_contra hne
  have hmem := hclos (hgen (-m) (dvd_neg.mpr hm))
  have := hmem.2 m hm (fun h => hne h)
  simp only [add_neg_cancel] at this
  exact hne this.symm

end SkewRestorationClock.Domino
