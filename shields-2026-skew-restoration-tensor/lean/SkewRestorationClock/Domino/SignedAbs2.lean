/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SignedAbs2.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.SignedAbs1

/-!
# `lem:signed`, the blue level at nongridded classes

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`sec:lifts`, `lem:signed`): "Subtraction shows that the increment term itself vanishes on every
lift. [...] All active shifts together give period `q` by `eq:generate`."

* `closure_period`: translations fixing a function on a class, closed under the generators of
  `eq:generate` and `p`, are fixed by the whole subgroup.
* `SignedEnv.shift_nongrid`: for every active shift `n`, `g (j + n) = g j` at every `j`
  different from the grid class `w` and its reflection `s - 2 w`.
* `SignedEnv.g_regular_off`: so `g (j + q) = g j` there.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

variable {K : Type*} [Field K] [CharZero K] {p q : ℕ}

theorem closure_period {F : ℤ → K} {p q : ℕ} (hp : 0 < p) (hFp : ∀ y, F (y + p) = F y)
    (S : ℤ → Prop) (hS : ∀ y z : ℤ, S y → (q : ℤ) ∣ z → S (y + z))
    (gens : Set ℤ) (hgen : ∀ n ∈ gens, (q : ℤ) ∣ n ∧ ∀ m, S m → F (m + n) = F m)
    (hpq : q ∣ p) :
    ∀ y ∈ AddSubgroup.closure (insert (p : ℤ) gens), (q : ℤ) ∣ y ∧ ∀ m, S m → F (m + y) = F m := by
  intro y hy
  let C : Set ℤ := {y | (q : ℤ) ∣ y ∧ ∀ m, S m → F (m + y) = F m}
  have hadd : ∀ y₁ y₂, y₁ ∈ C → y₂ ∈ C → y₁ + y₂ ∈ C := by
    intro y₁ y₂ h₁ h₂
    refine ⟨dvd_add h₁.1 h₂.1, fun m hm => ?_⟩
    rw [← add_assoc, h₂.2 _ (hS m y₁ hm h₁.1), h₁.2 m hm]
  have hmul : ∀ (k : ℕ) y, y ∈ C → (k : ℤ) * y ∈ C := by
    intro k y hy
    induction k with
    | zero => exact ⟨by simp, fun m _ => by simp⟩
    | succ k ih =>
      have := hadd _ _ ih hy
      rwa [show ((k + 1 : ℕ) : ℤ) * y = k * y + y by push_cast; ring]
  have hneg : ∀ y, y ∈ C → -y ∈ C := by
    intro y hy
    refine ⟨dvd_neg.mpr hy.1, fun m hm => ?_⟩
    have hk := (hmul (p - 1) y hy).2 m hm
    have hcast : (((p - 1 : ℕ)) : ℤ) = (p : ℤ) - 1 := by
      have : 1 ≤ p := hp
      push_cast [Nat.cast_sub this]; ring
    rw [hcast] at hk
    have hper := per_add_mul (F := F) (c := (p : ℤ)) hFp (m + ((p : ℤ) - 1) * y) (-y)
    have e : m + ((p : ℤ) - 1) * y + (-y) * p = m + -y := by ring
    rw [e] at hper
    rw [hper, hk]
  let H : AddSubgroup ℤ :=
    { carrier := C
      add_mem' := fun {a b} ha hb => hadd a b ha hb
      zero_mem' := ⟨dvd_zero _, fun m _ => by simp⟩
      neg_mem' := fun {a} ha => hneg a ha }
  have hclos : AddSubgroup.closure (insert (p : ℤ) gens) ≤ H := by
    rw [AddSubgroup.closure_le]
    intro y hy
    rcases hy with rfl | hy
    · exact ⟨by exact_mod_cast hpq, fun m _ => hFp m⟩
    · exact hgen y hy
  exact hclos hy

/-- The triple identity at one gridded and two nongridded arguments, for lifts of the class. -/
theorem SignedEnv.hE_grid (E : SignedEnv K p q) (i j : ℤ) (hi : i ≡ E.w [ZMOD q])
    (hj : ¬ j ≡ E.w [ZMOD q]) (hlow : LowRep p E.Λ i ∨ LowRep p E.Λ j ∨ LowRep p E.Λ (E.s - i - j)) :
    tripleE E.f E.g E.Θ E.β i j (E.s - i - j) = E.Rf (i % q) (j % q) :=
  E.hE_low i j (fun h => hj h.2.1) hlow

theorem SignedEnv.g_period_off (E : SignedEnv K p q) {j : ℤ} (hj : ¬ j ≡ E.w [ZMOD q])
    (hj' : ¬ j ≡ E.s - 2 * E.w [ZMOD q]) : E.g (j + q) = E.g j := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast E.hq
  have hmod : ∀ (a k : ℤ), a + k * q ≡ a [ZMOD q] := fun a k =>
    Int.modEq_iff_dvd.mpr ⟨-k, by ring⟩
  have hmodr : ∀ (a k : ℤ), (a + k * q) % q = a % q := fun a k => by
    rw [Int.add_mul_emod_self_right]
  set j₀ : ℤ := j % q with hj₀def
  have hj₀j : j₀ ≡ j [ZMOD q] := Int.mod_modEq j q
  have hj₀ : ¬ j₀ ≡ E.w [ZMOD q] := fun h => hj (hj₀j.symm.trans h)
  have hj₀' : ¬ j₀ ≡ E.s - 2 * E.w [ZMOD q] := fun h => hj' (hj₀j.symm.trans h)
  have hj₀nn : 0 ≤ j₀ := Int.emod_nonneg _ hqZ.ne'
  have hj₀lt : j₀ < q := Int.emod_lt_of_pos _ hqZ
  have hlcls : ∀ i : ℤ, i ≡ E.w [ZMOD q] → ¬ E.s - i - j₀ ≡ E.w [ZMOD q] := by
    intro i hi h
    apply hj₀'
    have h1 : E.s - i - j₀ ≡ E.s - E.w - j₀ [ZMOD q] := ((Int.ModEq.refl _).sub hi).sub (Int.ModEq.refl _)
    have h2 := (Int.ModEq.refl (E.s - E.w)).sub (h1.symm.trans h)
    rw [show E.s - E.w - (E.s - E.w - j₀) = j₀ by ring] at h2
    rw [show E.s - E.w - E.w = E.s - 2 * E.w by ring] at h2
    exact h2
  have hgridcls : ∀ m : ℤ, (q : ℤ) ∣ m → E.hh + m ≡ E.w [ZMOD q] := fun m hm =>
    ((Int.modEq_zero_iff_dvd.mpr hm).add_left E.hh |>.trans (by simpa using E.hhh))
  -- the fiber hypothesis in the form of grid_fiber
  have hfibE : ∀ (m : ℤ), (q : ℤ) ∣ m → ∀ k : ℤ,
      LowRep p E.Λ (E.hh + m) ∨ LowRep p E.Λ (j₀ + k * q) →
      tripleE E.f E.g E.Θ E.β (E.hh + m) (j₀ + k * q) (E.s - (E.hh + m) - (j₀ + k * q)) =
        E.Rf ((E.hh + m) % q) (j₀ % q) := by
    intro m hm k hlow
    have hjk : ¬ j₀ + k * q ≡ E.w [ZMOD q] := fun h => hj₀ ((hmod j₀ k).symm.trans h)
    rw [E.hE_grid _ _ (hgridcls m hm) hjk (by rcases hlow with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]), hmodr]
  have hnongrid_f := fun y (hy : ¬ y ≡ E.w [ZMOD q]) => (E.nongrid hy).1
  have hnongrid_g := fun y (hy : ¬ y ≡ E.w [ZMOD q]) => (E.nongrid hy).2
  -- period x on the class
  have hxper : ∀ y : ℤ, y ≡ j₀ [ZMOD q] → E.g (y + E.x) = E.g y := by
    intro y hy
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hy.symm
    have hyk : y = j₀ + k * q := by linarith
    have hi := hgridcls E.x E.hxq
    have hℓ : LowRep p E.Λ (E.hh + E.x) :=
      ⟨E.hh + E.x, Int.ModEq.refl _, by have := E.hhΛ.1; have := E.hx0; omega, E.hhΛ.2⟩
    have hfib := (grid_fiber (lam := E.w + E.b) E.hp E.hqp E.hgp E.hA E.hβ E.hhh E.hΘ E.A_w
      hnongrid_f E.hβskew hnongrid_g E.hgref hi hj₀ (hlcls _ hi)
      (fun k => hfibE E.x E.hxq k (Or.inl hℓ))).1 k
    rw [show E.hh + E.x - E.hh = E.x by ring] at hfib
    have := (mul_eq_zero.mp hfib).resolve_left E.hθx
    rw [hyk]
    exact (sub_eq_zero.mp this).symm
  -- the period d = gcd x p
  have hqd : q ∣ Int.gcd E.x p :=
    Int.dvd_gcd E.hxq (by exact_mod_cast E.hqp : (q : ℤ) ∣ (p : ℤ))
  obtain ⟨N, hN0⟩ := hqd
  have hN : (Int.gcd E.x p : ℤ) = q * N := by exact_mod_cast hN0
  have hNpos : 0 < N := by
    have hg0 : 0 < (Int.gcd E.x p : ℤ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right E.x (by exact_mod_cast E.hp.ne')
    rw [hN] at hg0
    have : (0 : ℤ) < N := pos_of_mul_pos_right hg0 hqZ.le
    exact_mod_cast this
  have hdper : ∀ y : ℤ, y ≡ j₀ [ZMOD q] → E.g (y + (Int.gcd E.x p : ℤ)) = E.g y := fun y hy =>
    class_period E.hxq E.hgp hxper hy
  have hdper' : ∀ y : ℤ, y ≡ j₀ [ZMOD q] → ∀ t : ℤ, E.g (y + t * (Int.gcd E.x p : ℤ)) = E.g y := by
    intro y hy t
    have hstep : ∀ t : ℤ, E.g (y + (t + 1) * (Int.gcd E.x p : ℤ)) = E.g (y + t * (Int.gcd E.x p : ℤ)) := by
      intro t
      have hcl : y + t * (Int.gcd E.x p : ℤ) ≡ j₀ [ZMOD q] := by
        rw [hN]
        have : y + t * (q * N) = y + (t * N) * q := by ring
        rw [this]; exact (hmod y _).trans hy
      have := hdper _ hcl
      rw [show y + (t + 1) * (Int.gcd E.x p : ℤ) = y + t * (Int.gcd E.x p : ℤ) + (Int.gcd E.x p : ℤ) by ring]
      exact this
    have := per_add_mul (F := fun t : ℤ => E.g (y + t * (Int.gcd E.x p : ℤ))) (c := 1) hstep 0 t
    simpa using this
  -- every active shift acts trivially on the class
  have hact : ∀ n : ℤ, (q : ℤ) ∣ n → E.Θ (E.hh + n) ≠ 0 → ∀ y : ℤ, y ≡ j₀ [ZMOD q] →
      E.g (y + n) = E.g y := by
    intro n hnq hθn y hy
    have hi := hgridcls n hnq
    have hfib := (grid_fiber_range (n := N) hNpos (lam := E.w + E.b) (hh := E.hh)
      (hA := E.hA) (hβ := E.hβ) (hhh := E.hhh) (hΘ := E.hΘ) (hA0 := E.A_w) (hf := hnongrid_f)
      (hβskew := E.hβskew) (hgx := hnongrid_g) (hgref := E.hgref) (i := E.hh + n) (j₀ := j₀)
      (Rc := E.Rf ((E.hh + n) % q) (j₀ % q)) hi hj₀ (hlcls _ hi) ?_ ?_).1
    · -- reduce an arbitrary lift
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hy.symm
      have hyk : y = j₀ + k * q := by linarith
      set r := k % (N : ℤ) with hr
      set t := k / (N : ℤ) with ht
      have hNZ : (0 : ℤ) < N := by exact_mod_cast hNpos
      have hrnn : 0 ≤ r := Int.emod_nonneg _ hNZ.ne'
      have hrlt : r < N := Int.emod_lt_of_pos _ hNZ
      have hkrt : k = r + N * t := by
        have := Int.mul_ediv_add_emod k N; linarith
      have hy' : (j₀ + r * q) + t * (Int.gcd E.x p : ℤ) = y := by
        rw [hyk, hN, hkrt]; ring
      have hy'cl : j₀ + r * q ≡ j₀ [ZMOD q] := hmod j₀ r
      have hy'ncl : j₀ + r * q + n ≡ j₀ [ZMOD q] :=
        (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hnq : (q : ℤ) ∣ _) : j₀ + r * q + n ≡ j₀ + r * q [ZMOD q]).trans hy'cl
      have e1 := hdper' (j₀ + r * q) hy'cl t
      have e2 := hdper' (j₀ + r * q + n) hy'ncl t
      rw [hy'] at e1
      rw [show y + n = j₀ + r * q + n + t * (Int.gcd E.x p : ℤ) by rw [← hy']; ring, e2]
      rw [e1]
      have := hfib r hrnn (by exact_mod_cast hrlt)
      rw [show E.hh + n - E.hh = n by ring] at this
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hθn)).symm
    · intro k
      have := hdper (j₀ + k * q) (hmod j₀ k)
      rw [hN] at this
      rw [show j₀ + (k + N) * q = j₀ + k * q + q * N by ring]
      exact this
    · intro k hk0 hk1
      have hdle : (Int.gcd E.x p : ℤ) ≤ E.x := Int.le_of_dvd E.hx0 (Int.gcd_dvd_left E.x p)
      have hkk : (k + 1) * (q : ℤ) ≤ N * q := mul_le_mul_of_nonneg_right (by omega) hqZ.le
      refine hfibE n hnq k (Or.inr ⟨j₀ + k * q, Int.ModEq.refl _, ?_, ?_⟩)
      · have : 0 ≤ k * (q : ℤ) := mul_nonneg hk0 hqZ.le
        omega
      · have := E.hhΛ
        rw [hN] at hdle
        nlinarith
  -- the closure argument
  have hq1 := closure_period (F := E.g) E.hp E.hgp (fun y => y ≡ j₀ [ZMOD q])
    (fun y z hy hz => (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hz :
      (q : ℤ) ∣ _) : y + z ≡ y [ZMOD q]).trans hy)
    {n : ℤ | 0 < n ∧ n < p ∧ E.Θ (E.hh + n) ≠ 0 ∧ (q : ℤ) ∣ n}
    (fun n hn => ⟨hn.2.2.2, fun m hm => hact n hn.2.2.2 hn.2.2.1 m hm⟩) E.hqp
    (q : ℤ) (E.hgen q (dvd_refl _))
  have := hq1.2 j hj₀j.symm
  exact this

end SkewRestorationClock.Domino
