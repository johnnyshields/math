/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.Regular
import SkewExistenceAyb.Shifted.WeightedSites

/-!
# The regular class: every moving product on the sites vanishes

`subsec:equal-head`, used again for the layer at `n` in `subsec:shifted-axis`.  On the class `ρ`
modulo `r` with `ρ` and `ρ + v` off `r ℤ`, the positions are `ρ + κ r`, `κ < M`, and the sites are
`a = β r`.  The telescoped identity of `Regular.regular_telescope` holds at every window position,
and with the lower sum `t` read cyclically (`legCyc`) it is the hypothesis of
`Shifted.regular_products_vanish`.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset

variable {K : Type*} [Field K]

/-- A list periodic by `P` below the bound `J` takes equal values at positions equal modulo `P`. -/
theorem guard_cast {α : Type*} {f : ℕ → α} {M r J : ℕ} [NeZero M]
    (h : ∀ j, j + M * r ≤ J → f (j + M * r) = f j) (ρ m : ℕ) (hm : ρ + m * r ≤ J)
    (e : ZMod M) (he : e = (m : ZMod M)) : f (ρ + e.val * r) = f (ρ + m * r) := by
  have ev : e.val = m % M := by rw [he, ZMod.val_natCast]
  have split : ρ + m * r = (ρ + (m % M) * r) + (m / M) * (M * r) := by
    conv_lhs => rw [← Nat.mod_add_div m M]
    ring
  have guarded : ∀ t j, j + t * (M * r) ≤ J → f (j + t * (M * r)) = f j := by
    intro t
    induction t with
    | zero => intro j _; simp
    | succ t ih =>
      intro j hj
      have : j + (t + 1) * (M * r) = (j + t * (M * r)) + M * r := by ring
      rw [this, h _ (by rw [← this]; exact hj), ih j (by nlinarith)]
  rw [ev]
  conv_rhs => rw [split]
  exact (guarded _ _ (by rw [← split]; exact hm)).symm

/-- The lower sum on the `a`-leg depends on `j` through its class modulo `r`. -/
theorem armSum_class (x W : ℕ → ℕ → K) {n u₀ r : ℕ}
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b) (a ρ κ : ℕ) :
    armSum x W n u₀ a (ρ + κ * r) = armSum x W n u₀ a ρ := by
  unfold armSum
  refine sum_congr rfl fun u hu => ?_
  rw [mem_Ico] at hu
  have p := per u (by omega) (by omega)
  rw [periodic_mul p κ ρ, show ρ + κ * r + u = (ρ + u) + κ * r by ring,
    periodic_mul p κ (ρ + u)]

/-- **`eq:two-weighted-sites` on the telescoped identity of `eq:minimum-products`.**  `Sb β` says
that `a = β r` is a site of the class, and `A` the set of admissible positions.  Taken as
hypotheses: the equation on admissible triples (`hmin`), the vanishing of the higher moving
products (`hi`), that a carrier whose shift `c + u₀` is off `r ℤ` has no move at the current grade
(`cur`; `Weights.carrier_zero_current`), the period `r` of the lists of lower grades and `M r` of
`W_v`, the cyclic reading of the lower sum `t` on the window (`legCyc`), and the numerical
hypotheses of `Shifted.regular_products_vanish`. -/
theorem regular_window [CharZero K] (x W : ℕ → ℕ → K) {n u₀ r M B ρ : ℕ} [NeZero M]
    (hu₀ : u₀ ≤ n) (hru : r ∣ u₀) (hrB : r ∣ B)
    (hρ : ¬ r ∣ ρ) (hρv : ¬ r ∣ ρ + (n - u₀))
    (per : ∀ u, u₀ < u → u ≤ n → ∀ b, W (n - u) (b + r) = W (n - u) b)
    (perP : ∀ b, W (n - u₀) (b + M * r) = W (n - u₀) b)
    (x0 : ∀ u, x u 0 = 0) (A : ℕ → Prop) (A0 : A 0) (Sb : ℕ → Prop)
    (hmin : ∀ i j k, A i → A j → A k → i + j + k + n = B → cycSum x W n i j k = 0)
    (hi : ∀ u < u₀, ∀ c b, A c → A b → mv x W n u c b = 0)
    (cur : ∀ c b, A c → ¬ r ∣ c + u₀ → mv x W n u₀ c b = 0)
    (hfit : ∀ β, Sb β → ∀ κ < M, A (β * r) ∧ A (ρ + κ * r) ∧ A (β * r + (ρ + κ * r))
      ∧ A (B - n - β * r - (ρ + κ * r)) ∧ β * r + (ρ + κ * r) + n ≤ B)
    (legCyc : ∀ j, j + M * r + n ≤ B →
      legSum x W n u₀ B (j + M * r) = legSum x W n u₀ B j)
    (s R q b₁ : ℤ) (hs : s = ((u₀ / r : ℕ) : ℤ))
    (Mq : (M : ℤ) ∣ q) (MR : (M : ℤ) ∣ R)
    (Ab₁ : 0 ≤ b₁ ∧ Sb b₁.toNat) (Mb₁ : (M : ℤ) ∣ b₁ + s)
    (A₂ : 0 ≤ 2 * q - 1 ∧ Sb (2 * q - 1).toNat)
    (A₃ : 0 ≤ R - s - (2 * q - 1) ∧ Sb (R - s - (2 * q - 1)).toNat)
    (skew : x u₀ ((R - s - (2 * q - 1)).toNat * r) = -x u₀ ((2 * q - 1).toNat * r)) :
    ∀ β, Sb β → ∀ κ < M, mv x W n u₀ (β * r) (ρ + κ * r) = 0 := by
  classical
  let μ : ZMod M := ((u₀ / r : ℕ) : ZMod M)
  let x' : ℤ → K := fun b => x u₀ (b.toNat * r)
  let τ : ZMod M → K := fun κ => legSum x W n u₀ B (ρ + κ.val * r)
  let w : ZMod M → K := fun κ => W (n - u₀) (ρ + κ.val * r)
  let c' : ℤ → K := fun b => armSum x W n u₀ (b.toNat * r) ρ
  have tel : ∀ b : ℤ, (0 ≤ b ∧ Sb b.toNat) → ∀ κ : ZMod M,
      τ (κ + b) - τ κ = x' b * (w κ - w (κ + b + (s : ZMod M))) + c' b := by
    intro b hb κ
    obtain ⟨β, rfl⟩ := Int.eq_ofNat_of_zero_le hb.1
    have hSb : Sb β := by simpa using hb.2
    have hκ := ZMod.val_lt κ
    obtain ⟨hAa, hAj, hAaj, hAk, hfn⟩ := hfit β hSb κ.val hκ
    set a := β * r with ha
    set j := ρ + κ.val * r with hj
    set k := B - n - a - j with hk
    have hsum : a + j + k + n = B := by omega
    have hra : r ∣ a := dvd_mul_left r β
    have hnd1 : ¬ r ∣ j + u₀ := by
      intro h
      apply hρ
      have := Nat.dvd_sub h (dvd_add (dvd_mul_left r κ.val) hru)
      rwa [show j + u₀ - (κ.val * r + u₀) = ρ by omega] at this
    have hnd2 : ¬ r ∣ a + j + u₀ := by
      intro h
      apply hρ
      have := Nat.dvd_sub h (dvd_add (dvd_add hra (dvd_mul_left r κ.val)) hru)
      rwa [show a + j + u₀ - (a + κ.val * r + u₀) = ρ by omega] at this
    have hnd3 : ¬ r ∣ k + u₀ := by
      intro h
      apply hρv
      have h1 := Nat.dvd_sub hrB h
      have h2 := Nat.dvd_sub h1 (dvd_add hra (dvd_mul_left r κ.val))
      rwa [show B - (k + u₀) - (a + κ.val * r) = ρ + (n - u₀) by omega] at h2
    have T := regular_telescope x W hu₀ hsum hra per x0
      (fun u hu => by
        unfold triple
        rw [hi u hu _ _ hAa hAj, hi u hu _ _ hAj hAk, hi u hu _ _ hAk hAa]
        ring)
      (fun u hu => by
        unfold triple
        rw [hi u hu _ _ A0 hAaj, hi u hu _ _ hAaj hAk, hi u hu _ _ hAk A0]
        ring)
      (cur _ _ hAj hnd1) (cur _ _ hAk hnd3) (cur _ _ hAaj hnd2) (cur _ _ hAk hnd3)
      (hmin _ _ _ hAa hAj hAk hsum)
      (hmin _ _ _ A0 hAaj hAk (by omega))
    have hmj : ρ + (κ.val + β) * r = a + j := by rw [ha, hj]; ring
    have lhs : τ (κ + ((β : ℤ) : ZMod M)) = legSum x W n u₀ B (a + j) := by
      have e : κ + ((β : ℤ) : ZMod M) = ((κ.val + β : ℕ) : ZMod M) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      have g := guard_cast (f := legSum x W n u₀ B) (M := M) (r := r) (J := B - n)
        (fun j' hj' => legCyc j' (by omega)) ρ (κ.val + β) (by rw [hmj]; omega) _ e
      change legSum x W n u₀ B (ρ + (κ + ((β : ℤ) : ZMod M)).val * r) = _
      rw [g, hmj]
    have rhsw : w (κ + ((β : ℤ) : ZMod M) + ((s : ℤ) : ZMod M)) = W (n - u₀) (j + a + u₀) := by
      have e : κ + ((β : ℤ) : ZMod M) + ((s : ℤ) : ZMod M)
          = ((κ.val + β + u₀ / r : ℕ) : ZMod M) := by
        rw [hs, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add,
          ZMod.natCast_zmod_val]
      have g := guard_cast (f := W (n - u₀)) (M := M) (r := r) (J := ρ + (κ.val + β + u₀ / r) * r)
        (fun j' _ => perP j') ρ (κ.val + β + u₀ / r) le_rfl _ e
      change W (n - u₀) (ρ + (κ + ((β : ℤ) : ZMod M) + ((s : ℤ) : ZMod M)).val * r) = _
      rw [g, show ρ + (κ.val + β + u₀ / r) * r = j + a + u₀ by
        rw [hj, ha, add_mul, add_mul, Nat.div_mul_cancel hru]; ring]
    have cc : c' (β : ℤ) = armSum x W n u₀ a j := by
      change armSum x W n u₀ ((β : ℤ).toNat * r) ρ = _
      rw [Int.toNat_natCast, hj, armSum_class x W per]
    have xx : x' (β : ℤ) = x u₀ a := by
      change x u₀ ((β : ℤ).toNat * r) = _
      rw [Int.toNat_natCast]
    rw [lhs, rhsw, cc, xx]
    change _ - legSum x W n u₀ B j = _
    unfold mv at T
    linear_combination T
  intro β hSb κ hκ
  have key := Shifted.regular_products_vanish τ w x' c' s R q b₁
    (fun b => 0 ≤ b ∧ Sb b.toNat) tel Mq MR Ab₁ Mb₁ A₂ A₃ skew (β : ℤ) ⟨by simp, by simpa using hSb⟩
    ((κ : ℕ) : ZMod M)
  have kv : (((κ : ℕ) : ZMod M)).val = κ := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hκ]
  have e : ((κ : ℕ) : ZMod M) + ((β : ℤ) : ZMod M) + ((s : ℤ) : ZMod M)
      = ((κ + β + u₀ / r : ℕ) : ZMod M) := by
    rw [hs, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_add]
  have g := guard_cast (f := W (n - u₀)) (M := M) (r := r) (J := ρ + (κ + β + u₀ / r) * r)
    (fun j' _ => perP j') ρ (κ + β + u₀ / r) le_rfl _ e
  have xx : x' (β : ℤ) = x u₀ (β * r) := by
    change x u₀ ((β : ℤ).toNat * r) = _
    rw [Int.toNat_natCast]
  simp only [w, kv] at key
  rw [g, xx] at key
  unfold mv
  rw [show ρ + (κ + β + u₀ / r) * r = (ρ + κ * r) + β * r + u₀ by
    rw [add_mul, add_mul, Nat.div_mul_cancel hru]; ring] at key
  exact key

end SkewExistenceAyb.CyclicPass
