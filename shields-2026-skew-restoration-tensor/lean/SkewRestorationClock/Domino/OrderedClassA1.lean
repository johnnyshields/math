/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedClassA1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead5
import SkewRestorationClock.Domino.OrderedLead1
import SkewRestorationClock.Domino.OrderedPersist
import SkewRestorationClock.Domino.LeadBridge7

/-!
# The leading system: tools for the persistence classes

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`).  For the data `LeadData` of the leading system:

* `cls_eq`: a list repeating under `y ↦ y + q` on a residue class is constant on it.
* `LeadData.leadExpr_period`, `LeadData.eq_int`: the leading equation holds at every integer input.
* `closure_of_gcd`: a finite set of naturals with `gcd = q` generates every multiple of `q`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {K : Type*} [Field K] {p q w h T nmax : ℕ} {Θ z bl c : ℤ → K}

theorem cls_eq {f : ℤ → K} {y0 : ℤ} (hf : ∀ y : ℤ, (y : ZMod q) = (y0 : ZMod q) → f (y + q) = f y)
    (y : ℤ) (hy : (y : ZMod q) = (y0 : ZMod q)) : f y = f y0 := by
  have hd : (q : ℤ) ∣ y - y0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy, sub_self]
  obtain ⟨k, hk⟩ := hd
  have := periodic_cls hf y0 k rfl
  rw [show y = y0 + q * k by linarith]
  exact this

theorem zmod_cast_eq (y u : ℤ) : ((y : ZMod q) = (u : ZMod q)) ↔ y ≡ u [ZMOD q] :=
  ZMod.intCast_eq_intCast_iff y u q

theorem zmod_cast_eq_w (y : ℤ) : ((y : ZMod q) = (w : ZMod q)) ↔ y ≡ (w : ℤ) [ZMOD q] := by
  rw [← zmod_cast_eq]; simp

namespace LeadData

variable (D : LeadData K p q w h T nmax Θ z bl c)
include D

theorem leadExpr_period (ℓ j : ℤ) :
    leadExpr Θ z bl c h T ℓ (j + p) = leadExpr Θ z bl c h T ℓ j := by
  unfold leadExpr
  have e1 : j + p + ℓ - T = (j + ℓ - T) + p := by ring
  have e2 : j + p + ℓ - h = (j + ℓ - h) + p := by ring
  rw [e1, e2]
  simp only [D.hΘp, D.hcp, D.hzp]

theorem eq_int {n : ℕ} (hn : n ≤ nmax) (h2 : h + n < p) :
    ∃ G : ℤ → K, (∀ y, G (y + p) = G y) ∧
      (∀ j : ℤ, leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) j = G j) ∧
      (∀ j : ℤ, ¬ ((j : ZMod q) = w ∧ (T : ZMod q) = w) →
        ¬ ((j : ZMod q) = w ∧ ((j + n - T : ℤ) : ZMod q) = 0) → G (j + q) = G j) := by
  obtain ⟨G, hGp, hE, hG⟩ := D.eq n hn h2
  refine ⟨G, hGp, fun j => ?_, hG⟩
  have hpZ : (0 : ℤ) < p := by exact_mod_cast D.hp
  have hF : ∀ y, (leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) (y + p) - G (y + p)) =
      leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) y - G y := fun y => by
    rw [D.leadExpr_period, hGp]
  have key := periodicZ (m := p)
    (f := fun y => leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) y - G y) hF (j % p) (j / p)
  beta_reduce at key
  rw [Int.emod_add_mul_ediv] at key
  have hr : ((j % (p : ℤ)).toNat : ℤ) = j % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hpZ.ne')
  have hlt : (j % (p : ℤ)).toNat < p := by
    have := Int.emod_lt_of_pos j hpZ
    omega
  have h0 := hE (j % (p : ℤ)).toNat hlt
  rw [hr] at h0
  have : leadExpr Θ z bl c (h : ℤ) (T : ℤ) ((h : ℤ) + n) j - G j = 0 := by
    rw [key, h0]; ring
  exact sub_eq_zero.mp this

end LeadData

theorem closure_of_gcd (S : Finset ℕ) {m : ℕ} (hS : S.gcd id = m) (hdvd : ∀ s ∈ S, m ∣ s) :
    ∀ y : ℤ, (m : ℤ) ∣ y → y ∈ AddSubgroup.closure (((↑) : ℕ → ℤ) '' (S : Set ℕ)) := by
  intro y hy
  have h1 := gcd_mem_closure S
  rw [hS] at h1
  obtain ⟨k, hk⟩ := hy
  rw [hk]
  exact AddSubgroup.zsmul_mem _ h1 k |> fun h => by simpa [mul_comm] using h

end SkewRestorationClock.Domino
