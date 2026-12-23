/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersChain.lean (incident-end signal or its nonvanishing support)
import Mathlib

/-!
# The division chain along the borders

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Starting with the forward parent input, division of the first border product by
that input fixes the opposite input of the first child.  Division of the child's intrinsic product
fixes its forward input.  Continue along the chain."

Over a commutative ring `S` with an ideal `m`, `Cong d A B` says that the power series `A` and `B`
agree modulo `m` through degree `d`.  Let `F 0, …, F r` be the forward inputs (the parent's start
and the `r` children) and `T 1, …, T (r+1)` the turned inputs (the `r` children and the parent's
end), all with constant coefficient `1`.  If each border product `F (i-1) T i` and each child
product `F i T i` agrees with `P` through degree `d`, then every `F i` agrees with `F 0` and every
`T i` with `T 1` (`chain_forward`, `chain_turned`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open PowerSeries

section Chain

variable {S : Type*} [CommRing S] (m : Ideal S) (d : ℕ)

/-- Agreement modulo `m` through degree `d`. -/
def Cong (A B : PowerSeries S) : Prop := ∀ n ≤ d, coeff n (A - B) ∈ m

variable {m d}

theorem Cong.refl (A : PowerSeries S) : Cong m d A A := fun n _ => by simp

theorem Cong.symm {A B : PowerSeries S} (h : Cong m d A B) : Cong m d B A := fun n hn => by
  have := m.neg_mem (h n hn)
  simpa using this

theorem Cong.trans {A B C : PowerSeries S} (h₁ : Cong m d A B) (h₂ : Cong m d B C) :
    Cong m d A C := fun n hn => by
  have := m.add_mem (h₁ n hn) (h₂ n hn)
  simpa using this

theorem Cong.sub_zero {A B : PowerSeries S} (h : Cong m d A B) : ∀ n ≤ d, coeff n (A - B) ∈ m := h

theorem cong_of_sub {A B : PowerSeries S} (h : ∀ n ≤ d, coeff n (A - B) ∈ m) : Cong m d A B := h

/-- A series with all coefficients through `d` in `m`, times any series, has the same property. -/
theorem coeff_mul_mem {X Y : PowerSeries S} (h : ∀ n ≤ d, coeff n X ∈ m) :
    ∀ n ≤ d, coeff n (X * Y) ∈ m := by
  intro n hn
  rw [coeff_mul]
  refine m.sum_mem fun x hx => ?_
  have : x.1 ≤ d := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    omega
  exact m.mul_mem_right _ (h x.1 this)

theorem Cong.mul_right {A B : PowerSeries S} (h : Cong m d A B) (Y : PowerSeries S) :
    Cong m d (A * Y) (B * Y) := by
  intro n hn
  rw [← sub_mul]
  exact coeff_mul_mem h n hn

/-- **Cancelling a series with constant coefficient `1`.** -/
theorem Cong.cancel {A B T : PowerSeries S} (hT : constantCoeff T = 1)
    (h : Cong m d (A * T) (B * T)) : Cong m d A B := by
  have hu : IsUnit T := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hT]; exact isUnit_one
  obtain ⟨u, rfl⟩ := hu
  have := h.mul_right (↑u⁻¹ : PowerSeries S)
  simpa [mul_assoc] using this

variable (F T : ℕ → PowerSeries S) (P : PowerSeries S) {r : ℕ}

theorem chain_forward (hT : ∀ i, constantCoeff (T i) = 1)
    (h₁ : ∀ i, 1 ≤ i → i ≤ r + 1 → Cong m d (F (i - 1) * T i) P)
    (h₂ : ∀ i, 1 ≤ i → i ≤ r → Cong m d (F i * T i) P) : ∀ i ≤ r, Cong m d (F i) (F 0) := by
  intro i
  induction i with
  | zero => intro _; exact Cong.refl _
  | succ i ih =>
    intro hi
    have e1 := h₁ (i + 1) (by omega) (by omega)
    have e2 := h₂ (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at e1
    have : Cong m d (F (i + 1) * T (i + 1)) (F i * T (i + 1)) := e2.trans e1.symm
    exact (this.cancel (hT _)).trans (ih (by omega))

theorem chain_turned (hF : ∀ i, constantCoeff (F i) = 1)
    (h₁ : ∀ i, 1 ≤ i → i ≤ r + 1 → Cong m d (F (i - 1) * T i) P)
    (h₂ : ∀ i, 1 ≤ i → i ≤ r → Cong m d (F i * T i) P) :
    ∀ i, 1 ≤ i → i ≤ r + 1 → Cong m d (T i) (T 1) := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact Cong.refl _
    · have e1 := h₁ (i + 1) (by omega) hi
      have e2 := h₂ i hi0 (by omega)
      simp only [Nat.add_sub_cancel] at e1
      have : Cong m d (T (i + 1) * F i) (T i * F i) := by
        have a1 : Cong m d (T (i + 1) * F i) P := by rwa [mul_comm]
        have a2 : Cong m d (T i * F i) P := by rwa [mul_comm]
        exact a1.trans a2.symm
      exact ((this.cancel (hF _)).trans (ih hi0 (by omega)))

end Chain

end SkewRestorationClock.Windows
