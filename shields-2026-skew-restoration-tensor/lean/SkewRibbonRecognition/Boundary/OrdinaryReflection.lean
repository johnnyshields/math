-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/OrdinaryReflection.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/OrdinaryReflection.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/OrdinaryReflection.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Reflection of the native words of an ordinary inner

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:ordinary-reflection`), the arithmetic core.

Let `B`, `C` be the row and column native words of an ordinary inner of period `f`, width `a`, with
contacts `σ`, `τ`, and put `c = σ + τ`.  If `B z = C w` whenever `z + w ≡ c (mod f)`, and the
partial sums `Φ z = ∑_{i ≤ z} (C i - B i)` satisfy the two height conditions of the actual inner
with `Φ a = 0`, then `c = a` (`ordinary_reflection`).  The identification of the full marked inner
with its rotation is carried by the chart layer.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

/-- The partial sums of a difference word. -/
def partialSum (d : ℕ → ℤ) (z : ℕ) : ℤ := ∑ i ∈ range (z + 1), d i

theorem partialSum_succ (d : ℕ → ℤ) (z : ℕ) : partialSum d (z + 1) = partialSum d z + d (z + 1) := by
  simp [partialSum, Finset.sum_range_succ _ (z + 1)]

/-- An antisymmetric word with vanishing total has reflected partial sums. -/
theorem partialSum_reflect {d : ℕ → ℤ} {c : ℕ} (hanti : ∀ i ≤ c, d (c - i) = - d i)
    (hzero : partialSum d c = 0) : ∀ z, z + 1 ≤ c → partialSum d (c - 1 - z) = partialSum d z := by
  intro z
  induction z with
  | zero =>
    intro hz
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have h1 := partialSum_succ d c'
    have h2 := hanti 0 (by omega)
    simp only [Nat.sub_zero] at h2
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [hzero] at h1
    simp [partialSum] at h2 ⊢
    simp [partialSum] at h1
    linarith
  | succ z ih =>
    intro hz
    have h0 := ih (by omega)
    have h1 : partialSum d (c - 1 - z) = partialSum d (c - 1 - (z + 1)) + d (c - 1 - z) := by
      have := partialSum_succ d (c - 1 - (z + 1))
      rwa [show c - 1 - (z + 1) + 1 = c - 1 - z by omega] at this
    have h2 := partialSum_succ d z
    have h3 : d (c - 1 - z) = - d (z + 1) := by
      rw [← show c - (z + 1) = c - 1 - z by omega]
      exact hanti (z + 1) (by omega)
    omega

/-- **Reflection of the native words.**  The arithmetic core of `ge:ordinary-reflection`. -/
theorem ordinary_reflection {f a σ τ : ℕ} (B C : ℕ → ℤ) (hf : 0 < f) (ha : a < f)
    (hσ : σ ≤ a) (hτ : τ ≤ a)
    (hR : ∀ z w, z < f → w < f → (z + w) % f = (σ + τ) % f → B z = C w)
    (h1 : ∀ z < f, 0 < partialSum (fun i => C i - B i) z + (if σ ≤ z then 1 else 0))
    (h2 : ∀ z < a, 0 < 1 + partialSum (fun i => C i - B i) z - (if τ ≤ z then 1 else 0))
    (h3 : partialSum (fun i => C i - B i) a = 0) : σ + τ = a := by
  set d : ℕ → ℤ := fun i => C i - B i with hd
  set c := σ + τ with hc
  -- the total over `[0, c % f]` vanishes
  have hk : partialSum d (c % f) = 0 := by
    have hlt : c % f < f := Nat.mod_lt _ hf
    have hB : ∀ i ∈ range (c % f + 1), B i = C (c % f - i) := by
      intro i hi
      have hi' : i < c % f + 1 := Finset.mem_range.1 hi
      apply hR i (c % f - i) (by omega) (by omega)
      rw [show i + (c % f - i) = c % f by omega, Nat.mod_mod]
    have hsum : ∑ i ∈ range (c % f + 1), C (c % f - i) = ∑ i ∈ range (c % f + 1), C i := by
      have := Finset.sum_range_reflect C (c % f + 1)
      simpa using this
    unfold partialSum
    simp only [hd, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hB, hsum]
    ring
  have hcf : c < f := by
    by_contra hcf
    have hc2 : c % f = c - f := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have := h1 (c - f) (by omega)
    rw [hc2] at hk
    rw [hk] at this
    simp only [show ¬ (σ ≤ c - f) from by omega, ↓reduceIte] at this
    omega
  have hcmod : c % f = c := Nat.mod_eq_of_lt hcf
  rw [hcmod] at hk
  have hanti : ∀ i ≤ c, d (c - i) = - d i := by
    intro i hi
    have a1 := hR i (c - i) (by omega) (by omega) (by rw [show i + (c - i) = c by omega])
    have a2 := hR (c - i) i (by omega) (by omega) (by rw [show c - i + i = c by omega])
    simp only [hd]
    linarith
  have hrefl := partialSum_reflect hanti hk
  rcases lt_trichotomy a c with hac | hac | hac
  · -- `a < c`
    have := hrefl a (by omega)
    rw [h3] at this
    have h := h1 (c - 1 - a) (by omega)
    rw [this] at h
    simp only [show ¬ (σ ≤ c - 1 - a) from by omega, ↓reduceIte] at h
    omega
  · exact hac.symm
  · -- `c < a`
    have h := h2 c hac
    rw [hk] at h
    simp only [show τ ≤ c from by omega, ↓reduceIte] at h
    omega

end SkewRibbonRecognition
