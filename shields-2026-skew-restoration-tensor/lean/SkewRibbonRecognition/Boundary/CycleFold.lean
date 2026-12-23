-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/CycleFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/CycleFold.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/CycleFold.lean (dependency closure of the cell admission)
import Mathlib

/-!
# Shift cycles of a periodic word

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:two-window`, `ge:literal-mixed`), the residue arithmetic of the
single fold.

For a word `R : ℤ → α` of period `f`:

* `Function.Periodic.gcd`: the periods are closed under `gcd`.
* `two_window_invariant`: if `R` is `b`-periodic and the shift `c` is observed from the starts
  `0, …, e - 1`, `e = gcd f b`, then `R` is `gcd (gcd f b) c`-periodic.
* `periodic_of_antitone_cycle`: a word that never increases along a shift is invariant under it.

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- Periods of a word are closed under `gcd`. -/
theorem periodic_gcd {α : Type*} {R : ℤ → α} {f b : ℕ} (hf : Function.Periodic R f)
    (hb : Function.Periodic R b) : Function.Periodic R (Nat.gcd f b) := by
  obtain ⟨x, y, h⟩ : ∃ x y : ℤ, (Nat.gcd f b : ℤ) = f * x + b * y :=
    ⟨Nat.gcdA f b, Nat.gcdB f b, Nat.gcd_eq_gcd_ab f b⟩
  intro z
  have h1 := hf.int_mul x z
  have h2 := hb.int_mul y (z + x * f)
  simp only [Int.cast_id] at h1 h2
  rw [h, show z + (↑f * x + ↑b * y) = z + x * f + y * b by ring]
  rw [h2, h1]

/-- A word never increasing along a shift of a periodic word is invariant under the shift. -/
theorem periodic_of_antitone_cycle {α : Type*} [PartialOrder α] {R : ℤ → α} {f : ℕ} (hf0 : 0 < f)
    (hf : Function.Periodic R f) {s : ℤ} (h : ∀ z, R (z + s) ≤ R z) :
    Function.Periodic R s := by
  have chain : ∀ (k : ℕ) (w : ℤ), R (w + k * s) ≤ R w := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      have := h (w + k * s)
      calc R (w + ((k + 1 : ℕ) : ℤ) * s) = R (w + k * s + s) := by push_cast; ring_nf
        _ ≤ R (w + k * s) := this
        _ ≤ R w := ih w
  intro z
  apply le_antisymm (h z)
  have hper : R (z + f * s) = R z := by
    have := hf.int_mul s z
    simpa [mul_comm] using this
  obtain ⟨n, hn⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
  have := chain n (z + s)
  have e : z + s + (n : ℤ) * s = z + f * s := by rw [hn]; push_cast; ring
  rw [e, hper] at this
  exact this

/-- **Two observed shifts.**  A word of period `f` that is `b`-periodic, and for which the shift `c`
is observed from every start in `[0, e)`, `e = gcd f b`, is periodic of period `gcd e c`. -/
theorem two_window_invariant {α : Type*} {R : ℤ → α} {f b c : ℕ} (hf : Function.Periodic R f)
    (hb : Function.Periodic R b)
    (hc : ∀ z : ℤ, 0 ≤ z → z < (Nat.gcd f b : ℤ) → R (z + c) = R z) (he : 0 < Nat.gcd f b) :
    Function.Periodic R (Nat.gcd (Nat.gcd f b) c) := by
  have he' := periodic_gcd hf hb
  have hcall : Function.Periodic R c := by
    intro z
    set e := Nat.gcd f b with hedef
    have hz : z = z % (e : ℤ) + (e : ℤ) * (z / (e : ℤ)) := (Int.emod_add_mul_ediv z e).symm
    have h0 : 0 ≤ z % (e : ℤ) := Int.emod_nonneg _ (by exact_mod_cast he.ne')
    have h1 : z % (e : ℤ) < e := Int.emod_lt_of_pos _ (by exact_mod_cast he)
    have key := hc _ h0 h1
    have k1 : R (z + c) = R (z % (e : ℤ) + c) := by
      have := he'.int_mul (z / (e : ℤ)) (z % (e : ℤ) + c)
      simp only [Int.cast_id] at this
      rw [show z + c = (z % (e : ℤ) + c) + (z / (e : ℤ)) * e by
        linarith [Int.emod_add_mul_ediv z e]]
      exact this
    have k2 : R z = R (z % (e : ℤ)) := by
      have := he'.int_mul (z / (e : ℤ)) (z % (e : ℤ))
      simp only [Int.cast_id] at this
      conv_lhs => rw [show z = z % (e : ℤ) + (z / (e : ℤ)) * e by
        linarith [Int.emod_add_mul_ediv z e]]
      exact this
    rw [k1, k2, key]
  exact periodic_gcd he' hcall

end SkewRibbonRecognition
