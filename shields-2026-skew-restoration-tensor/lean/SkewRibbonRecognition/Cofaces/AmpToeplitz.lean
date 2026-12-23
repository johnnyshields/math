-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpToeplitz.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpToeplitz.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpToeplitz.lean (dependency closure of the cell admission)
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-!
# The left record of the `u`-series block as the left null vector of the three-period solve

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the coefficients
of the left record `L = ℋ_{s - C₀} D(u)⁻¹` through `u²` satisfy the block lower-triangular
Toeplitz left system of `D₂`.  Writing the record's coefficient at the row value `b` and order `m`
as `ℓ b m`, the vector `w (q r + b) = -ℓ b (2 - q)` on the rows
`B₀ ⊔ (r + B₀) ⊔ (2r + B₊)` solves `w D₂ = -c` on the columns `C₀ ⊔ (r + C₀) ⊔ (2r + C₊)`,
the third-period private rows carrying `ℓ b 0 = 0`.

* `toeplitz_left_solve`: the identity, over any commutative ring.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [CommRing K]

/-- The decoded vector: `w (q r + b) = -ℓ b (2 - q)`. -/
def toeplitzW (ℓ : ℤ → ℕ → K) (r : ℤ) (x : ℤ) : K :=
  if x < r then -ℓ x 2 else if x < 2 * r then -ℓ (x - r) 1 else -ℓ (x - 2 * r) 0

/-- The row set `B₀ ⊔ (r + B₀) ⊔ (2r + B₊)`. -/
def toeplitzRows (r : ℤ) (Bp R0 : Finset ℤ) : Finset ℤ :=
  R0 ∪ R0.image (r + ·) ∪ Bp.image (2 * r + ·)

/-- The column set `C₀ ⊔ (r + C₀) ⊔ (2r + C₊)`. -/
def toeplitzCols (r : ℤ) (C0 Cp : Finset ℤ) : Finset ℤ :=
  C0 ∪ C0.image (r + ·) ∪ Cp.image (2 * r + ·)

theorem toeplitz_rows_sum (r : ℤ) (Bp R0 : Finset ℤ) (hR : ∀ b ∈ R0, 1 ≤ b ∧ b < r)
    (hBp : Bp ⊆ R0) (f : ℤ → K) :
    ∑ x ∈ toeplitzRows r Bp R0, f x =
      ∑ b ∈ R0, f b + ∑ b ∈ R0, f (r + b) + ∑ b ∈ Bp, f (2 * r + b) := by
  classical
  unfold toeplitzRows
  rw [Finset.sum_union, Finset.sum_union,
    Finset.sum_image (fun a _ b _ h => by simpa using h),
    Finset.sum_image (fun a _ b _ h => by simpa using h)]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    have := hR a ha
    have := hR _ hx
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
    have := hR a (hBp ha)
    rcases Finset.mem_union.mp hx with h | h
    · have := hR _ h; omega
    · obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp h
      have := hR _ hc; omega

theorem toeplitz_left_solve (h : ℤ → K) (hneg : ∀ k, k < 0 → h k = 0) (r s : ℤ)
    (Bp R0 C0 Cp : Finset ℤ) (hR : ∀ b ∈ R0, 1 ≤ b ∧ b < r) (hC : ∀ c ∈ C0, 0 ≤ c ∧ c < r)
    (hBp : Bp ⊆ R0) (hCp : Cp ⊆ C0) (ℓ : ℤ → ℕ → K)
    (hE : ∀ n : ℕ, n ≤ 2 → ∀ c ∈ C0,
      ∑ b ∈ R0, ∑ m ∈ range (n + 1), ℓ b m * h ((n - m : ℤ) * r + b - c) =
        h (n * r + s - c))
    (hz : ∀ b ∈ R0, b ∉ Bp → ℓ b 0 = 0) :
    ∀ y ∈ toeplitzCols r C0 Cp,
      ∑ x ∈ toeplitzRows r Bp R0, toeplitzW ℓ r x * h (x - y) = -h (2 * r + s - y) := by
  classical
  intro y hy
  rw [toeplitz_rows_sum r Bp R0 hR hBp]
  have w0 : ∀ b ∈ R0, toeplitzW ℓ r b = -ℓ b 2 := fun b hb => by
    have := hR b hb; unfold toeplitzW; rw [if_pos (by omega)]
  have w1 : ∀ b ∈ R0, toeplitzW ℓ r (r + b) = -ℓ b 1 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_left]
  have w2 : ∀ b ∈ R0, toeplitzW ℓ r (2 * r + b) = -ℓ b 0 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    have e : 2 * r + b - 2 * r = b := by ring
    rw [if_neg (by omega), if_neg (by omega), e]
  have e3 : ∑ b ∈ Bp, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) =
      ∑ b ∈ R0, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) := by
    refine Finset.sum_subset hBp fun b hb hbp => ?_
    rw [w2 b hb, hz b hb hbp]; simp
  have s0 : ∑ b ∈ R0, toeplitzW ℓ r b * h (b - y) = ∑ b ∈ R0, -ℓ b 2 * h (b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w0 b hb]
  have s1 : ∑ b ∈ R0, toeplitzW ℓ r (r + b) * h (r + b - y) =
      ∑ b ∈ R0, -ℓ b 1 * h (r + b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w1 b hb]
  have s2 : ∑ b ∈ R0, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) =
      ∑ b ∈ R0, -ℓ b 0 * h (2 * r + b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w2 b hb]
  rw [e3, s0, s1, s2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have key : ∀ (n : ℕ) (c : ℤ), n ≤ 2 → c ∈ C0 → ∀ (p : ℤ), p = 2 - n →
      y = p * r + c →
      ∑ b ∈ R0, (-ℓ b 2 * h (b - y) + -ℓ b 1 * h (r + b - y) + -ℓ b 0 * h (2 * r + b - y)) =
        -h (2 * r + s - y) := by
    intro n c hn hc p hp hy'
    have hE' := hE n hn c hc
    have hcc := hC c hc
    have : 2 * r + s - y = n * r + s - c := by rw [hy', hp]; push_cast; ring
    rw [this, ← hE', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbb := hR b hb
    interval_cases n
    · -- n = 0, p = 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : h (b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e2 : h (r + b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e3' : 2 * r + b - y = b - c := by rw [hy']; push_cast at hp ⊢; rw [show p = 2 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : h (b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e2 : r + b - y = b - c := by rw [hy']; rw [show p = 1 by omega]; ring
      have e3' : 2 * r + b - y = r + b - c := by rw [hy']; rw [show p = 1 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : b - y = b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      have e2 : r + b - y = r + b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      have e3' : 2 * r + b - y = 2 * r + b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
  unfold toeplitzCols at hy
  simp only [Finset.mem_union, Finset.mem_image] at hy
  rcases hy with (hy | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
  · exact key 2 y (by omega) hy 0 (by norm_num) (by ring)
  · exact key 1 c (by omega) hc 1 (by norm_num) (by ring)
  · exact key 0 c (by omega) (hCp hc) 2 (by norm_num) (by ring)

end SkewRibbonRecognition
