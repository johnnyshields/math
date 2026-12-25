/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CoreA.SignLift

/-!
# Installation of a color list

The operation `E + C` of `app:labels`: color one is put at the neutral positions `C` of the
erasure `E`.  Adding a position to both boundary words does not change the diagonal heights, so
`E + C` is a connected skew diagram of the same span whenever `E` is.  Consequently the two
diagrams `E + Z_+` and `E + Z_-` of `lem:sign-installations` exist, and `eq:sign-opposite` and
`eq:sign-direct` hold without assuming anything about them.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

variable {E : Diagram}

/-- Every position of `C` is neutral in `E`: it lies in neither support. -/
def Neutral (E : Diagram) (C : Finset ℕ) : Prop :=
  ∀ k ∈ C, k ≤ span E ∧ k ∉ boundaryY E ∧ k ∉ boundaryX E

/-- **`E + C`**: the diagram whose bit words are those of `E` with one added to both at the
positions of `C`. -/
def installed (E : Diagram) (C : Finset ℕ) : Diagram :=
  fromBits (span E) (fun k => bitA E (minContent E + k) + if k ∈ C then 1 else 0)
    (fun k => bitB E (minContent E + k) + if k ∈ C then 1 else 0)

theorem mem_boundaryX_iff {A : Diagram} {k : ℕ} :
    k ∈ boundaryX A ↔ k ≤ span A ∧ wordX A k = 1 := by
  rw [boundaryX, mem_filter, mem_range, Nat.lt_succ_iff]

theorem mem_boundaryY_iff {A : Diagram} {k : ℕ} :
    k ∈ boundaryY A ↔ k ≤ span A ∧ wordY A k = 1 := by
  rw [boundaryY, mem_filter, mem_range, Nat.lt_succ_iff]

/-- A neutral position is internal. -/
theorem Neutral.internal (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C) {k : ℕ}
    (hk : k ∈ C) : 1 ≤ k ∧ k < span E := by
  obtain ⟨hle, hY, hX⟩ := hC k hk
  refine ⟨Nat.pos_of_ne_zero fun h => hY ?_, lt_of_le_of_ne hle fun h => hX ?_⟩
  · exact mem_boundaryY_iff.2 ⟨hle, by rw [h, wordY_zero]⟩
  · exact mem_boundaryX_iff.2 ⟨hle, by rw [h, wordX_span hE]⟩

/-- At a neutral position both bits vanish. -/
theorem Neutral.bits (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C) {k : ℕ}
    (hk : k ∈ C) : bitA E (minContent E + k) = 0 ∧ bitB E (minContent E + k) = 0 := by
  obtain ⟨h1, h2⟩ := hC.internal hE hk
  obtain ⟨hle, hY, hX⟩ := hC k hk
  have b := (isBitData_of_isConnectedSkew hE).2.1 k h1 h2
  refine ⟨b.1.resolve_right fun h => hY ?_, b.2.resolve_right fun h => hX ?_⟩
  · exact mem_boundaryY_iff.2 ⟨hle, (wordY_internal h1 h2).trans h⟩
  · exact mem_boundaryX_iff.2 ⟨hle, (wordX_internal h1 h2).trans h⟩

theorem isBitData_installed (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C) :
    IsBitData (span E) (fun k => bitA E (minContent E + k) + if k ∈ C then 1 else 0)
      (fun k => bitB E (minContent E + k) + if k ∈ C then 1 else 0) := by
  have h := isBitData_of_isConnectedSkew hE
  have height : ∀ k, heightWord (fun k => bitA E (minContent E + k) + if k ∈ C then 1 else 0)
      (fun k => bitB E (minContent E + k) + if k ∈ C then 1 else 0) k
      = heightWord (fun k : ℕ => bitA E (minContent E + k))
        (fun k : ℕ => bitB E (minContent E + k)) k := fun k => by
    unfold heightWord
    refine congrArg _ (sum_congr rfl fun m _ => ?_)
    ring
  refine ⟨h.1, fun k h1 h2 => ?_, fun k hk => by rw [height]; exact h.2.2.1 k hk,
    by rw [height]; exact h.2.2.2⟩
  by_cases hk : k ∈ C
  · obtain ⟨a, b⟩ := hC.bits hE hk
    simp only [ite_eq_left hk, a, b, zero_add, or_true, and_self]
  · simp only [ite_eq_right hk, add_zero]
    exact h.2.1 k h1 h2

theorem isConnectedSkew_installed (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C) :
    IsConnectedSkew (installed E C) :=
  isConnectedSkew_fromBits (isBitData_installed hE hC)

theorem span_installed (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C) :
    span (installed E C) = span E :=
  span_fromBits (isBitData_installed hE hC)

theorem mem_boundaryX_installed (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C)
    (k : ℕ) : k ∈ boundaryX (installed E C) ↔ k ∈ boundaryX E ∨ k ∈ C := by
  have hD := isConnectedSkew_installed hE hC
  have hs := span_installed hE hC
  rw [mem_boundaryX_iff, mem_boundaryX_iff, hs]
  rcases lt_trichotomy k (span E) with c | c | c
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · have : (0 : ℕ) ∉ C := fun h => absurd (hC.internal hE h).1 (by omega)
      simp [wordX_zero, this]
    have e : wordX (installed E C) k = wordX E k + if k ∈ C then 1 else 0 := by
      rw [wordX_internal h1 (hs.symm ▸ c), wordX_internal h1 c, installed,
        bitB_fromBits (isBitData_installed hE hC) h1 c]
    rw [e]
    by_cases hk : k ∈ C
    · have z : wordX E k = 0 := by rw [wordX_internal h1 c]; exact (hC.bits hE hk).2
      simp [hk, z, c.le]
    · simp [hk]
  · have : k ∉ C := fun h => absurd (hC.internal hE h).2 (by omega)
    have e1 : wordX (installed E C) k = 1 := by rw [c, ← hs, wordX_span hD]
    have e2 : wordX E k = 1 := by rw [c, wordX_span hE]
    simp [e1, e2, this]
  · have : k ∉ C := fun h => absurd (hC.internal hE h).2 (by omega)
    simp [this, Nat.not_le.2 c]

theorem mem_boundaryY_installed (hE : IsConnectedSkew E) {C : Finset ℕ} (hC : Neutral E C)
    (k : ℕ) : k ∈ boundaryY (installed E C) ↔ k ∈ boundaryY E ∨ k ∈ C := by
  have hD := isConnectedSkew_installed hE hC
  have hs := span_installed hE hC
  rw [mem_boundaryY_iff, mem_boundaryY_iff, hs]
  rcases lt_trichotomy k (span E) with c | c | c
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · have : (0 : ℕ) ∉ C := fun h => absurd (hC.internal hE h).1 (by omega)
      simp [wordY_zero, this]
    have e : wordY (installed E C) k = wordY E k + if k ∈ C then 1 else 0 := by
      rw [wordY_internal h1 (hs.symm ▸ c), wordY_internal h1 c, installed,
        bitA_fromBits (isBitData_installed hE hC) h1 c]
    rw [e]
    by_cases hk : k ∈ C
    · have z : wordY E k = 0 := by rw [wordY_internal h1 c]; exact (hC.bits hE hk).1
      simp [hk, z, c.le]
    · simp [hk]
  · have : k ∉ C := fun h => absurd (hC.internal hE h).2 (by omega)
    have e1 : wordY (installed E C) k = 0 := by rw [c, ← hs, wordY_span hD]
    have e2 : wordY E k = 0 := by rw [c, wordY_span hE]
    simp [e1, e2, this]
  · have : k ∉ C := fun h => absurd (hC.internal hE h).2 (by omega)
    simp [this, Nat.not_le.2 c]

/-! ### The two sign installations -/

variable {N : ℕ} {S : Finset (Fin (N + 1))}

/-- The positions of `S` at which `Z` takes the value `c`. -/
def level (S : Finset (Fin (N + 1))) (Z : Fin (N + 1) → ℤ) (c : ℤ) : Finset ℕ :=
  (S.filter fun j => Z j = c).image Fin.val

theorem mem_level {Z : Fin (N + 1) → ℤ} {c : ℤ} {k : ℕ} :
    k ∈ level S Z c ↔ ∃ j ∈ S, Z j = c ∧ j.val = k := by
  simp only [level, mem_image, mem_filter, and_assoc]

theorem neutral_level (hNE : span E = N)
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (c : ℤ) : Neutral E (level S Z c) := by
  intro k hk
  obtain ⟨j, hj, -, rfl⟩ := mem_level.1 hk
  exact ⟨by have := j.isLt; omega, (hSm j).1 hj⟩

/-- **`eq:sign-opposite`** for `D = E + Z_+`, `F = E + Z_-`. -/
theorem sign_opposite_installed (hE : IsConnectedSkew E) (hNE : span E = N) (hN0 : 0 < N)
    (hAB : Disjoint (boundaryY E) (boundaryX E))
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
    (hQ : FirstInsertion hE N S fun s => (Z s.1 : ℚ)) :
    ∃ (hD : IsConnectedSkew (installed E (level S Z 1)))
      (hF : IsConnectedSkew (installed E (level S Z (-1)))),
      cellSchur (installed E (level S Z 1)) = cellSchur (installed E (level S Z (-1)))
        ∧ ∀ n, n ≤ N →
          (coeff n (uS (isConnectedSkew_rotate hF) * (uS hD)⁻¹) = 0
            ↔ coeff n (reflectedRatio hE) = 0) := by
  have n1 := neutral_level hNE hSm Z 1
  have n2 := neutral_level hNE hSm Z (-1)
  refine ⟨isConnectedSkew_installed hE n1, isConnectedSkew_installed hE n2, ?_⟩
  exact sign_opposite_of_firstInsertion hE (isConnectedSkew_installed hE n1)
    (isConnectedSkew_installed hE n2) hNE hN0 ((span_installed hE n1).trans hNE)
    ((span_installed hE n2).trans hNE) hAB (univ.filter fun j => j.val ∈ boundaryY E) S
    (by simp) hSm Z hZ
    (fun k => (mem_boundaryX_installed hE n1 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryY_installed hE n1 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryX_installed hE n2 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryY_installed hE n2 k).trans (or_congr_right mem_level)) hQ

/-- **`eq:sign-direct`** for `D = E + Z_+`, `F = E + Z_-`. -/
theorem sign_direct_installed (hE : IsConnectedSkew E) (hNE : span E = N) (hN0 : 0 < N)
    (hAB : Disjoint (boundaryY E) (boundaryX E))
    (hSm : ∀ j, j ∈ S ↔ j.val ∉ boundaryY E ∧ j.val ∉ boundaryX E)
    (Z : Fin (N + 1) → ℤ) (hZ : ∀ j ∈ S, Z j = 0 ∨ Z j = 1 ∨ Z j = -1)
    (hQ : FirstInsertion hE N S fun s => (Z s.1 : ℚ)) :
    ∃ (hD : IsConnectedSkew (installed E (level S Z 1)))
      (hF : IsConnectedSkew (installed E (level S Z (-1))))
      (x : PowerSeries HField), IsMotion hE N (signAt S Z) x
      ∧ (∀ m ≤ N, coeff m x ≠ 0 → coeff m (uS hF * (uS hD)⁻¹) ≠ 0)
      ∧ ∀ m ≤ N, coeff m (uS hF * (uS hD)⁻¹) ≠ 0 →
        m ∈ AddSubmonoid.closure {n | n ≤ N ∧ coeff n x ≠ 0} := by
  have n1 := neutral_level hNE hSm Z 1
  have n2 := neutral_level hNE hSm Z (-1)
  refine ⟨isConnectedSkew_installed hE n1, isConnectedSkew_installed hE n2, ?_⟩
  exact sign_direct hE (isConnectedSkew_installed hE n1) (isConnectedSkew_installed hE n2)
    hNE ((span_installed hE n1).trans hNE)
    ((span_installed hE n2).trans hNE) hAB hSm Z hZ
    (fun k => (mem_boundaryX_installed hE n1 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryY_installed hE n1 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryX_installed hE n2 k).trans (or_congr_right mem_level))
    (fun k => (mem_boundaryY_installed hE n2 k).trans (or_congr_right mem_level)) hN0 hQ

end SkewExistenceAyb
