/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.PriorForceTurn
import SkewExistenceAyb.Forces.Opened

/-! # Physical transport across the R strip

The later gap starts at the actual cut and ends at the same cut as the earlier gap.
Only the columns at or after the cut are transported. -/

namespace SkewExistenceAyb.DescLoad

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.ForceInputs SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.Forces
open PowerSeries (coeff)

variable {A : Diagram} {N s R M : ℕ}

/-- The internal cut of a turned strip is the reflection of the indicated original cut. -/
theorem turned_strip_internal_cut {X : Diagram} (hX : IsConnectedSkew X) (hN : span X = N)
    {a R : ℕ} (a0 : 0 < a) (room : a + R < N)
    (cut : IsCut X (N - (a + R))) : IsCut (rotate X) (a + R - 1) := by
  have c : IsCut (rotate X) (N - (N - (a + R)) - 1) :=
    Slab.isCut_rotate hX hN (p := N - (a + R)) (by omega) cut
  simpa only [show N - (N - (a + R)) = a + R by omega] using c

/-- The actual suffix of a gap at its physical internal cut. -/
theorem stripSuffix (W : CutGap A s M) (cut : IsCut A (s + R - 1)) (fit : R ≤ M) :
    CutGap A (s + R) (M - R) :=
  ⟨by have := W.pos; omega, cut, by simpa only [show s + R + (M - R) = s + M by omega] using W.after⟩

/-- Both actual pieces carry the same word's low continuation, including their test sets. -/
theorem physical_strip_units (hA : IsConnectedSkew A) (W : CutGap A s M)
    (cut : IsCut A (s + R - 1)) (fit : R ≤ M) :
    (∀ x : Fin (M + 1), x ∉ (W.mask hA).S → coeff (s + x.val) (uS hA) = 0) ∧
    (∀ p ∈ (W.mask hA).P, coeff (s + p.val) (hS * uS hA) = 0) ∧
    (∀ x : Fin (M - R + 1), x ∉ ((stripSuffix W cut fit).mask hA).S →
      coeff (s + R + x.val) (uS hA) = 0) ∧
    (∀ p ∈ ((stripSuffix W cut fit).mask hA).P,
      coeff (s + R + p.val) (hS * uS hA) = 0) := by
  exact ⟨(W.unit_continues hA).1, (W.unit_continues hA).2,
    ((stripSuffix W cut fit).unit_continues hA).1,
    ((stripSuffix W cut fit).unit_continues hA).2⟩

/-- At columns past the physical cut, the normalized early row is the actual later row. -/
theorem physical_strip_row (hA : IsConnectedSkew A) (hN : span A = N)
    (W : CutGap A s M) (cut : IsCut A (s + R - 1)) (R0 : 0 < R) (fit : R ≤ M)
    (w : Fin (M + 1)) (hw : R ≤ w.val) (y : Fin (M - R + 1)) :
    postRow (uS hA) (W.mask hA).inverse w 0 ⟨R + y.val, by have := y.isLt; omega⟩ =
      postRow (uS hA) ((stripSuffix W cut fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 y := by
  have endN : s + M < N := hN ▸ W.after.1
  exact postRow_opened hA hN W.pos R0 W.before W.after endN cut w hw 0
    (stripSuffix W cut fit).pos (stripSuffix W cut fit).after
    ⟨w.val - R, by have := w.isLt; omega⟩ rfl
    ⟨R + y.val, by have := y.isLt; omega⟩ y rfl

/-- For both actual placements the later equality supplies all early coefficients at and after
`R`; equality on the full early row is equivalent to equality on `0 ≤ l < R`. -/
theorem physical_strip_pair (hA : IsConnectedSkew A) (hN : span A = N)
    {s₁ s₂ : ℕ} (W₁ : CutGap A s₁ M) (W₂ : CutGap A s₂ M)
    (cut₁ : IsCut A (s₁ + R - 1)) (cut₂ : IsCut A (s₂ + R - 1)) (R0 : 0 < R) (fit : R ≤ M)
    (w : Fin (M + 1)) (hw : R ≤ w.val)
    (later : postRow (uS hA) ((stripSuffix W₁ cut₁ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix W₂ cut₂ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0) :
    (∀ l : Fin (M + 1), R ≤ l.val →
      postRow (uS hA) (W₁.mask hA).inverse w 0 l =
      postRow (uS hA) (W₂.mask hA).inverse w 0 l) ∧
    (postRow (uS hA) (W₁.mask hA).inverse w 0 =
      postRow (uS hA) (W₂.mask hA).inverse w 0 ↔
      ∀ l : Fin (M + 1), l.val < R →
        postRow (uS hA) (W₁.mask hA).inverse w 0 l =
        postRow (uS hA) (W₂.mask hA).inverse w 0 l) := by
  have tail : ∀ l : Fin (M + 1), R ≤ l.val →
      postRow (uS hA) (W₁.mask hA).inverse w 0 l =
      postRow (uS hA) (W₂.mask hA).inverse w 0 l := by
    intro l hl
    let y : Fin (M - R + 1) := ⟨l.val - R, by have := l.isLt; omega⟩
    have p₁ := physical_strip_row hA hN W₁ cut₁ R0 fit w hw y
    have p₂ := physical_strip_row hA hN W₂ cut₂ R0 fit w hw y
    have eq := congrFun later y
    have idx : (⟨R + y.val, by have := y.isLt; omega⟩ : Fin (M + 1)) = l :=
      Fin.ext (by simp only [y]; omega)
    rw [idx] at p₁ p₂
    exact p₁.trans (eq.trans p₂.symm)
  refine ⟨tail, ?_⟩
  constructor
  · intro eq l hl
    exact congrFun eq l
  · intro before
    funext l
    by_cases hl : l.val < R
    · exact before l hl
    · exact tail l (by omega)

/-- If the transported tails agree but the early rows do not, their first unequal
coefficient is an actual fitted column strictly inside the strip. -/
theorem physical_strip_first_missing (hA : IsConnectedSkew A) (hN : span A = N)
    {s₁ s₂ : ℕ} (W₁ : CutGap A s₁ M) (W₂ : CutGap A s₂ M)
    (cut₁ : IsCut A (s₁ + R - 1)) (cut₂ : IsCut A (s₂ + R - 1)) (R0 : 0 < R) (fit : R ≤ M)
    (w : Fin (M + 1)) (hw : R ≤ w.val)
    (later : postRow (uS hA) ((stripSuffix W₁ cut₁ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0 =
      postRow (uS hA) ((stripSuffix W₂ cut₂ fit).mask hA).inverse
        ⟨w.val - R, by have := w.isLt; omega⟩ 0)
    (ne : postRow (uS hA) (W₁.mask hA).inverse w 0 ≠
      postRow (uS hA) (W₂.mask hA).inverse w 0) :
    ∃ l : Fin (M + 1), l.val < R ∧
      postRow (uS hA) (W₁.mask hA).inverse w 0 l ≠
        postRow (uS hA) (W₂.mask hA).inverse w 0 l ∧
      ∀ k : Fin (M + 1), k.val < l.val →
        postRow (uS hA) (W₁.mask hA).inverse w 0 k =
          postRow (uS hA) (W₂.mask hA).inverse w 0 k := by
  classical
  have tail := (physical_strip_pair hA hN W₁ W₂ cut₁ cut₂ R0 fit w hw later).1
  have some : ∃ n, ∃ l : Fin (M + 1), l.val = n ∧
      postRow (uS hA) (W₁.mask hA).inverse w 0 l ≠
        postRow (uS hA) (W₂.mask hA).inverse w 0 l := by
    by_contra absent
    apply ne
    funext l
    by_contra bad
    exact absent ⟨l.val, l, rfl, bad⟩
  obtain ⟨l, ln, bad⟩ := Nat.find_spec some
  refine ⟨l, ?_, bad, ?_⟩
  · by_contra notlt
    exact bad (tail l (by omega))
  · intro k kl
    by_contra unequal
    have min := Nat.find_min' some ⟨k, rfl, unequal⟩
    omega

end SkewExistenceAyb.DescLoad
