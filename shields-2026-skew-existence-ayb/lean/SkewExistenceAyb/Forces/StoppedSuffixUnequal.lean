/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: lean/SkewExistenceAyb/Forces/StoppedSuffixCurrent.lean (window restriction argument)
import SkewExistenceAyb.Forces.StoppedSuffixCurrent

/-!
# Unequal stopped suffixes

The first window ends at `s₁ + n`, strictly before the second window's
length `N`.  A further *actual cut* at `s₁ + N` gives the common retained
window; no identification of its padded rows with the other window is assumed.
The existence of that further cut is an explicit geometry gate.
-/
namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
  SkewExistenceAyb.History SkewExistenceAyb.LagMarker
open PowerSeries (coeff)

variable {A : Diagram} {n N s : ℕ}

/-- Input and test membership on the short window is inherited from the actual extension. -/
theorem unequal_mask_restrict (hA : IsConnectedSkew A) (s0 : 0 < s)
    (before : IsCut A (s - 1)) (stop : IsCut A (s + n))
    (later : IsCut A (s + N)) (nN : n < N) (x : Fin (n + 1)) :
    (x ∈ (gapMask hA s0 before stop).S ↔
      (⟨x.val, by omega⟩ : Fin (N + 1)) ∈ (gapMask hA s0 before later).S) ∧
    (x ∈ (gapMask hA s0 before stop).P ↔
      (⟨x.val, by omega⟩ : Fin (N + 1)) ∈ (gapMask hA s0 before later).P) := by
  simp [gapMask, gapS, gapP]

/-- An actual later cut retains precisely the old inverse on the old square. -/
theorem unequal_inverse_restrict (hA : IsConnectedSkew A) (s0 : 0 < s)
    (before : IsCut A (s - 1)) (stop : IsCut A (s + n))
    (later : IsCut A (s + N)) (nN : n < N)
    (oldInside : s + n < span A) (newInside : s + N < span A)
    (x y : Fin (n + 1)) :
    (gapMask hA s0 before later).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ =
      (gapMask hA s0 before stop).inverse x y := by
  rw [gapMask_inverse hA rfl s0 before later newInside,
    gapMask_inverse hA rfl s0 before stop oldInside]

private theorem rowFactor_zero_unequal (u : PowerSeries HField) (w : Fin (N + 1)) (η : HField)
    {x : Fin (N + 1)} (hx : w.val < x.val) : rowFactor u w η x = 0 := by
  have x0 : x ≠ 0 := fun c => by
    have := congrArg Fin.val c
    rw [Fin.val_zero] at this
    omega
  rw [rowFactor, ite_eq_right x0, sub_zero, toep, of_apply,
    ite_eq_right (show ¬x ≤ w from fun c => by
      have : x.val ≤ w.val := c
      omega)]

/-- A short item cannot cross the earlier cut, so the item hypothesis extends
without inspecting any putative closing beyond that cut. -/
theorem shortItems_extend_at_stop (hA : IsConnectedSkew A) (s0 : 0 < s)
    (stop : IsCut A (s + n)) (_nN : n < N) {τ δ w : ℕ} (wn : w ≤ n)
    (short : ShortItems A s n τ δ w) : ShortItems A s N τ δ w := by
  intro g j g0 gw wj jN threshold hj interior
  by_cases jn : j ≤ n
  · exact short g j g0 gw wj jn threshold hj interior
  · have gn : g ≤ n := by omega
    have nj : n < j := by omega
    have inside : s + g - 1 < span A := by have := stop.1; omega
    have pos := (closedWord_wordX_wordY hA).height_pos (s + g - 1) inside
    change 0 < heightB A (s + g - 1) at pos
    have h := interior n gn nj
    rw [stop.2] at h
    omega

/-- After the actual earlier stop, the short post row is zero even when read
in the retained window. -/
theorem unequal_postRow_after_stop (hA : IsConnectedSkew A) (s0 : 0 < s)
    (before : IsCut A (s - 1)) (stop : IsCut A (s + n))
    (later : IsCut A (s + N)) (nN : n < N)
    (u : PowerSeries HField) (η : HField) (w : Fin (n + 1))
    (y : Fin (N + 1)) (ny : n < y.val) :
    postRow u (gapMask hA s0 before later).inverse ⟨w.val, by omega⟩ η y = 0 := by
  have st : (gapMask hA s0 before later).IsStop ⟨n, by omega⟩ :=
    (gapMask_isStop_iff hA s0 before later _).2 stop
  rw [postRow_eq_sum]
  apply sum_eq_zero
  intro x _
  by_cases xn : x.val ≤ n
  · rw [inverse_eq_zero_of_stop _ _ st x y (Fin.le_def.2 xn) (Fin.lt_def.2 ny), mul_zero]
  · rw [rowFactor_zero_unequal u ⟨w.val, by omega⟩ η (by
      change w.val < x.val
      have := w.isLt
      omega), zero_mul]

/-- The retained post row agrees on every column actually present in the shorter window. -/
theorem unequal_postRow_restrict (hA : IsConnectedSkew A) (s0 : 0 < s)
    (before : IsCut A (s - 1)) (stop : IsCut A (s + n))
    (later : IsCut A (s + N)) (nN : n < N)
    (oldInside : s + n < span A) (newInside : s + N < span A)
    (u : PowerSeries HField) (η : HField) (w y : Fin (n + 1)) :
    postRow u (gapMask hA s0 before later).inverse ⟨w.val, by omega⟩ η ⟨y.val, by omega⟩ =
      postRow u (gapMask hA s0 before stop).inverse w η y := by
  rw [postRow_eq_sum, postRow_eq_sum]
  symm
  refine Fintype.sum_of_injective (Fin.castLE (by omega : n + 1 ≤ N + 1))
    (Fin.castLE_injective _) _ _ (fun x hx => ?_) (fun x => ?_)
  · have : ¬x.val < n + 1 := fun c => hx ⟨⟨x.val, c⟩, Fin.ext rfl⟩
    have wx : (⟨w.val, by omega⟩ : Fin (N + 1)).val < x.val := by
      change w.val < x.val
      have := w.isLt
      omega
    rw [rowFactor_zero_unequal u ⟨w.val, by omega⟩ η wx, zero_mul]
  · have f : rowFactor u w η x =
        rowFactor u ⟨w.val, by omega⟩ η (Fin.castLE (by omega : n + 1 ≤ N + 1) x) := by
      have z : (x = 0) = (Fin.castLE (by omega : n + 1 ≤ N + 1) x = 0) := by
        simp only [Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
      simp only [rowFactor, z, toep, of_apply, Fin.le_def, Fin.val_castLE]
    rw [f]
    congr 1
    symm
    change (gapMask hA s0 before later).inverse ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ =
      (gapMask hA s0 before stop).inverse x y
    exact unequal_inverse_restrict hA s0 before stop later nN oldInside newInside x y

/-- The support conclusion, on the actual shorter columns, from the common retained window.
`low` is a condition on that actual extended window, not equality of padded rows. -/
theorem unequal_stopped_rows_agree (hA : IsConnectedSkew A) {s₁ s₂ τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂) (nN : n < N)
    (cut₁₀ : IsCut A (s₁ - 1)) (stop₁ : IsCut A (s₁ + n))
    (cut₁N : IsCut A (s₁ + N)) (cut₂₀ : IsCut A (s₂ - 1))
    (cut₂N : IsCut A (s₂ + N)) (oldInside : s₁ + n < span A)
    (g₁ : s₁ + N < span A) (g₂ : s₂ + N < span A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1))
    (δw : δ ≤ w.val) (wτ : w.val < τ) (η : HField)
    (hη : η ∈ lettersBefore (τ + δ))
    (low : ∑ y : Fin (N + 1),
      (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂N).inverse ⟨w.val, by omega⟩ η y -
       postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁N).inverse ⟨w.val, by omega⟩ η y) *
         postForce (uS hA) τ y.val ∈ lettersBefore (τ + δ))
    (al₁ : ShortItems A s₁ n τ δ w.val) (al₂ : ShortItems A s₂ N τ δ w.val) :
    (∀ l : Fin (N + 1), δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁N).inverse ⟨w.val, by omega⟩ η l =
      postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂N).inverse ⟨w.val, by omega⟩ η l) ∧
    (∀ l : Fin (n + 1), δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ stop₁).inverse w η l =
      postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂N).inverse
        ⟨w.val, by omega⟩ η ⟨l.val, by omega⟩) := by
  have eq := stopped_rows_agree hA s₁0 s₂0 cut₁₀ cut₁N cut₂₀ cut₂N g₁ g₂ τ0 before
    ⟨w.val, by omega⟩ δw wτ η hη low
    (shortItems_extend_at_stop hA s₁0 stop₁ nN (w := w.val) (Nat.le_of_lt_succ w.isLt) al₁)
    al₂
  refine ⟨eq, ?_⟩
  intro l hl
  have e := eq ⟨l.val, by omega⟩ hl
  rw [unequal_postRow_restrict hA s₁0 cut₁₀ stop₁ cut₁N nN oldInside g₁] at e
  exact e

/-- Both endings of the unequal-stop lemma, obtained from the actual retained window.
The row-multiple hypothesis refers to its real weak inverses; it does not assume equality
of the post rows on the padded part. -/
theorem unequal_stopped_endings (hA : IsConnectedSkew A) {s₁ s₂ τ δ : ℕ}
    (s₁0 : 0 < s₁) (s₂0 : 0 < s₂) (nN : n < N)
    (cut₁₀ : IsCut A (s₁ - 1)) (stop₁ : IsCut A (s₁ + n))
    (cut₁N : IsCut A (s₁ + N)) (cut₂₀ : IsCut A (s₂ - 1))
    (cut₂N : IsCut A (s₂ + N)) (oldInside : s₁ + n < span A)
    (g₁ : s₁ + N < span A) (g₂ : s₂ + N < span A)
    (τ0 : 0 < τ) (before : IsCut A (τ - 1)) (w : Fin (n + 1))
    (δw : δ ≤ w.val) (wτ : w.val < τ) (η : HField)
    (hη : η ∈ lettersBefore (τ + δ))
    (scalar : ∑ y : Fin (N + 1),
      (postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂N).inverse ⟨w.val, by omega⟩ η y -
       postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁N).inverse ⟨w.val, by omega⟩ η y) *
         postForce (uS hA) τ y.val = 0)
    (rows : ∀ i : Fin (N + 1), i ≠ 0 → i.val < δ → ∃ c : HField,
      (toep N (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂N).inverse -
        (gapMask hA s₁0 cut₁₀ cut₁N).inverse)) i =
      c • (toep N (uS hA)⁻¹ * ((gapMask hA s₂0 cut₂₀ cut₂N).inverse -
        (gapMask hA s₁0 cut₁₀ cut₁N).inverse)) 0)
    (al₁ : ShortItems A s₁ n τ δ w.val) (al₂ : ShortItems A s₂ N τ δ w.val)
    (lam : (((gapMask hA s₂0 cut₂₀ cut₂N).inverse -
        (gapMask hA s₁0 cut₁₀ cut₁N).inverse) *ᵥ
          fun l => postForce (uS hA) τ l.val) 0 ≠ 0) :
    (∀ l : Fin (N + 1), τ + δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁N).inverse ⟨w.val, by omega⟩ η l = 0) ∧
    (∀ l : Fin (n + 1), τ + δ ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ stop₁).inverse w η l = 0) ∧
    (η ∈ lettersBefore τ →
      (∀ l : Fin (N + 1), τ ≤ l.val →
        postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁N).inverse ⟨w.val, by omega⟩ η l = 0) ∧
      (∀ l : Fin (n + 1), τ ≤ l.val →
        postRow (uS hA) (gapMask hA s₁0 cut₁₀ stop₁).inverse w η l = 0)) := by
  have eq := rows_eq_of_multiples hA s₁0 s₂0 cut₁₀ cut₁N cut₂₀ cut₂N
    g₁ g₂ τ0 before ⟨w.val, by omega⟩ δw wτ η hη scalar rows
    (shortItems_extend_at_stop hA s₁0 stop₁ nN (w := w.val) (Nat.le_of_lt_succ w.isLt) al₁) al₂
  have endδ := rows_vanish_of_eq hA s₁0 s₂0 cut₁₀ cut₁N cut₂₀ cut₂N
      τ0 before (show τ ≤ τ + δ by omega) ⟨w.val, by omega⟩ wτ η hη lam eq
  refine ⟨endδ, ?_, ?_⟩
  · intro l hl
    have z := endδ ⟨l.val, by omega⟩ hl
    rwa [unequal_postRow_restrict hA s₁0 cut₁₀ stop₁ cut₁N nN oldInside g₁] at z
  · intro hη₀
    have end₀ := rows_vanish_of_eq hA s₁0 s₂0 cut₁₀ cut₁N cut₂₀ cut₂N
      τ0 before (show τ ≤ τ by omega) ⟨w.val, by omega⟩ wτ η hη₀ lam eq
    refine ⟨end₀, ?_⟩
    intro l hl
    have z := end₀ ⟨l.val, by omega⟩ hl
    rwa [unequal_postRow_restrict hA s₁0 cut₁₀ stop₁ cut₁N nN oldInside g₁] at z

end SkewExistenceAyb.Forces
