/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NativeSlotsAudit
import SkewRestorationClock.Grid.CoveredHeadRepair
import SkewRestorationClock.Domino.SelInclWidthZero

/-!
# Which inputs of the nonribbon route are trivial at width zero

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (l. 913-922): "at
width zero only the two joining labels remain".

At width `0` a window is one position.  For a connected diagram `B` (`wordX B 0 = 0`,
`wordY B 0 = 1`, `wordX B (span B) = 1`, `wordY B (span B) = 0`):

* `headSupp_zero_initial`, `headSupp_zero_terminal`: the initial head has both labels at phase
  `0` and the terminal head has none, so the populations `|headSupp 0| = |headSupp M| + 2` and the sandwich
  `headSupp M ⊆ headSupp j ⊆ headSupp 0` hold for every `B` and every `j`
  (`populations_zero`, `sandwich_zero`);
* `nativeSlots_zero`: `NativeSlots p 0 H` for every `H` (the labels `(X, 0)`, `(Y, 0)`);
* `enterDeviationLower_zero`: the deviation `Y` of `lem:enter` is `1 × 1` with zero first row, so it is zero
  (`NonribbonThinLower` at width `0`);
* `firstHeadBetween_zero`: `Cell.FirstHeadBetween` of the proper selections of a profile at `w = 0`
  (the terminal column clause has the premise `span ∈ C`, false).

What remains at width zero in the nonribbon case is `NonribbonPrivate`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

theorem headSupp_zero_initial (B : Diagram) (p : ℕ) :
    headSupp B p 0 0 = {(Label.X, 0), (Label.Y, 0)} := by
  ext ⟨ℓ, a⟩
  simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, zero_mul, zero_add]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · cases ℓ <;> simp [support, wordX_zero, wordY_zero]
  · cases ℓ <;> simp <;> omega

theorem headSupp_zero_terminal {B : Diagram} (hB : IsConnectedSkew B) {p j : ℕ}
    (hj : j * p = span B) : headSupp B p 0 j = ∅ := by
  ext ⟨ℓ, a⟩
  simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro ha
  have : a = 0 := by omega
  subst this
  cases ℓ <;> simp [support, hj, wordX_span hB, wordY_span hB]

theorem populations_zero {B : Diagram} (hB : IsConnectedSkew B) {p M : ℕ} (hM : M * p = span B) :
    (headSupp B p 0 0).card = (headSupp B p 0 M).card + 2 := by
  rw [headSupp_zero_initial, headSupp_zero_terminal hB hM]
  decide

theorem sandwich_zero {B : Diagram} (hB : IsConnectedSkew B) {p M : ℕ} (hM : M * p = span B)
    (j : ℕ) : headSupp B p 0 j ⊆ headSupp B p 0 0 ∧ headSupp B p 0 M ⊆ headSupp B p 0 j := by
  refine ⟨?_, ?_⟩
  · rw [headSupp_zero_initial]
    intro a ha
    have h2 := (Finset.mem_filter.mp ha).1
    have : a.2 = 0 := by
      have := (Finset.mem_product.mp h2).2
      simp at this; omega
    cases' a with ℓ r
    subst this
    cases ℓ <;> simp
  · rw [headSupp_zero_terminal hB hM]; exact Finset.empty_subset _

theorem nativeSlots_zero (p : ℕ) (H : Diagram) : NativeSlots p 0 H := by
  refine ⟨{(Label.X, 0), (Label.Y, 0)}, by decide, ?_⟩
  rintro ⟨ℓ, a⟩ ha -
  have : a = 0 := by simpa using ha
  subst this
  cases ℓ <;> simp

/-- **`FirstHeadBetween` at width zero for the proper selections of a profile.** -/
theorem firstHeadBetween_zero {r : ℕ} (PH : Profile (r + 1)) {a b : ℕ}
    (hbm : b + 0 = Prof.span PH) (hw0 : 0 + (0 + 1) ≤ Prof.span PH + 1)
    (hws : a + (0 + 1) ≤ Prof.span PH + 1) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) a b 0 hbm hw0 hws := by
  have hb : b = Prof.span PH := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, fun x _ => Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega)))⟩
    intro x hx
    have := ((mem_winSel_rows PH hw0 x).mp hx).1
    have hx0 : (x : ℕ) = 0 := by omega
    rw [hx0, add_zero, wordX_zero] at this
    exact absurd this (by norm_num)
  · intro i hi hmem
    have hi0 : i = 0 := by omega
    subst hi0
    exfalso
    have h := (Domino.mem_properCol_iff PH ⟨b + 0, by omega⟩).mp hmem
    have h1 := h.1
    simp only [add_zero] at h1
    have hsp : SkewGluing.span PH.cells = Prof.span PH := Prof.span_cells (P := PH)
    rw [hb, ← hsp, wordY_span PH.isConnectedSkew_cells] at h1
    exact absurd h1 (by norm_num)
  · intro i hi; omega

/-- **`FirstHeadBetween` for a width `w = 0` given as a hypothesis** (the form in `NonribbonHeadLayoutP`:
with `large := ∅` the covered clause is empty and the free clause is this). -/
theorem firstHeadBetween_of_width_zero {r : ℕ} (PH : Profile (r + 1)) {a b w : ℕ} (hw : w = 0)
    (hbm : b + w = Prof.span PH) (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1)
    (hws : a + (w + 1) ≤ Prof.span PH + 1) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) a b w hbm hw0 hws := by
  subst hw
  exact firstHeadBetween_zero PH hbm hw0 hws

/-- **`EnterDeviationLower` at width zero** (the matrix `Y` is `1 × 1` with zero first row). -/
theorem enterDeviationLower_zero {m s : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    EnterDeviationLower (m := m) (w := 0) (s := s) L := by
  intro Y hY0 _ i j _
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  exact hY0 j

end SkewRestorationClock.Ribbon
