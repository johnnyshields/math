/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWholeCapBoard
import SkewRestorationBash.Exit.CellsLiteralCaps

/-!
# The pin-zero cap of a composite carries the native words at ports `(0, 1)`

The cap board of the whole proper board of `η.compose A` has the flags of the closed words of the
composite on `[0, w]`, which are the native words of `η` at the grid-zero ports `(Xw A 0, Yw A 0) =
(0, 1)`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

theorem source_cap_flags {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hp : 2 ≤ η.period) {A : Diagram} (hA : IsConnectedSkew A) {n : ℕ}
    (hN : (cellProfile (η.compose A)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {w : ℕ} (hw0 : η.width = w) (hwn : w + 1 ≤ n + 1)
    (cap : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : ∀ x : Fin (w + 1), x ∈ cap.rows ↔
      ∃ iw, ((wholeProperRows (cellProfile (η.compose A)).2 hN) iw).val = x.val)
    (hc : ∀ x : Fin (w + 1), x ∈ cap.cols ↔
      ∃ iw, ((wholeProperCols (cellProfile (η.compose A)).2 hN) iw).val = x.val) :
    CapWindowFlags η s t cap := by
  subst hw0
  have hF : IsConnectedSkew (η.compose A) := hη.isConnectedSkew_compose hA
  have hspan : (span (η.compose A) : ℤ) = (n + 1 : ℕ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hF).trans hN
  have hw (i : Fin (η.width + 1)) : (i.val : ℤ) ≤ η.widthZ := by
    have := Nat.le_of_lt_succ i.isLt
    change (i.val : ℤ) ≤ (η.width : ℤ)
    exact_mod_cast this
  have hwords (i : Fin (η.width + 1)) :
      Xw (η.compose A) (i.val : ℤ) = nativeGridRowWord η s t i.val 0 1 ∧
      Yw (η.compose A) (i.val : ℤ) = nativeGridColWord η s t i.val 0 1 := by
    have h := native_grid_all_closed_words hη hph hp hA (j := 0) (x := i.val) le_rfl
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (hw i)
    rw [zero_mul, zero_add, Xw_zero, Yw_zero] at h
    exact h
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [hr i, ← (hwords i).1]
    by_cases h0 : i.val = 0
    · rw [h0, Nat.cast_zero, Xw_zero]
      exact ⟨fun ⟨iw, hiw⟩ => absurd hiw (by have := whole_proper_row_pos hN iw; omega),
        fun h => absurd h (by norm_num)⟩
    · have hx : i.val ≤ n := by have := i.isLt; omega
      have := proper_row_mem_iff_Xw (η.compose A) hF hN (p := i.val) (Nat.pos_of_ne_zero h0) hx
        (by have := i.isLt; omega)
      rw [← this]
      constructor
      · rintro ⟨iw, hiw⟩; exact ⟨iw, Fin.ext hiw⟩
      · rintro ⟨iw, hiw⟩; exact ⟨iw, by rw [hiw]⟩
  · rw [hc i, ← (hwords i).2]
    by_cases h0 : i.val = 0
    · rw [h0, Nat.cast_zero, Yw_zero]
      exact ⟨fun ⟨iw, hiw⟩ => absurd hiw (by have := whole_proper_col_pos hN iw; omega),
        fun h => absurd rfl h.1⟩
    · have hx : i.val ≤ n := by have := i.isLt; omega
      have := proper_col_mem_iff_Yw (η.compose A) hF hN (p := i.val) (Nat.pos_of_ne_zero h0) hx
        (by have := i.isLt; omega)
      rw [← this]
      constructor
      · rintro ⟨iw, hiw⟩; exact ⟨h0, ⟨iw, Fin.ext hiw⟩⟩
      · rintro ⟨-, iw, hiw⟩; exact ⟨iw, by rw [hiw]⟩

end SkewRestorationBash
