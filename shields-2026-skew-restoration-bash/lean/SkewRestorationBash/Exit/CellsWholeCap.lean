/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsLiteralCaps
import SkewRestorationBash.Exit.CellsHeadBoard
import SkewRestorationBash.Exit.CellsCapCreation
import SkewRestorationBash.PureCellHeadWords
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# The pin-zero cap of a composite

For a composite `η.compose A` the whole proper board has square cuts at `w + 1` in both
orientations (the singleton heights `hwd A 0 = hwd A (span A - 1) = 1` come from the closed caps,
with no assumption on the interior of `A`), and its first `w + 1` retained flags are the native
words of `η` at ports `(0, 1)`.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

theorem hwd_zero_eq_one {A : Diagram} : hwd A 0 = 1 := hwd_zero A

theorem hwd_pred_span_eq_one {A : Diagram} (hA : IsConnectedSkew A) :
    hwd A ((span A : ℤ) - 1) = 1 := by
  have h := hwd_span hA
  have hs := span_pos hA
  have e := hwd_succ A (k := (span A : ℤ) - 1) (by omega)
  rw [show (span A : ℤ) - 1 + 1 = span A by ring, Yw_span hs, Xw_span hs] at e
  omega

/-- The composite has square cuts at `w + 1` in both orientations. -/
theorem compose_cut_w1 {η : MarkedInner} (hη : η.IsLegal) (hp : 2 ≤ η.period) {A : Diagram}
    (hA : IsConnectedSkew A) :
    HasPhysicalSquareCutBefore (η.compose A) (η.width + 1) ∧
      HasPhysicalSquareCutBefore (rotate (η.compose A)) (η.width + 1) := by
  have hF : IsConnectedSkew (η.compose A) := hη.isConnectedSkew_compose hA
  have hpZ : (η.period.toNat : ℤ) = η.period := hη.period_toNat_cast
  have hwq : (η.width : ℤ) < η.period := hη.2.2.1.2
  have hspan : (span (η.compose A) : ℤ) = (span A : ℤ) * η.period + η.width :=
    MarkedInner.span_compose hA hη
  have hM := span_pos hA
  have hpin0 := (hη.hwd_compose_private hp hA (j := 0) le_rfl (by omega)).1
  rw [zero_mul, zero_add, hwd_zero_eq_one] at hpin0
  have hpin1 := (hη.hwd_compose_private hp hA (j := (span A : ℤ) - 1) (by omega) (by omega)).2
  rw [hwd_pred_span_eq_one hA] at hpin1
  have hLle : η.width + 1 ≤ span (η.compose A) := by
    have : ((η.width + 1 : ℕ) : ℤ) ≤ span (η.compose A) := by
      push_cast; nlinarith
    exact_mod_cast this
  refine ⟨nativeCut_of_hwd_pred hF (by omega) hLle ?_, ?_⟩
  · change hwd (η.compose A) ((η.width + 1 : ℕ) - 1 : ℤ) = 1
    have : ((η.width + 1 : ℕ) : ℤ) - 1 = η.widthZ := by
      simp [MarkedInner.widthZ]
    rw [this]; exact hpin0
  · have hreflect : hwd (rotate (η.compose A)) (η.width : ℤ) =
        hwd (η.compose A) ((span (η.compose A) : ℤ) - 1 - η.width) := by
      rw [hwd_eq_height (isConnectedSkew_rotate hF) (k := (η.width : ℤ)) (by positivity)
        (by rw [span_rotate]; omega), SkewRibbonPeriod.height_rotate_at hF,
        hwd_eq_height hF (k := (span (η.compose A) : ℤ) - 1 - η.width) (by omega) (by omega)]
    have hrot : hwd (rotate (η.compose A)) (η.width : ℤ) = 1 := by
      rw [hreflect]
      have e : (span (η.compose A) : ℤ) - 1 - η.width =
          ((span A : ℤ) - 1) * η.period + η.period - 1 := by rw [hspan]; ring
      rw [e]; exact hpin1
    apply nativeCut_of_hwd_pred (isConnectedSkew_rotate hF) (by omega)
      (by rw [span_rotate]; exact hLle)
    simpa using hrot

end SkewRestorationBash
