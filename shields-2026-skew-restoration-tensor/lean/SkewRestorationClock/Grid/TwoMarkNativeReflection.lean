/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkNativeReflection.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionGriddedS
import SkewRestorationClock.Grid.TwoMarkRunGeometry

/-! The half-turn sends a native cut head to the reflected index with the carried mark. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Windows

/-- Reflect the outer witness of a native head. The extra before-cut becomes the required
cut after the reflected head, so the result applies in particular at the last internal head. -/
theorem freeNative_rotate {r p M j : ℕ} (PH : Profile (r + 1)) {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hp : 0 < p)
    (hsp : Prof.span PH = M * p + ω.width)
    (hcut : IsCut (Prof.properPaddedInverse PH) (j * p))
    (hnat : FreeNative PH ω p M j) : FreeNative PH.rotate ω.rotate p M (M - j) := by
  obtain ⟨A, hA, hAsp, hj, hjM, _, _, hbits, hwords⟩ := hnat
  have hshift : j * p + (M - j) * p = M * p := by
    rw [← Nat.add_mul, show j + (M - j) = M by omega]
  have hzp : 0 < j * p := Nat.mul_pos hj hp
  have hrsp : Prof.span PH.rotate = M * p + ω.width :=
    (Domino.span_rotate_eq PH).trans hsp
  have hp' : span PH.cells = M * p + ω.width := Prof.span_cells.trans hsp
  have hrp' : span PH.rotate.cells = M * p + ω.width := Prof.span_cells.trans hrsp
  have hcomp : span (ω.compose A) = M * p + ω.width := by
    rw [span_compose_nat hω hper hA, hAsp]
  have hw : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
  refine ⟨SkewGluing.rotate A, isConnectedSkew_rotate hA, by rwa [SkewGluing.span_rotate],
    by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [hw]
    apply (isCut_antiT_iff_rotate PH).1
    apply Ribbon.isCut_antiT_of _ (by omega)
    rwa [show Prof.span PH + 1 - ((M - j) * p + ω.width + 1) = j * p by omega]
  · rw [wordY_rotate hA (by omega), wordX_rotate hA (by omega),
      show span A - (M - j) = j by omega]
    exact hbits.symm
  · intro d hd
    rw [hw] at hd
    let q := (M - j) * p + d
    have hq : q ≤ span PH.cells := by dsimp [q]; omega
    have hq' : q ≤ span PH.rotate.cells := by dsimp [q]; omega
    have hqA : q ≤ span (ω.compose A) := by dsimp [q]; omega
    have he : span PH.cells - q = j * p + (ω.width - d) := by dsimp [q]; omega
    have heA : span (ω.compose A) - q = j * p + (ω.width - d) := by dsimp [q]; omega
    have hX : wordX PH.rotate.cells q = wordX (SkewGluing.rotate PH.cells) q := by
      rw [Windows.rotate_cells_eq PH, Words.wordX_translate PH.rotate.isConnectedSkew_cells _ hq']
    have hY : wordY PH.rotate.cells q = wordY (SkewGluing.rotate PH.cells) q := by
      rw [Windows.rotate_cells_eq PH, Words.wordY_translate PH.rotate.isConnectedSkew_cells _ hq']
    change wordX PH.rotate.cells q = wordX (ω.rotate.compose (SkewGluing.rotate A)) q ∧
      wordY PH.rotate.cells q = wordY (ω.rotate.compose (SkewGluing.rotate A)) q
    rw [hX, hY, MarkedInner.rotate_compose hA.2.1 ω,
      wordX_rotate PH.isConnectedSkew_cells hq, wordY_rotate PH.isConnectedSkew_cells hq,
      wordX_rotate (hω.isConnectedSkew_compose hA) hqA,
      wordY_rotate (hω.isConnectedSkew_compose hA) hqA, he, heA]
    exact ⟨(hwords _ (Nat.sub_le _ _)).2, (hwords _ (Nat.sub_le _ _)).1⟩

end SkewRestorationClock.Grid
