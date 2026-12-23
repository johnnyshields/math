/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsWindowWords
import SkewRestorationBash.PureCellH8SourcePhases

/-!
# Component head facts from the shared end windows

A component `Y` whose southwest normalization has the end windows of the original cells `E`
(`a27geometry:shared-heads`) has the same closed head words on `[0, w]` and the same physical
coframe prefix.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

theorem component_words_of_windows {E Y : Diagram} {w : ℕ} (hE : IsConnectedSkew E)
    (hY : IsConnectedSkew Y)
    (M : MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize Y) 0 (span E) w)
    {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ w) : Xw Y x = Xw E x ∧ Yw Y x = Yw E x :=
  (carried_head_words hE hY (N := span E) (by simpa using M) h0 h1).1

theorem component_coframe_of_windows {ω : MarkedInner} (hω : ω.IsLegal) {Y : Diagram}
    (M : MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Y) 0
      (SkewGluing.span ω.E) ω.width) :
    ∀ k ≤ ω.width, (cellPhysicalCoframe Y).coeff k = (cellPhysicalCoframe ω.E).coeff k ∧
      (cellPhysicalCoframe (SkewGluing.rotate Y)).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate ω.E)).coeff k := fun k hk =>
  ⟨((shared_head_coframes_of_mark_windows hω M) k hk).1.symm,
    ((shared_head_coframes_of_mark_windows hω M) k hk).2.symm⟩

/-- The first and last `p` coframe coefficients of a composite are those of the original cells. -/
theorem compose_coframe_prefix {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : k < η.period.toNat) :
    (cellPhysicalCoframe (η.compose D)).coeff k = (cellPhysicalCoframe η.E).coeff k ∧
      (cellPhysicalCoframe (SkewGluing.rotate (η.compose D))).coeff k =
        (cellPhysicalCoframe (SkewGluing.rotate η.E)).coeff k := by
  let A := rowCells 0 (1 : ℤ)
  have hA : IsConnectedSkew A := isConnectedSkew_rowCells (by norm_num)
  have hProbe : η.compose A = η.E := by
    change η.compose (rowCells 0 1) = η.E
    rw [show rowCells 0 1 = ({(0, 0)} : Diagram) by decide]
    exact SkewAreaInduction.compose_zero_cell η
  have h1 := SkewAreaInduction.marked_compose_first_coframe_window hη hq hD hA hk
  have h2 := SkewAreaInduction.marked_compose_last_coframe_window hη hq hD hA hk
  rw [hProbe] at h1 h2
  exact ⟨h1, h2⟩

end SkewRestorationBash
