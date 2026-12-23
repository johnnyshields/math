/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8Assembly
import SkewRestorationBash.OrdinaryBoardFlags
import SkewRestorationBash.Exit.CellsZeroWords
import SkewRestorationBash.Exit.CellsRotateWords

/-!
# The native live-minus-zero gap scalar is nonzero

`H8NativePairLaws.left_gap` writes the difference of the two normalized native tables as
`cL • h8CommonGap w T`.  The scalar `cL` is nonzero because the two tables are different boards:
their flag lists differ at a port.  In each of the four cases the native word at the row port `s`
(cases `a`, `c`), at the row port `t` (case `b`) or at the column port `t` (case `d`) is the port
bit, which is `0` in the zero table and `1` in the one table, or the reverse for the complemented
port.  Boards with equal normalized inverses in a common gauge have equal flag lists
(`gapBoard_flags_of_normalized_eq`), so the two normalized models are different.  This is the
paper's "the two actual complete lists differ by a real rank", and it gives
`λ ≠ 0` without comparing the two gaps with a candidate.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- **The one table and the zero table of a native read differ.** -/
theorem native_flags_differ {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) :
    ¬ (N.zero.rows = N.one.rows ∧ N.zero.cols = N.one.cols) := by
  subst hw
  rintro ⟨hr, hc⟩
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hrow (i : Fin (η.width + 1)) : nativeGridRowWord η s t i.val 0 0 = 1 ↔
      nativeGridRowWord η s t i.val 1 1 = 1 := by
    rw [← (hZ i).1, ← (hO i).1, hr]
  have hcol (i : Fin (η.width + 1)) : nativeGridColWord η s t i.val 0 0 = 1 ↔
      nativeGridColWord η s t i.val 1 1 = 1 := by
    rw [← (hZ i).2, ← (hO i).2, hc]
  have hwz : (η.widthZ : ℤ) = (η.width : ℤ) := rfl
  rcases hcase : η.case with _ | _ | _ | _
  · -- case a: the row port at `s`
    have h := hrow ⟨s.toNat, by omega⟩
    simp only [nativeGridRowWord, hcase, show ((s.toNat : ℕ) : ℤ) = s by omega, ite_true] at h
    simp at h
  · -- case b: the row port at `t`
    have h := hrow ⟨t.toNat, by omega⟩
    simp only [nativeGridRowWord, hcase, show ((t.toNat : ℕ) : ℤ) = t by omega, ite_true] at h
    simp at h
  · -- case c: the row port at `s`
    have h := hrow ⟨s.toNat, by omega⟩
    simp only [nativeGridRowWord, hcase, show ((s.toNat : ℕ) : ℤ) = s by omega, ite_true] at h
    simp at h
  · -- case d: the column port at `t`, `t ≠ s`
    have hne := phases_ne_of_mixed hη hph (Or.inr hcase)
    have h := hcol ⟨t.toNat, by omega⟩
    have ht' : ((t.toNat : ℕ) : ℤ) = t := by omega
    simp [nativeGridColWord, hcase, ht', Ne.symm hne] at h

/-- **The normalized one model and zero model of a native read differ.** -/
theorem native_oneModel_ne_zeroModel {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) :
    N.oneModel ≠ N.zeroModel := by
  intro h
  exact native_flags_differ hη hph hw N hZ hO
    (gapBoard_flags_of_normalized_eq N.zero N.one (capSeriesGauge w N.gauge) h.symm)

/-- **`cL ≠ 0`.**  The live-minus-zero gap scalar of a native read is nonzero whenever its tables
are the native tables of a legal nonempty mark. -/
theorem native_gap_scalar_ne_zero {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) {w : ℕ} (hw : η.width = w) (N : H8NativeRead w)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N) (T : PowerSeries CohField)
    {c : CohField} (hgap : N.oneModel - N.zeroModel = c • h8CommonGap w T) : c ≠ 0 := by
  rintro rfl
  rw [zero_smul, sub_eq_zero] at hgap
  exact native_oneModel_ne_zeroModel hη hph hw N hZ hO hgap

end SkewRestorationBash
