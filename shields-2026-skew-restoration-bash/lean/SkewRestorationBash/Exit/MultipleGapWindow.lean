/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleChildWindow
import SkewRestorationBash.Exit.MultipleWindowOfCuts

/-!
# The residue window of a gap

A profile `P` whose diagram `F` has the two square cuts bounding a gap, at `a` and `a + len`, with
the gap inside the profile (`a + len ≤ top + 1`) and the signed top cofactor regular at the
selected coordinate, has a residue window on `[a, a + len)`.  Its labels are the retained rows of
the profile that lie in the window; its rows and columns are the probe rows and columns of `P`.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- **The residue window of a gap from its two cuts.** -/
theorem exists_gap_window {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SelectedCoordinate X hX) {F : Diagram} {n : ℕ} (P : CornerGluing.Profile n) (u : ℤ × ℤ)
    (hP : F = CornerGluing.translate u P.cells) (a len : ℕ)
    (hfit : a + len ≤ (P.topVar : ℕ) + 1)
    (hbefore : HasPhysicalSquareCutBefore F a) (hafter : HasPhysicalSquareCutBefore F (a + len))
    (hreg : c.residueMap (MvPolynomial.pderiv P.topVar P.schur) ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R S : J ↪ Fin len)
      (W : ResidueChildWindow c ((P.topVar : ℕ) + 1) len (Fin n) J R S),
      W.start = a ∧ W.rows = (Fin.succEmb n).trans (residueProbeRows P) ∧
        W.cols = Fin.castSuccEmb.trans (residueProbeCols P) := by
  let r := (Fin.succEmb n).trans (residueProbeRows P)
  let s := Fin.castSuccEmb.trans (residueProbeCols P)
  have hr (i : Fin n) : ((r i).val : ℤ) = P.xi i.succ :=
    Int.toNat_of_nonneg (P.xi_pos i.succ).le
  have hs' (i : Fin n) : ((s i).val : ℤ) = P.zeta i.castSucc :=
    Int.toNat_of_nonneg (P.zeta_nonneg i.castSucc)
  obtain ⟨B, hAB, hBA⟩ := original_proper_residue_inverse_exists c P r s hr hs' hreg
  have h0 := original_profile_flags_at_physical_cut P u hP a hbefore r s hr hs'
  have h1 := original_profile_flags_at_physical_cut P u hP (a + len) hafter r s hr hs'
  exact ⟨_, inferInstance, inferInstance, _, _,
    residueWindowOfCuts c r s B hAB hBA hfit h0 h1, rfl, rfl, rfl⟩

end SkewRestorationBash
