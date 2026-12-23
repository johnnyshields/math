/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ClassAction
import SkewRibbonCuts.JointLabels

/-!
# Transport inside a run

`thm:action` in `sec:transport` of `shields-2026-skew-ribbon-cuts.tex`.
The local rule is chosen once for each incoming multiplicity, independent of the
location of the node. A local path lifts even when the last copy ends at the boundary.
-/
namespace SkewRibbonCuts
open SkewRibbonCoarsenings SkewRibbonAYB Finset

variable {K : Rib} {u : ℕ}

/-- The local pair of near powers are turns. -/
lemma node_hyp (hK : K.Valid) (hu : 0 < u) :
    PositionHyp (u*K.w) (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u) := by
  have h := nearPowerCuts_isCutSet hK.2 u
  refine ⟨Nat.mul_pos hu hK.1,h,nearPowerCuts_isCutSet (revCuts_isCutSet hK.2) u,?_⟩
  rw [← G_revCuts _ _ h,revCuts_nearPowerCuts hK.2]; rfl

/-- The birth set for any number of copies stabilizes in the first copy. -/
lemma node_births (hK : K.Valid) (hn : ¬ K.IsUnit) (hat : K.IsAtomic) (hne : K.rev ≠ K)
    (hu : 0 < u) : births (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u) (u*K.w-1) =
      births K.c K.rev.c (K.w-1) := by
  have hd := commonInnerWeight_one_of_atomic hK hn hat hne
  have h0 : ∀ x ≤ K.w - 1, Reach (births K.c K.rev.c (K.w-1)) (K.w-1) 0 x := by
    intro x hx
    apply (finest_residues (P := K.c) (Q := revCuts K.w K.c)
      ⟨hK.1,hK.2,revCuts_isCutSet hK.2,(G_revCuts _ _ hK.2).symm⟩ 0 (Nat.zero_le _) x hx).mpr
    rw [hd]; exact Nat.modEq_one
  have h := births_cells (Rib.two_le_w hK hn) hu hK.2 (revCuts_isCutSet hK.2)
    (A := ∅) (A' := ∅) (empty_subset _) (empty_subset _) h0 (u*K.w-1)
  have hle : K.w ≤ u*K.w := Nat.le_mul_of_pos_left _ hu
  rw [compCuts_empty,compCuts_empty,min_eq_right (by omega)] at h
  exact h

/-- One map per incoming multiplicity, with the same component guarantee at every node. -/
theorem node_maps (hK : K.Valid) :
    ∃ f : ∀ u : ℕ, 0 < u → CoarMor (u*K.w) (nearPowerCuts K.w K.c u)
      (nearPowerCuts K.w K.rev.c u), ∀ u hu,
      (f u hu).PreservesClasses
        (finest (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u)) := by
  have one (u : ℕ) (hu : 0 < u) :
      ∃ f : CoarMor (u*K.w) (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u),
        f.PreservesClasses (finest (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u)) := by
    obtain ⟨g,hg⟩ := positions_bijection (node_hyp hK hu)
    choose φ hφ using hg
    exact ⟨⟨g,φ,fun T o => (hφ T o).1⟩,fun T o => (hφ T o).2⟩
  choose f hf using one
  exact ⟨f,hf⟩

/-- A leaf of length `j` at offset `l` in a transported child stays in its global class. -/
theorem leaf_transport {F H : Finset ℕ} {N e a l v j x y : ℕ}
    (hK : K.Valid) (hn : ¬ K.IsUnit) (hat : K.IsAtomic) (hne : K.rev ≠ K) (hu : 0 < u)
    (hlayer : births F H (N - 1) = (births K.c K.rev.c (K.w - 1)).image (e * ·))
    (hnode : a + e * (u * K.w) ≤ N) (hfit : l + j ≤ e * v) (hj : 0 < j)
    (hv : v ≤ u * K.w) (hv0 : 0 < v)
    (path : finest (nearPowerCuts K.w K.c u) (nearPowerCuts K.w K.rev.c u) (u * K.w - v) x y) :
    finest F H (N - j) (a + e * x + l) (a + e * y + l) := by
  unfold finest at *
  rw [← reach_births_restrict (show N-j ≤ N-1 by omega),hlayer]
  rw [← reach_births_restrict (show u * K.w - v ≤ u * K.w - 1 by omega),
    node_births hK hn hat hne hu] at path
  rw [add_right_comm a _ l,add_right_comm a (e*y) l]
  apply reach_lift_affine _ path
  have h := congrArg (e * ·) (Nat.sub_add_cancel hv)
  rw [Nat.mul_add] at h
  omega

end SkewRibbonCuts
