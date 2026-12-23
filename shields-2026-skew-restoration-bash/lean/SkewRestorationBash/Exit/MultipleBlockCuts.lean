/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleLinkChildWindow

/-!
# The cut inequalities of an interior block

An interior block of a profile has a genuine cut at its first flag (when it is not the first of all
flags), a genuine cut right after its last flag (when there is one), and no cut between consecutive
flags inside.  In the lists of the profile these are the inequalities `ξ_{f+1} < ζ_{f-1}`,
`ξ_{l+2} < ζ_l` and `ζ_{j-1} ≤ ξ_{j+1}`, which are the inputs of `linkQ_child_block`.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

section

variable {m : ℕ} (P : SkewGluing.Profile m) (ic : Fin m)

/-- The cut at the first flag `f` of an interior block. -/
theorem block_cut_first (f : Fin m)
    (hfd : interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic = f) (hf : 0 < f.val) :
    P.xi ⟨f.val + 1, by have := f.isLt; omega⟩ < P.zeta ⟨f.val - 1, by have := f.isLt; omega⟩ := by
  have hfm := f.isLt
  have hfmem : interiorBlock (SkewRibbonPeriod.toCornerProfile P) f =
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ic := by
    have := interiorBlockFirst_mem (SkewRibbonPeriod.toCornerProfile P) ic
    rw [mem_interiorBlockFiber, hfd] at this
    exact this
  have hprev : interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨f.val - 1, by omega⟩ <
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) f := by
    have hle := interiorBlock_mono (SkewRibbonPeriod.toCornerProfile P)
      (Fin.mk_le_mk.mpr (by omega) : (⟨f.val - 1, by omega⟩ : Fin m) ≤ f)
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hin : (⟨f.val - 1, by omega⟩ : Fin m) ∈
          interiorBlockFiber (SkewRibbonPeriod.toCornerProfile P) ic := by
        rw [mem_interiorBlockFiber]; exact h.trans hfmem
      have := Fin.le_def.mp
        ((mem_interiorBlockFiber_iff (SkewRibbonPeriod.toCornerProfile P) ic _).mp hin).1
      rw [hfd] at this
      change f.val ≤ f.val - 1 at this
      omega
  obtain ⟨k, hk, hjk, hkf⟩ := exists_interiorCut_of_block_lt
    (SkewRibbonPeriod.toCornerProfile P) f ⟨f.val - 1, by omega⟩ hprev
  have hkeq : k = f := by
    apply Fin.ext
    have h1 : f.val - 1 < k.val := Fin.lt_def.mp hjk
    have h2 : k.val ≤ f.val := Fin.le_def.mp hkf
    omega
  subst hkeq
  exact (Finset.mem_filter.mp hk).2.2

/-- The cut right after the last flag `l` of an interior block. -/
theorem block_cut_last (l : Fin m)
    (hld : interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic = l) (hl : l.val + 1 < m) :
    P.xi ⟨l.val + 2, by omega⟩ < P.zeta ⟨l.val, by omega⟩ := by
  have hlmem : interiorBlock (SkewRibbonPeriod.toCornerProfile P) l =
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ic := by
    have := interiorBlockLast_mem (SkewRibbonPeriod.toCornerProfile P) ic
    rw [mem_interiorBlockFiber, hld] at this
    exact this
  have hnext : interiorBlock (SkewRibbonPeriod.toCornerProfile P) l <
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨l.val + 1, hl⟩ := by
    have hle := interiorBlock_mono (SkewRibbonPeriod.toCornerProfile P)
      (Fin.mk_le_mk.mpr (by omega) : l ≤ (⟨l.val + 1, hl⟩ : Fin m))
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hin : (⟨l.val + 1, hl⟩ : Fin m) ∈
          interiorBlockFiber (SkewRibbonPeriod.toCornerProfile P) ic := by
        rw [mem_interiorBlockFiber]; exact h.symm.trans hlmem
      have := Fin.le_def.mp
        ((mem_interiorBlockFiber_iff (SkewRibbonPeriod.toCornerProfile P) ic _).mp hin).2
      rw [hld] at this
      change l.val + 1 ≤ l.val at this
      omega
  obtain ⟨k, hk, hjk, hkf⟩ := exists_interiorCut_of_block_lt
    (SkewRibbonPeriod.toCornerProfile P) ⟨l.val + 1, hl⟩ l hnext
  have hkeq : k = ⟨l.val + 1, hl⟩ := by
    apply Fin.ext
    have h1 : l.val < k.val := Fin.lt_def.mp hjk
    have h2 : k.val ≤ l.val + 1 := Fin.le_def.mp hkf
    change k.val = l.val + 1
    omega
  subst hkeq
  exact (Finset.mem_filter.mp hk).2.2

/-- No cut between consecutive flags of an interior block. -/
theorem block_no_inner_cut (f l : Fin m)
    (hfd : interiorBlockFirst (SkewRibbonPeriod.toCornerProfile P) ic = f)
    (hld : interiorBlockLast (SkewRibbonPeriod.toCornerProfile P) ic = l) {j : ℕ} (hj : j < m)
    (hf : f.val < j) (hl : j ≤ l.val) :
    P.zeta ⟨j - 1, by omega⟩ ≤ P.xi ⟨j + 1, by omega⟩ := by
  have hmem (x : ℕ) (hx : x < m) (h1 : f.val ≤ x) (h2 : x ≤ l.val) :
      interiorBlock (SkewRibbonPeriod.toCornerProfile P) ⟨x, hx⟩ =
        interiorBlock (SkewRibbonPeriod.toCornerProfile P) ic := by
    rw [← mem_interiorBlockFiber, mem_interiorBlockFiber_iff, hfd, hld]
    exact ⟨Fin.le_def.mpr h1, Fin.le_def.mpr h2⟩
  have e : (⟨j - 1 + 1, by omega⟩ : Fin m) = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
  have h := zeta_le_xi_of_same_block P (j := j - 1) (by omega)
    ((hmem (j - 1) (by omega) (by omega) (by omega)).trans
      (by rw [e]; exact (hmem j hj (by omega) hl).symm))
  have e2 : (⟨j - 1 + 2, by omega⟩ : Fin (m + 1)) = ⟨j + 1, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e2] at h
  exact h

end

end SkewRestorationBash
