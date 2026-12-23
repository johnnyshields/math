-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasTranslate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasTranslate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasTranslate.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFlagsFromCoframes
import SkewRibbonRecognition.Cofaces.MatrixPowersSwap
import SkewRibbonRecognition.Cofaces.FlagsDetermine

/-!
# The atlas index sets of the half-turn diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the positive present
columns and the non-rows of the half-turn diagram `rotate V` are, in terms of the profile `P` of
`V`, the sets `{m : ∃ i, P.ξ_{i+1} = P.ξ_0 - m}` and `{m : ¬ ∃ j, P.ζ_j = P.ξ_0 - m}` inside
`(0, span V)`.

* `mem_posCols_rotate`, `mem_nonRows_rotate`, `mem_rowSet_rotate`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewCoframeRigidity SkewCoframeRigidity.Coframe

theorem mem_posCols_rotate {V : Diagram} (hV : IsConnectedSkew V) (m : ℕ) :
    m ∈ posCols (SkewGluing.rotate V) ↔
      0 < m ∧ m < span V ∧ ∃ i : Fin (cellProfile V).1,
        (cellProfile V).2.xi i.succ = (cellProfile V).2.xi 0 - m := by
  have hN : (span V : ℤ) = (cellProfile V).2.xi 0 := span_eq_xi_zero hV
  unfold posCols
  rw [Finset.mem_filter, Finset.mem_Ioo, span_rotate, betaY_rotate hV, Finset.mem_image]
  constructor
  · rintro ⟨⟨h0, h1⟩, x, hx, hxm⟩
    obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
    refine ⟨h0, h1, ?_⟩
    cases i using Fin.cases with
    | zero => exfalso; have := hi; omega
    | succ i => exact ⟨i, by omega⟩
  · rintro ⟨h0, h1, i, hi⟩
    exact ⟨⟨h0, h1⟩, (cellProfile V).2.xi i.succ, Endpoints.mem_betaX_iff.mpr ⟨i.succ, rfl⟩,
      by omega⟩

theorem mem_nonRows_rotate {V : Diagram} (hV : IsConnectedSkew V) (m : ℕ) :
    m ∈ nonRows (SkewGluing.rotate V) ↔
      0 < m ∧ m < span V ∧ ¬ ∃ j : Fin (cellProfile V).1,
        (cellProfile V).2.zeta j.castSucc = (cellProfile V).2.xi 0 - m := by
  have hN : (span V : ℤ) = (cellProfile V).2.xi 0 := span_eq_xi_zero hV
  unfold nonRows
  rw [Finset.mem_filter, Finset.mem_Ioo, span_rotate, betaX_rotate hV, Finset.mem_image]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnot⟩
    refine ⟨h0, h1, fun ⟨j, hj⟩ => hnot ⟨(cellProfile V).2.zeta j.castSucc,
      Endpoints.mem_betaY_iff.mpr ⟨j.castSucc, rfl⟩, by omega⟩⟩
  · rintro ⟨h0, h1, hnot⟩
    refine ⟨⟨h0, h1⟩, fun ⟨y, hy, hym⟩ => ?_⟩
    obtain ⟨l, hl⟩ := Endpoints.mem_betaY_iff.mp hy
    by_cases hlast : l = Fin.last _
    · subst hlast
      rw [Profile.zeta_last] at hl
      omega
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
      exact hnot ⟨j, by omega⟩

theorem mem_rowSet_rotate {n : ℕ} (P : Profile n) (m : ℕ) (hm : 0 < m) :
    m ∈ SkewCoframeRigidity.Coframe.rowSet (betaDiagramOf P.rotate) ↔ ∃ j : Fin n, P.zeta j.castSucc = P.xi 0 - m := by
  unfold SkewCoframeRigidity.Coframe.rowSet
  rw [Finset.mem_image]
  have hrow : ∀ i : Fin n, rowPos (betaDiagramOf P.rotate) i = (P.rotate.xi i.succ).toNat := by
    intro i
    simp only [rowPos, betaDiagramOf]
    rw [Profile.zeta_last, sub_zero]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [hrow] at hi
    have h1 := P.rotate.xi_pos i.succ
    refine ⟨i.rev, ?_⟩
    have h2 : P.rotate.xi i.succ = P.xi 0 - P.zeta i.succ.rev := Profile.xi_rotate P i.succ
    rw [Fin.rev_succ] at h2
    omega
  · rintro ⟨j, hj⟩
    refine ⟨j.rev, Finset.mem_univ _, ?_⟩
    rw [hrow]
    have h2 : P.rotate.xi j.rev.succ = P.xi 0 - P.zeta j.rev.succ.rev := Profile.xi_rotate P _
    rw [Fin.rev_succ, Fin.rev_rev] at h2
    omega

end SkewRibbonRecognition.Comparison
