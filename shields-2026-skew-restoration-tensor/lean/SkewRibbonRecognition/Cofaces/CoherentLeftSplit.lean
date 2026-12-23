-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoherentLeftSplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoherentLeftSplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoherentLeftSplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoherentLeftCut

/-!
# The left coframe at a row above `a` lies in the letter field below `N - a`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`, `ph:coface-data`: if the
proper rows and the proper columns of a profile have the same number of entries above `a`, the
rotated profile has a closed cut after the entries at most `a`, so the left coframe coordinate
`C_{N - x}` at a row `x > a` lies in `ℚ(h_0, …, h_{N-a-1})`.  Together with
`cofaceCcoh_not_mem_letterField` this puts it strictly between `ℚ(h_0, …, h_{L-1})`, `L ≤ N - x`,
and `ℚ(h_0, …, h_{N-a-1})`.

* `properRows_rotate`, `cofaceCcoh_mem_of_split`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap
open scoped Matrix

theorem properRows_rotate {n : ℕ} (P : Profile n) (i : Fin n) :
    properRows P.rotate i = P.xi 0 - properCols P i.rev := by
  simp only [properCols, properRows, Profile.xi_rotate, Fin.rev_succ]

/-- **The left coframe at a row above `a` lies below the head `N - a`.** -/
theorem cofaceCcoh_mem_of_split {c m : ℕ} (P : Profile (c + (m + 1))) (a : ℤ)
    (hr : ∀ i : Fin (c + (m + 1)), i.val < m + 1 ↔ a < properRows P i)
    (hc : ∀ i : Fin (c + (m + 1)), i.val < m + 1 ↔ a < properCols P i)
    (jj : Fin (c + (m + 1))) (hjj : jj.val < m + 1) {L : ℕ} (hL : P.xi 0 - a ≤ (L : ℤ)) :
    cofaceCcoh P jj.rev ∈ letterField L := by
  have hk : jj.rev = Fin.natAdd c ⟨m - jj.val, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_natAdd]; omega)
  have hcut : ∀ (i : Fin (m + 1)) (j : Fin c),
      properRows P.rotate (Fin.natAdd c i) < properCols P.rotate (Fin.castAdd (m + 1) j) := by
    intro i j
    rw [properRows_rotate, properCols_rotate]
    have h1 := (hc (Fin.natAdd c i).rev).mp (by simp [Fin.val_rev]; omega)
    have h2 : ¬ (a < properRows P (Fin.castAdd (m + 1) j).rev) := fun h =>
      absurd ((hr _).mpr h) (by simp [Fin.val_rev]; omega)
    omega
  have hm : (Fin.natAdd c (0 : Fin (m + 1)) : Fin (c + (m + 1))) = ⟨c, by omega⟩ := rfl
  have ha : properRows P.rotate (Fin.natAdd c 0) ≤ ((P.xi 0 - a - 1).toNat : ℤ) := by
    rw [properRows_rotate]
    have h1 := (hc (Fin.natAdd c (0 : Fin (m + 1))).rev).mp (by simp [Fin.val_rev]; omega)
    omega
  have key := cofaceGcoh_mem_cut P.rotate ⟨m - jj.val, by omega⟩ _ hcut
    (by exact_mod_cast ha)
  have hN : a < P.xi 0 :=
    lt_trans ((hr jj).mp hjj) (P.xi_strictAnti (Fin.succ_pos jj))
  refine letterField_mono ?_ (by rw [hk]; exact key)
  omega

/-- The same, with the split given by a count `q` instead of a decomposition of the length. -/
theorem cofaceCcoh_mem_of_count {n : ℕ} (P : Profile n) (a : ℤ) (q : ℕ)
    (hr : ∀ i : Fin n, i.val < q ↔ a < properRows P i)
    (hc : ∀ i : Fin n, i.val < q ↔ a < properCols P i)
    (jj : Fin n) (hjj : a < properRows P jj) {L : ℕ} (hL : P.xi 0 - a ≤ (L : ℤ)) :
    cofaceCcoh P jj.rev ∈ letterField L := by
  have hr' : ∀ i : Fin n, i.val < min q n ↔ a < properRows P i := fun i => by
    rw [← hr i]; have := i.isLt; omega
  have hc' : ∀ i : Fin n, i.val < min q n ↔ a < properCols P i := fun i => by
    rw [← hc i]; have := i.isLt; omega
  clear hr hc
  obtain ⟨c, hcq⟩ : ∃ c, n = c + min q n := ⟨n - min q n, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, min q n = m + 1 := ⟨min q n - 1, by have := (hr' jj).mpr hjj; omega⟩
  rw [hm] at hcq hr' hc'
  subst hcq
  exact cofaceCcoh_mem_of_split P a hr' hc' jj ((hr' jj).mpr hjj) hL

end SkewRibbonRecognition
