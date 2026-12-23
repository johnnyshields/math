/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailLastComponent
import SkewRestorationBash.OrdinaryOneTailCalibration
import SkewRestorationBash.Exit.OneTailTerminalSpan
import SkewRestorationBash.Exit.StraightHeadBoardDet

/-!
# The last square component of an actual cap

A cap board has equally many rows and columns, since its two inverse equations make the raw
submatrix invertible.  Over the seats \(0,\ldots,w\) with true row \(w\) retained and column
\(w\) absent, its last square component starts at a column \(c\) with \(0<c<w\), and
\(d=w-c>0\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- The start \(c\) of the last square component of a cap board with true row \(w\) retained and
no column at \(w\): a column that is not a row, with \(0<c<w\) once the exterior column is
deleted, and the block \([c,w]\) square, with every longer-than-\(c\) block row-heavy. -/
theorem OrdinaryGapBoard.exists_last_component {w : ℕ}
    (B : OrdinaryGapBoard (rawBeforePole w)) (hw : Fin.last w ∈ B.rows)
    (hwT : Fin.last w ∉ B.cols) (h0 : (0 : Fin (w + 1)) ∉ B.cols) :
    ∃ c : Fin (w + 1), 0 < c.val ∧ c.val < w ∧ c ∈ B.cols ∧ c ∉ B.rows ∧
      LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) c.val = 0 ∧
      ∀ k, c.val < k → k ≤ w →
        0 < LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) k := by
  have hS : ∀ x ∈ B.rows.map Fin.valEmbedding, x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp i.isLt
  have hT : ∀ x ∈ B.cols.map Fin.valEmbedding, x ≤ w := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact Nat.lt_succ_iff.mp i.isLt
  obtain ⟨c, hcw, hcT, hcS, hb, hpos⟩ := LastComponent.exists_last_component
    (S := B.rows.map Fin.valEmbedding) (T := B.cols.map Fin.valEmbedding) (w := w)
    (by simpa using ⟨Fin.last w, hw, rfl⟩) (by
      simp only [Finset.mem_map, Fin.valEmbedding_apply]
      rintro ⟨i, hi, he⟩
      exact hwT (by
        have : i = Fin.last w := Fin.ext he
        exact this ▸ hi)) hS hT
    (by simpa using B.card_rows_eq_card_cols)
  obtain ⟨c', hc', hcc⟩ := Finset.mem_map.mp hcT
  have hcv : c'.val = c := hcc
  subst hcv
  refine ⟨c', ?_, hcw, hc', fun h => hcS (Finset.mem_map_of_mem _ h), hb, hpos⟩
  exact Nat.pos_of_ne_zero fun h => h0 (by
    have : c' = 0 := Fin.ext h
    exact this ▸ hc')


/-- The actual cap of a diagram whose lower rows include a row at \(w\) other than the top one,
and whose columns include none at \(w\), has its last square component starting at a column
\(c\) with \(0<c<w\). -/
theorem OneTailActualCap.exists_last_component {D : Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (hrow : ∃ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ = w)
    (hcol : ∀ j : Fin (cellProfile D).1, (cellProfile D).2.zeta j.castSucc ≠ w) :
    ∃ c : Fin (w + 1), 0 < c.val ∧ c.val < w ∧ c ∈ A.physicalBoard.cols ∧
      c ∉ A.physicalBoard.rows ∧
      LastComponent.bal (A.physicalBoard.rows.map Fin.valEmbedding)
        (A.physicalBoard.cols.map Fin.valEmbedding) c.val = 0 ∧
      ∀ k, c.val < k → k ≤ w →
        0 < LastComponent.bal (A.physicalBoard.rows.map Fin.valEmbedding)
          (A.physicalBoard.cols.map Fin.valEmbedding) k := by
  have hz : (cellProfile D).2.zeta (Fin.last _) = 0 := (cellProfile D).2.zeta_last
  refine OrdinaryGapBoard.exists_last_component A.physicalBoard ?_ ?_ A.no_zero
  · obtain ⟨i, hi⟩ := hrow
    have hpos : rowPos (profileBetaDiagram (cellProfile D).2) i = w := by
      change ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _)).toNat = w
      rw [hz, hi]; simp
    have hlt : rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1 := by omega
    let e := A.rowEquiv ⟨i, hlt⟩
    have he : e.val.val = w := (A.row_position ⟨i, hlt⟩).trans hpos
    have : e.val = Fin.last w := Fin.ext he
    change Fin.last w ∈ A.rows
    exact this ▸ e.property
  · intro h
    change Fin.last w ∈ A.cols at h
    let j := A.colEquiv.symm ⟨Fin.last w, h⟩
    have e := A.col_position j
    rw [A.colEquiv.apply_symm_apply] at e
    have h1 : colPos (profileBetaDiagram (cellProfile D).2) j.val = w := e.symm
    apply hcol j.val
    change ((cellProfile D).2.zeta j.val.castSucc - (cellProfile D).2.zeta (Fin.last _)).toNat = w
      at h1
    rw [hz] at h1
    have := (cellProfile D).2.zeta_nonneg j.val.castSucc
    omega


/-- The cap of a connected mark that omits a row \(s<w\) and the exterior column keeps the top
row \(w\) and has no column at \(w\), so its last square component starts at a column \(c\)
with \(0<c<w\). -/
theorem OneTailClosedFlags.OmitsRow.exists_last_component {W : Diagram} {w : ℕ}
    (hW : IsConnectedSkew W) (hspan : span W = w) {I : OneTailClosedFlags W w}
    {B : OrdinaryGapBoard (rawBeforePole w)} {s : Fin (w + 1)} (h : I.OmitsRow B s)
    (hs : s.val < w) :
    ∃ c : Fin (w + 1), 0 < c.val ∧ c.val < w ∧ c ∈ B.cols ∧ c ∉ B.rows ∧
      LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) c.val = 0 ∧
      ∀ k, c.val < k → k ≤ w →
        0 < LastComponent.bal (B.rows.map Fin.valEmbedding) (B.cols.map Fin.valEmbedding) k := by
  have htop : (w : ℤ) = (cellProfile W).2.xi 0 := by
    rw [← hspan]; exact SkewRibbonPeriod.span_eq_xi_zero hW
  refine OrdinaryGapBoard.exists_last_component B ?_ ?_ h.no_zero
  · have hmem : (w : ℤ) ∈ betaX W := by
      rw [htop]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    rw [← I.row_labels] at hmem
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hmem
    have hil : i = Fin.last w := Fin.ext (by have := Int.ofNat_inj.mp he; exact this)
    rw [h.2.1]
    refine Finset.mem_erase.mpr ⟨?_, hil ▸ hi⟩
    intro e
    have : s.val = w := by rw [← e]; rfl
    omega
  · intro hc
    rw [h.2.2] at hc
    have := I.col_lt_span htop (Finset.mem_erase.mp hc).2
    simp at this

end SkewRestorationBash
