/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SelectionsOfWords.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.PairCellPaired
import SkewRestorationClock.Compensation.Comp2FlagLayout

/-!
# The window selections of the mate and of the cell from the words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: the first and the last `p`-diagonal windows of the mate are those of `K`) and
«Admitting a mark on a single copy» (l. 586): `selections_of_words` turns the word identifications
`hini`, `hterm` (`wordX`, `wordY` of the mate from `0` and from `b` equal those of `K` from `0` and from
`p`) into the four selection equivalences of `paired_cell_of_windows`: the proper columns and rows of the
transported board of the mate and of the board of `K` agree on the first `w + 1` positions in the
plus reading and, turned, on the last `w + 1` positions.

`paired_cell_of_words` is `paired_cell_of_incl` with these four hypotheses replaced by the words.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- **The four selection equivalences from the words** (`hini`, `hterm`). -/
theorem selections_of_words {n n' k : ℕ} (PF : Profile n) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) {w b p : ℕ} (hwp : w < p) (hpb : p ≤ b)
    (hbm : b + w = Prof.span PF) (hps : p + w = Prof.span K)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (hini : ∀ j, j ≤ w → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ j, j ≤ w → wordX PH.cells (b + j) = wordX K.cells (p + j) ∧
      wordY PH.cells (b + j) = wordY K.cells (p + j)) :
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ CH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properCol K)) ∧
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ IH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properRow K)) ∧
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properRow K)).map Fin.revPerm.toEmbedding) ∧
    (∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properCol K)).map Fin.revPerm.toEmbedding) := by
  have hsH : Prof.span PH = b + w := by rw [hm]; omega
  have hsK : Prof.span K = p + w := hps.symm
  have colE : ∀ {a a' : ℕ} (Q : Profile a) (Q' : Profile a') (k k' : ℕ), k ≤ Prof.span Q →
      k' ≤ Prof.span Q' → wordY Q.cells k = wordY Q'.cells k' → (k = 0 ↔ k' = 0) →
      (k ∈ profCols Q ↔ k' ∈ profCols Q') := by
    intro a a' Q Q' k k' hk hk' h h0
    rw [← col_iff_flags Q hk, ← col_iff_flags Q' hk', h]
    exact and_congr Iff.rfl (not_congr h0)
  have rowE : ∀ {a a' : ℕ} (Q : Profile a) (Q' : Profile a') (k k' : ℕ), k ≤ Prof.span Q →
      k' ≤ Prof.span Q' → wordX Q.cells k = wordX Q'.cells k' →
      (k = Prof.span Q ↔ k' = Prof.span Q') → (k ∈ profRows Q ↔ k' ∈ profRows Q') := by
    intro a a' Q Q' k k' hk hk' h h0
    rw [← row_iff_flags Q hk, ← row_iff_flags Q' hk', h]
    exact and_congr Iff.rfl (not_congr h0)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [(cast_sel_iff PF PH hm hH _).1, mem_imgCol]
    exact colE PH K x x (by omega) (by omega) (hini x (by omega)).2 Iff.rfl
  · rw [(cast_sel_iff PF PH hm hH _).2, mem_imgRow]
    refine rowE PH K x x (by omega) (by omega) (hini x (by omega)).1 ?_
    constructor <;> intro h <;> omega
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_symm,
      (cast_sel_iff PF PH hm hH _).2, mem_imgRow]
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
    have e1 : Prof.span PF + 1 - (x + 1) = b + (w - x) := by omega
    have e2 : Prof.span K + 1 - (x + 1) = p + (w - x) := by omega
    rw [e1, e2]
    refine rowE PH K _ _ (by omega) (by omega) (hterm (w - x) (by omega)).1 ?_
    constructor <;> intro h <;> omega
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_symm,
      (cast_sel_iff PF PH hm hH _).1, mem_imgCol]
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
    have e1 : Prof.span PF + 1 - (x + 1) = b + (w - x) := by omega
    have e2 : Prof.span K + 1 - (x + 1) = p + (w - x) := by omega
    rw [e1, e2]
    refine colE PH K _ _ (by omega) (by omega) (hterm (w - x) (by omega)).2 ?_
    constructor <;> intro h <;> omega

/-- **The paired end equality of the heads of `K` from the words** (tex l. 586-589):
`paired_cell_of_incl` with the four selection equivalences derived from the word identifications
`hini`, `hterm` of the first and the last window of the mate (`lem:windows`). -/
theorem paired_cell_of_words {n n' k : ℕ} (PF : Profile n) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {w b p a a' : ℕ} (hwp : w < p) (hpb : p ≤ b) (hbm : b + w = Prof.span PF)
    (hps : p + w = Prof.span K) (hmwa : a + (w + 1) + a' = Prof.span PF + 1) (hba : b = a + a')
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (cM : IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1))
    (cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1))
    (hini : ∀ j, j ≤ w → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ j, j ≤ w → wordX PH.cells (b + j) = wordX K.cells (p + j) ∧
      wordY PH.cells (b + j) = wordY K.cells (p + j))
    (hW : ∀ i, i ≤ w → coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
    (s0 : IsCut (Prof.properPaddedInverse PF) (w + 1)) (s1 : IsCut (Prof.properPaddedInverse PF) a)
    (s2 : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (t0 : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (t1 : IsCut (antiT (Prof.properPaddedInverse PF)) a')
    (t2 : IsCut (antiT (Prof.properPaddedInverse PF)) (a' + (w + 1)))
    (hIp : Incl w a (by omega) (by omega) (Finset.univ.image (Prof.properCol PF))
      (Finset.univ.image (Prof.properRow PF)))
    (hIm : Incl w a' (by omega) (by omega)
      ((Finset.univ.image (Prof.properRow PF)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol PF)).map Fin.revPerm.toEmbedding)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  obtain ⟨hCF, hIF, hCT, hIT⟩ := selections_of_words PF PH K hm hwp hpb hbm hps hH hlastH hini hterm
  exact paired_cell_of_incl PF PH K hm hS hw0 hbm hps hmwa hba hH h0H hlastH c1 c2 cM cMT hCF hIF
    hCT hIT hW s0 s1 s2 t0 t1 t2 hIp hIm

end SkewRestorationClock.Cell
