/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2ColsEq.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.Tied2Rows
import SkewRestorationClock.Operators.Tied2Corner
import SkewRestorationClock.Operators.Tied2ConjSrc

/-!
# The selected columns of the leading windows of two tied heads agree

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the literal flags, the same at sites `1` through `M`".

`tied_cols_eq`: for an internal head `s` and the terminal head `M`, when the leading components of the
two mate readings at the head `s` have nonzero corners and associate colors, and the source windows at
`s` and `M` have equal selections, the selected columns of the leading window of the mate at the head `s`
are those at the head `M`, in the plus reading and in the turned reading.  This is the pole argument
`tied_win_sel_eq_b` on the boards of `PF`, `PH` themselves; the terminal corners and the equality of the
terminal colors follow from the equal source blocks (`corner_ne_zero_terminal` and the pair of corners).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The columns of the leading windows of the heads `s` and `M` of the mate agree.** -/
theorem tied_cols_eq {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w d s : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hd0 : 0 < d) (hdw : d + 1 ≤ w) (hs1 : 1 ≤ s) (hsM : s < M)
    (hm : Prof.span PH = Prof.span PF)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1)
    (hws : s * p + (d + 1) ≤ Prof.span PF + 1) (hwM : M * p + (d + 1) ≤ Prof.span PF + 1)
    (hcs : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ≠ 0)
    (hcsm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0
      (Fin.last d) ≠ 0)
    (hA1 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = d)
      (hs' : Prof.span P' = d),
      blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) =
        hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) =
        hs' ▸ Prof.fullPaddedInverse P' → Associated P.schur P'.schur)
    (hsrcSel : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      winSel (s * p) d hws CF = winSel (M * p) d hwM CF ∧
        winSel (s * p) d hws IF = winSel (M * p) d hwM IF ∧
        winSel (s * p) d hws (CF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (CF.map Fin.revPerm.toEmbedding) ∧
        winSel (s * p) d hws (IF.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IF.map Fin.revPerm.toEmbedding))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (s * p) (by omega) hws CF IF ∧
      Incl d (s * p) (by omega) hws (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding)) :
    ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      winSel (s * p) d hws CH = winSel (M * p) d hwM CH ∧
        winSel (s * p) d hws (IH.map Fin.revPerm.toEmbedding) =
          winSel (M * p) d hwM (IH.map Fin.revPerm.toEmbedding) := by
  intro CH0 IH0 hH0
  have hsp : s * p + p ≤ M * p := by
    have := Nat.mul_le_mul_right p (show s + 1 ≤ M by omega)
    rwa [Nat.add_mul, one_mul] at this
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨e1, e2⟩ := padded_sel_unique hH0 hH
  rw [e1, e2]
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have wcs := winCuts_lead PF PH hS hm hp hspan hdw hs1 hsM.le h1 h2 hall
  have wcM := winCuts_lead PF PH hS hm hp hspan hdw (show 1 ≤ M by omega) le_rfl h1 h2 hall
  have wc0 := winCuts_init PF PH hS hm hspan hdw hall
  have wc00 : WinCuts PF PH hm (0 * p) (d + 1) := by simpa using wc0
  obtain ⟨hcM, hcMm⟩ := corner_ne_zero_terminal PF PH hS hm hd0 hws hwM wcs wcM wc00 hcs hcsm
    hsrcSel
  obtain ⟨n1, P1, hP1, hh1, hC1, hI1⟩ := window_profile_of_corner hd0 hws hH wcs.2.1 wcs.2.2.1 hcs
  obtain ⟨n1', P1', hP1', hh1', hC1', hI1'⟩ :=
    window_profile_of_corner hd0 hws hH' wcs.2.2.2.1 wcs.2.2.2.2 hcsm
  obtain ⟨n2, P2, hP2, hh2, hC2, hI2⟩ := window_profile_of_corner hd0 hwM hH wcM.2.1 wcM.2.2.1 hcM
  obtain ⟨n2', P2', hP2', hh2', hC2', hI2'⟩ :=
    window_profile_of_corner hd0 hwM hH' wcM.2.2.2.1 wcM.2.2.2.2 hcMm
  have hχ1 := chi_eq_of_associated P1 P1' hP1 hP1' hd0 (hA1 P1 P1' hP1 hP1' hh1 hh1')
  -- corners at `s` and `M`
  have c1 := corner_of_spanning hh1
  have c1' := corner_of_spanning hh1'
  have c2 := corner_of_spanning hh2
  have c2' := corner_of_spanning hh2'
  obtain ⟨pS, -⟩ := source_mate_corner_data_win p PF PH hS s hm wcs wc00 hd0 hws
  obtain ⟨pM, -⟩ := source_mate_corner_data_win p PF PH hS M hm wcM wc00 hd0 hwM
  obtain ⟨sC, sI, sCt, sIt⟩ := hsrcSel CF IF hF
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, -⟩ := id wcs
  obtain ⟨⟨cM, cM', cMa, cMa'⟩, -⟩ := id wcM
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id wc0
  have hbl : blk (Prof.properPaddedInverse PF) (s * p) (s * p) (d + 1) =
      blk (Prof.properPaddedInverse PF) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hF hws hwM cF cF' cM cM' sC sI
  have hblt : blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (d + 1) =
      blk (antiT (Prof.properPaddedInverse PF)) (M * p) (M * p) (d + 1) :=
    blk_eq_of_winSel hF' hws hwM cFa cFa' cMa cMa' sIt sCt
  have hcc : blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rw [c1, c1', hχ1]
  have eA : blk (Prof.properPaddedInverse PF) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (Prof.properPaddedInverse PF) (M * p) (M * p) (d + 1) 0 (Fin.last d) := by rw [hbl]
  have eB : blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
      blk (antiT (Prof.properPaddedInverse PF)) (M * p) (M * p) (d + 1) 0 (Fin.last d) := by
    rw [hblt]
  have hsc : blk (Prof.properPaddedInverse PF) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
        blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ∧
      blk (antiT (Prof.properPaddedInverse PF)) (s * p) (s * p) (d + 1) 0 (Fin.last d) =
        blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rcases pS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, by rw [h2, ← hcc]⟩
    · exact ⟨by rw [h1, ← hcc], h2⟩
  have hMc : blk (hm ▸ Prof.properPaddedInverse PH) (M * p) (M * p) (d + 1) 0 (Fin.last d) =
        blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (M * p) (M * p) (d + 1) 0 (Fin.last d) =
        blk (hm ▸ Prof.properPaddedInverse PH) (s * p) (s * p) (d + 1) 0 (Fin.last d) := by
    rcases pM with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [← h1, ← eA, hsc.1], by rw [← h2, ← eB, hsc.2]⟩
    · exact ⟨by rw [← h2, ← eB, hsc.2], by rw [← h1, ← eA, hsc.1]⟩
  have hχ2 : coeff d (valueV d (hP1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff d (valueV d (hP2 ▸ Prof.properPaddedInverse P2) jtSeries) := by
    have := hMc.1.symm
    rw [c1, c2] at this
    exact inv_injective this
  have hχ2' : coeff d (valueV d (hP1 ▸ Prof.properPaddedInverse P1) jtSeries) =
      coeff d (valueV d (hP2' ▸ Prof.properPaddedInverse P2') jtSeries) := by
    have := hMc.2.symm
    rw [c1, c2'] at this
    exact inv_injective this
  -- the source residue at the windows `s p` and `M p`
  obtain ⟨i1, i3⟩ := hsrcIncl CF IF hF
  have hZ1 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse PF) (s * p) d ι := fun c ι hι =>
    sourceResidueRow_of_first_b hd0 hws hF h0F hlF cF cF' f0' cFa cFa' f0a' i1 i3 ι c hι
      (fun j => first_row_sum_simplePole hd0 hws hF hF' h0F h0F' cF cF' f0' cFa cFa' f0a' ι c hι j)
  have hZ2 : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨d, hd0⟩ c q) →
      SourceResidueRowB (Prof.properPaddedInverse PF) (M * p) d ι := fun c ι hι =>
    sourceResidueRowB_congr ι hbl hblt (hZ1 c ι hι)
  have key := tied_win_sel_eq_b (a := s * p) (b := M * p) (w := d)
    (LF := Prof.properPaddedInverse PF) (LH := hm ▸ Prof.properPaddedInverse PH) hF hH h0F h0H
    hlF hlH hK P1 P1' P2 P2' hP1 hP1' hP2 hP2' hd0 wcs wcM wc0 hws hwM hC1 hI1 hC1' hI1' hC2 hI2
    hC2' hI2' hχ1 hχ2 hχ2' hZ1 hZ2
  obtain ⟨kc, kc'⟩ := key
  refine ⟨?_, ?_⟩
  · exact ((show winSel (s * p) d hws CH = insert 0 (Prof.selC P1 d) from hC1).trans
      (by rw [kc])).trans (show winSel (M * p) d hwM CH = insert 0 (Prof.selC P2 d) from hC2).symm
  · exact ((show winSel (s * p) d hws (IH.map Fin.revPerm.toEmbedding) =
        insert 0 (Prof.selC P1' d) from hC1').trans (by rw [kc'])).trans
      (show winSel (M * p) d hwM (IH.map Fin.revPerm.toEmbedding) =
        insert 0 (Prof.selC P2' d) from hC2').symm

end SkewRestorationClock.Operators
