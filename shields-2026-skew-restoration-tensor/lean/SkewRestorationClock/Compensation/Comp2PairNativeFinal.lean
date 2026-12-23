/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNativeFinal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairProfile
import SkewRestorationClock.Compensation.Comp2InclDiff
import SkewRestorationClock.Operators.SourceResidue

/-!
# `lem:native-pair`: a doubly free pair with a spanning member, source side native

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "A doubly free pair with a spanning member is native in both readings."  The
proof compares the paired sum of the mate with the native sum of the source: the source heads lie
between the caps (the four inclusions of `lem:include` at the window `a` and its reflection `a'`),
so each has the native residue of `-K`; the paired sum then gives the native residue of the
spanning mate head, and the flags and padded inverse of that head are those of a neutral choice.

* `kHead`: the matrix `-K = -(M_{1/U} L M_{1/U'})` in the two-sided normalization.
* `window_diff_of_incl`: `Incl` between a window and the first window gives
  `L_a = L_0 + U ⊗ g` for the gauge column `U`.
* `headResidueNative_of_boards`: a head with `L_a = L_0 + U ⊗ g` and the turned analogue against the
  other board's first window has the native residue.
* `native_pair_spanning`: the assembly for the proper boards of a source profile and a Schur-equal
  mate profile.  Named inputs: the four source inclusions (`lem:include` for the source), the
  free-pair cuts, the pole classification of the three other heads (`SpanOrOmit`), the cap-table
  identification of the mate boards, and, when both mate readings have a pole at one root, the
  equality of the products of their series (`hprod`).

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

/-- **`-K` of a head** in the two-sided normalization: `-(M_{1/U} L M_{1/U'})`, written as the
two-sided matrix times `M_{1/U} M_{1/U'}`. -/
noncomputable def kHead (w : ℕ) (U U' : PhysicalCoframeField⟦X⟧)
    (L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField :=
  -(twoSided w U L * (mulMat w U⁻¹ * mulMat w U'⁻¹))

/-- **A head that spans or omits a corner seat**, in the window `[a, a + w]` of a board. -/
def SpanOrOmit {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField) (C I : Finset (Fin (m + 1))) :
    Prop :=
  blk L a a (w + 1) 0 (Fin.last w) ≠ 0 ∨ (0 : Fin (w + 1)) ∉ winSel a w hw C ∨
    Fin.last w ∉ winSel a w hw I

section Helpers

/-- **The turned board of a board with order data.** -/
noncomputable def BoardPair.turn {m : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField} (B : BoardPair m L) :
    BoardPair m (antiT L) where
  C := B.I.map Fin.revPerm.toEmbedding
  I := B.C.map Fin.revPerm.toEmbedding
  e := turnPair B.e
  hL := (board_antiT B.hL B.h0 B.hlast).1
  h0 := (board_antiT B.hL B.h0 B.hlast).2.1
  hlast := (board_antiT B.hL B.h0 B.hlast).2.2
  he := turnPair_mono B.e B.he
  hweak := turnPair_weak B.e B.hweak

/-- **`Incl` between a window and the first window gives the gauge-column difference.** -/
theorem window_diff_of_incl {M w a : ℕ}
    {L : Matrix (Fin (M + 1)) (Fin (M + 1)) PhysicalCoframeField} {C I : Finset (Fin (M + 1))}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ M + 1) (hwin : a + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L a) (hcb : IsCut L (a + (w + 1))) (hinc : Incl w a hw0 hwin C I) :
    ∃ g : Fin (w + 1) → PhysicalCoframeField,
      blk L a a (w + 1) =
        blk L 0 0 (w + 1) + Matrix.vecMulVec (coeffVec w (unitU M L jtSeries)) g := by
  have hb0 := isPaddedInverse_blk hL hw0 (isCut_zero L) (by rwa [zero_add])
  have hbj := isPaddedInverse_blk hL hwin hca hcb
  change IsPaddedInverse (mulMat w jtSeries) (blk L 0 0 (w + 1)) (winSel 0 w hw0 C)
    (winSel 0 w hw0 I) at hb0
  change IsPaddedInverse (mulMat w jtSeries) (blk L a a (w + 1)) (winSel a w hwin C)
    (winSel a w hwin I) at hbj
  have hz : (0 : Fin (w + 1)) ∉ winSel 0 w hw0 C := by
    unfold winSel
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    apply h0
    have : winEmb 0 w hw0 0 = (0 : Fin (M + 1)) := Fin.ext (by simp [winEmb])
    rwa [this] at h
  have hdiff := padded_diff_of_incl hb0 hbj 0 hz hinc.1 hinc.2
  refine ⟨blk L a a (w + 1) 0, ?_⟩
  rw [coeffVec_unitU_first_window hw0 hc1]
  exact hdiff

/-- **The first window of a board is a padded inverse with column `0` unselected.** -/
theorem first_window_data {m w : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    (B : BoardPair m L) (hw0 : 0 + (w + 1) ≤ m + 1) (hc1 : IsCut L (w + 1)) :
    IsPaddedInverse (mulMat w jtSeries) (blk L 0 0 (w + 1)) (winSel 0 w hw0 B.C)
      (winSel 0 w hw0 B.I) ∧ (0 : Fin (w + 1)) ∉ winSel 0 w hw0 B.C := by
  refine ⟨isPaddedInverse_blk B.hL hw0 (isCut_zero L) (by rwa [zero_add]), ?_⟩
  unfold winSel
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro h
  apply B.h0
  have : winEmb 0 w hw0 0 = (0 : Fin (m + 1)) := Fin.ext (by simp [winEmb])
  rwa [this] at h

/-- **A head with the two inclusions has the native residue**, for the window of a board and the
first window of the other board. -/
theorem headResidueNative_of_boards {m m' w a : ℕ} (hw : 0 < w)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    (B : BoardPair m L) (B' : BoardPair m' L')
    (hwin : a + (w + 1) ≤ m + 1) (hw0 : 0 + (w + 1) ≤ m + 1) (hw0' : 0 + (w + 1) ≤ m' + 1)
    (hc0 : IsCut L (w + 1)) (hca : IsCut L a) (hcb : IsCut L (a + (w + 1)))
    (hc0' : IsCut L' (w + 1))
    (hfirst : ∃ g : Fin (w + 1) → PhysicalCoframeField,
      blk L a a (w + 1) = blk L 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU m L jtSeries)) g)
    (hlast : ∃ g' : Fin (w + 1) → PhysicalCoframeField,
      antiT (blk L a a (w + 1)) = blk L' 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU m' L' jtSeries)) g') :
    HeadResidueNative w
      (kHead w (unitU m L jtSeries) (unitU m' L' jtSeries) (blk L a a (w + 1))) := by
  obtain ⟨g, hg⟩ := hfirst
  obtain ⟨g', hg'⟩ := hlast
  obtain ⟨hA, hzA⟩ := first_window_data B hw0 hc0
  obtain ⟨hA', hzA'⟩ := first_window_data B' hw0' hc0'
  exact headResidueNative_of_inclusions hw (isPaddedInverse_blk B.hL hwin hca hcb) B.hL B.h0
    (by omega) hc0 B'.hL B'.h0 (by omega) hc0' hA hzA hA' hzA' g g' hg hg'

/-- A cut of the turned board is a cut of the board at the reflected boundary. -/
theorem isCut_of_antiT {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField)
    {d d' : ℕ} (hd : d ≤ m + 1) (hdd : d' = m + 1 - d) (h : IsCut (antiT L) d) : IsCut L d' := by
  subst hdd
  have := SkewRestorationClock.Ribbon.isCut_antiT_of (antiT L) (d := m + 1 - d) (by omega)
    (by rwa [show m + 1 - (m + 1 - d) = d by omega])
  rwa [antiT_antiT] at this

/-- A cut of the board is a cut of the turned board at the reflected boundary. -/
theorem isCut_antiT_of' {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField)
    {d d' : ℕ} (hd : d ≤ m + 1) (hdd : d' = m + 1 - d) (h : IsCut L d) : IsCut (antiT L) d' := by
  subst hdd
  exact SkewRestorationClock.Ribbon.isCut_antiT_of L (by omega)
    (by rwa [show m + 1 - (m + 1 - d) = d by omega])

end Helpers

section Assembly

/-- **`lem:native-pair`, first sentence, for the spanning member: the native flags of the mate head.**

The source profile `PF` and the Schur-equal mate profile `PH` have the proper padded inverses as
boards.  The window `[a, a + w]` and its reflection `[a', a' + w]` are cut in both readings of both
boards.  Inputs (the paper's prior results):

* the four inclusions `hIp`, `hIp'`, `hIm`, `hIm'` of `lem:include` for the source heads;
* the classification of the other three heads as spanning or omitting a corner seat (`hspF1`,
  `hspF2`, `hspH2`);
* `hprod`: two readings of the mate with a pole at one root have equal products of their series;
* the cap-table identification of the first windows of the mate boards.

With the mate head of the plain reading spanning (`hcorner`), its flags are those of a neutral
choice and its padded inverse, hence every gauged head, is that of any padded inverse with those
flags. -/
theorem native_pair_spanning {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {a a' w : ℕ} (hw : 0 < w) (ha : a + (w + 1) + a' = Prof.span PF + 1)
    (cF : IsCut (Prof.properPaddedInverse PF) a)
    (cF' : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cFa : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cFa' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (c0a : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (c0H : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (c0Ha : IsCut (antiT (Prof.properPaddedInverse PH)) (w + 1))
    (hIp : Incl w a (by omega) (by omega) (properBoardPair PF).C (properBoardPair PF).I)
    (hIp' : Incl w a' (by omega) (by omega) (properBoardPair PF).C (properBoardPair PF).I)
    (hIm : Incl w a (by omega) (by omega) (properBoardPair PF).turn.C (properBoardPair PF).turn.I)
    (hIm' : Incl w a' (by omega) (by omega) (properBoardPair PF).turn.C
      (properBoardPair PF).turn.I)
    (hspF1 : SpanOrOmit (by omega : a + (w + 1) ≤ Prof.span PF + 1) (Prof.properPaddedInverse PF)
      (properBoardPair PF).C (properBoardPair PF).I)
    (hspF2 : SpanOrOmit (by omega : a + (w + 1) ≤ Prof.span PF + 1)
      (antiT (Prof.properPaddedInverse PF)) (properBoardPair PF).turn.C
      (properBoardPair PF).turn.I)
    (hspH2 : SpanOrOmit (by omega : a + (w + 1) ≤ Prof.span PH + 1)
      (antiT (Prof.properPaddedInverse PH)) (properBoardPair PH).turn.C
      (properBoardPair PH).turn.I)
    (hcorner : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0)
    (hprod : ∀ (α : markedCapLowerField w) (u₁ v₁ u₂ v₂ : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u₁ = 1 → PowerSeries.constantCoeff v₁ = 1 →
      PowerSeries.constantCoeff u₂ = 1 → PowerSeries.constantCoeff v₂ = 1 →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (blk (Prof.properPaddedInverse PH) a a (w + 1))) (-coframeTensor w u₁ v₁) →
      HasClearedLiveMatrix (markedCapRawEval w) α
        (kHead w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1))) (-coframeTensor w u₂ v₂) →
      PowerSeries.trunc (w + 1) (u₁ * v₁) = PowerSeries.trunc (w + 1) (u₂ * v₂))
    {CA IA CJ IJ : Finset (Fin (w + 1))}
    (hCA : ∀ k : Fin (w + 1), k ∈ CA ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).C)
    (hIA : ∀ k : Fin (w + 1), k ∈ IA ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).I)
    (hCJ : ∀ k : Fin (w + 1), k ∈ CJ ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.C)
    (hIJ : ∀ k : Fin (w + 1), k ∈ IJ ↔
      (⟨k, by omega⟩ : Fin (Prof.span PH + 1)) ∈ (properBoardPair PH).turn.I)
    {cs : SkewGluing.AttachCase} {s t : ℕ} {R Cb : Finset ℕ} (hbase : IsBase cs s t R Cb)
    (hbal : R.card = Cb.card)
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R Cb 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val))) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      ((winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1) (properBoardPair PH).I).image
          Fin.val,
        (winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1) (properBoardPair PH).C).image
          Fin.val) = slotHead cs s t R Cb e e ∧
      ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
        In.image Fin.val = (slotHead cs s t R Cb e e).1 →
        Cn.image Fin.val = (slotHead cs s t R Cb e e).2 →
        blk (Prof.properPaddedInverse PH) a a (w + 1) = Ln ∧ ∀ g : PhysicalCoframeField⟦X⟧,
          gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
            gaugedHead jtSeries g Ln := by
  classical
  have hwF : a + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwF' : a' + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hw1F : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hw1H' : w + 1 ≤ Prof.span PH + 1 := by omega
  have hw1F' : w + 1 ≤ Prof.span PF + 1 := by omega
  -- the cuts at the reflected windows
  have cLa' : IsCut (Prof.properPaddedInverse PF) a' :=
    isCut_of_antiT _ (by omega) (by omega) cFa'
  have cLa'' : IsCut (Prof.properPaddedInverse PF) (a' + (w + 1)) :=
    isCut_of_antiT _ (by omega) (by omega) cFa
  have cTa' : IsCut (antiT (Prof.properPaddedInverse PF)) a' :=
    isCut_antiT_of' _ (by omega) (by omega) cF'
  have cTa'' : IsCut (antiT (Prof.properPaddedInverse PF)) (a' + (w + 1)) :=
    isCut_antiT_of' _ (by omega) (by omega) cF
  -- the gauge-column differences of the source heads
  obtain ⟨g1, hg1⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF
    c0 cF cF' hIp
  obtain ⟨g4, hg4⟩ := window_diff_of_incl (properBoardPair PF).hL (properBoardPair PF).h0 hw1F hwF'
    c0 cLa' cLa'' hIp'
  obtain ⟨g3, hg3⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF c0a cFa cFa' hIm
  obtain ⟨g2, hg2⟩ := window_diff_of_incl (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F hwF' c0a cTa' cTa'' hIm'
  have hb1 := blk_antiT (Prof.properPaddedInverse PF) (ℓ := w + 1) ha
  have hb2 := blk_antiT (antiT (Prof.properPaddedInverse PF)) (ℓ := w + 1) ha
  rw [antiT_antiT] at hb2
  -- the native residues of the two source heads
  have hN₁ := headResidueNative_of_boards (a := a) hw (properBoardPair PF) (properBoardPair PF).turn
    hwF hw1F hw1F c0 cF cF' c0a ⟨g1, hg1⟩ ⟨g2, by rw [← hb1]; exact hg2⟩
  have hN₂ := headResidueNative_of_boards (a := a) hw (properBoardPair PF).turn (properBoardPair PF)
    hwF hw1F hw1F c0a cFa cFa' c0 ⟨g3, hg3⟩ ⟨g4, by rw [← hb2]; exact hg4⟩
  -- the pole structure of the four heads
  have hLF1 := isPaddedInverse_blk (properBoardPair PF).hL hwF cF cF'
  have hLF2 := isPaddedInverse_blk (properBoardPair PF).turn.hL hwF cFa cFa'
  have hLH1 := isPaddedInverse_blk (properBoardPair PH).hL hwH cH cH'
  have hLH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwH cHa cHa'
  have hf₁ := pole_dichotomy_K hw hLF1 hspF1 (properBoardPair PF).hL (properBoardPair PF).h0 hw1F'
    c0 (properBoardPair PF).turn.hL (properBoardPair PF).turn.h0 hw1F' c0a
  have hf₂ := pole_dichotomy_K hw hLF2 hspF2 (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F' c0a (properBoardPair PF).hL (properBoardPair PF).h0 hw1F' c0
  have h₁ := unitPole_K hw hLH1 hcorner (properBoardPair PH).hL (properBoardPair PH).h0 hw1H' c0H
    (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hw1H' c0Ha
  have h₂ := pole_dichotomy_K hw hLH2 hspH2 (properBoardPair PH).turn.hL
    (properBoardPair PH).turn.h0 hw1H' c0Ha (properBoardPair PH).hL (properBoardPair PH).h0 hw1H' c0H
  have hsum := K_sum_of_profiles PF PH hm hS hw0 hwF cF cF' cFa cFa' cH cH' cHa cHa'
  have hK := headResidueNative_of_native_sum hw hsum h₁ h₂ hf₁ hf₂ hN₁ hN₂ hprod
  exact spanning_head_native hw hLH1 hcorner (properBoardPair PH).hL (properBoardPair PH).h0 hw1H'
    c0H (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hw1H' c0Ha hK hCA hIA hCJ hIJ
    hbase hbal hI hT

end Assembly

section Omit

/-- **The product condition is vacuous when the other reading omits a corner seat.**  A head whose
window flags omit column `0` or row `w` has no pole, so it cannot have a residue tensor at the
root of the spanning reading. -/
theorem hprod_of_omit {w : ℕ} (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    {m' : ℕ} {Lb' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) PhysicalCoframeField}
    {C' I' : Finset (Fin (m' + 1))} (hLb' : IsPaddedInverse (mulMat m' jtSeries) Lb' C' I')
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hwm' : w + 1 ≤ m' + 1) (hcut' : IsCut Lb' (w + 1))
    (α : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w))
    (hu : PowerSeries.constantCoeff u = 1) (hv : PowerSeries.constantCoeff v = 1)
    (h : HasClearedLiveMatrix (markedCapRawEval w) α
      (kHead w (unitU m Lb jtSeries) (unitU m' Lb' jtSeries) Lwin) (-coframeTensor w u v)) :
    False := by
  have h0 := nonspanning_K_residue_zero hw hL hfl hLb h0 hwm hcut hLb' h0' hwm' hcut' α
  have := cleared_live_matrix_unique (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α h h0
  exact coframeTensor_ne_zero hu hv (neg_eq_zero.mp this)

end Omit

end SkewRestorationClock.Compensation
