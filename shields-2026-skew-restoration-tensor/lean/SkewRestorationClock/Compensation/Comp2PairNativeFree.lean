/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairNativeFree.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairNativeFinal
import SkewRestorationClock.Compensation.Comp2PairZeroCorner
import SkewRestorationClock.Compensation.Comp2PairBoth

/-!
# `lem:native-pair`: the spanning member case with no pole classification input

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, first sentence).  `native_pair_spanning_free` is `native_pair_spanning` without
the pole classification inputs `SpanOrOmit` of the other three heads: a head with zero corner has
no pole whether or not its flags omit a corner seat (`pole_dichotomy_K'`).
`native_pair_both_free` adds the companion step (`native_pair_companion`).

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

/-- **`lem:native-pair`, first sentence for the spanning member, with no pole classification
input.**  As `native_pair_spanning`, without `hspF1`, `hspF2`, `hspH2`. -/
theorem native_pair_spanning_free {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
  have hf₁ := pole_dichotomy_K' hw hLF1 (properBoardPair PF).hL (properBoardPair PF).h0 hw1F'
    c0 (properBoardPair PF).turn.hL (properBoardPair PF).turn.h0 hw1F' c0a
  have hf₂ := pole_dichotomy_K' hw hLF2 (properBoardPair PF).turn.hL
    (properBoardPair PF).turn.h0 hw1F' c0a (properBoardPair PF).hL (properBoardPair PF).h0 hw1F' c0
  have h₁ := unitPole_K hw hLH1 hcorner (properBoardPair PH).hL (properBoardPair PH).h0 hw1H' c0H
    (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hw1H' c0Ha
  have h₂ := pole_dichotomy_K' hw hLH2 (properBoardPair PH).turn.hL
    (properBoardPair PH).turn.h0 hw1H' c0Ha (properBoardPair PH).hL (properBoardPair PH).h0 hw1H' c0H
  have hsum := K_sum_of_profiles PF PH hm hS hw0 hwF cF cF' cFa cFa' cH cH' cHa cHa'
  have hK := headResidueNative_of_native_sum hw hsum h₁ h₂ hf₁ hf₂ hN₁ hN₂ hprod
  exact spanning_head_native hw hLH1 hcorner (properBoardPair PH).hL (properBoardPair PH).h0 hw1H'
    c0H (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hw1H' c0Ha hK hCA hIA hCJ hIJ
    hbase hbal hI hT


/-- **`lem:native-pair`, first sentence for a spanning member, both readings.**  The head of the
plain reading of the mate is spanning (`hcorner`); then it is native (`native_pair_spanning_free`) and
so is the head of the turned reading at the same window (`native_pair_companion`).  Inputs: those
of `native_pair_spanning_free`, the equality of the first window blocks of the source and the mate in
both readings (`hF0`, `hF0t`), and padded inverses with the flags of the two neutral choices. -/
theorem native_pair_both_free {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
    (hF0 : blk (Prof.properPaddedInverse PF) 0 0 (w + 1) =
      blk (Prof.properPaddedInverse PH) 0 0 (w + 1))
    (hF0t : blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) =
      blk (antiT (Prof.properPaddedInverse PH)) 0 0 (w + 1))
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
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val)))
    (hZ0 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb 0 0)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb 1 1) :
    (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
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
            gaugedHead jtSeries g Ln) ∧
    ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
      ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
        (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t R Cb e' e' →
        blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = antiT Zn ∧
          ∀ g : PhysicalCoframeField⟦X⟧,
            gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
              gaugedHead jtSeries g (antiT Zn) := by
  obtain ⟨e, he, hfl, hnat⟩ := native_pair_spanning_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner hprod hCA hIA hCJ hIJ
    hbase hbal hI hT
  exact ⟨⟨e, he, hfl, hnat⟩, native_pair_companion PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hF0 hF0t hCA hIA hCJ hIJ hbase hI hT he hfl hZ0
    hZ1⟩


end SkewRestorationClock.Compensation
