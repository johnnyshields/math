/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairBoth.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairBothNeutral

/-!
# `lem:native-pair`: a doubly free pair with a spanning member is native in both readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "A doubly free pair with a spanning member is native in both readings", the
companion step "Subtraction leaves the companion on the native affine line, so `eq:flags`
identifies it too."

* `native_pair_companion`: if the head of the plain reading of the mate is native, then so is the
  head of the turned reading at the same index.  The paired sum of the two readings equals that of
  the source (`K_sum_of_profiles`); the source heads and both neutral choices lie between the same
  caps, so every `K`-matrix of the turned reading differs from that of a neutral choice by a
  multiple of the corner unit; the turned head is a padded inverse on the line through the two
  neutral choices, hence one of them (`companion_native_alg`).
* `native_pair_both`: `native_pair_spanning` together with the companion step.

Inputs beyond `native_pair_spanning`: the equality of the first window blocks of the source and
the mate in both readings, and the existence of padded inverses with the flags of the two neutral
choices.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing

/-- **`lem:native-pair`, the companion step on the actual boards.**  The head of the plain reading
of the mate at the window `[a, a + w]` has the flags of the neutral choice `e`; then the head of
the turned reading at the same window is the turn of a padded inverse with the flags of a neutral
choice. -/
theorem native_pair_companion {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {a a' w : ℕ} (ha : a + (w + 1) + a' = Prof.span PF + 1)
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
    (hI : slotHead cs s t R Cb 0 1 = (IA.image Fin.val, insert 0 (CA.image Fin.val)))
    (hT : slotHead cs s t R Cb 1 0 =
      turnFlags w (IJ.image Fin.val, insert 0 (CJ.image Fin.val)))
    {e : ℤ} (he : e = 0 ∨ e = 1)
    (hfl : ((winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1)
          (properBoardPair PH).I).image Fin.val,
        (winSel a w (by omega : a + (w + 1) ≤ Prof.span PH + 1)
          (properBoardPair PH).C).image Fin.val) = slotHead cs s t R Cb e e)
    (hZ0 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb 0 0)
    (hZ1 : ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
      (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb 1 1) :
    ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
      ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
        (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t R Cb e' e' →
        blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = antiT Zn ∧
          ∀ g : PhysicalCoframeField⟦X⟧,
            gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
              gaugedHead jtSeries g (antiT Zn) := by
  classical
  have hwF : a + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwF' : a' + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hw1F : 0 + (w + 1) ≤ Prof.span PF + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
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
  have hF1t : antiT (blk (Prof.properPaddedInverse PF) a a (w + 1)) =
      blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
          jtSeries)) g2 := by rw [← hb1]; exact hg2
  have hF2t : antiT (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1)) =
      blk (Prof.properPaddedInverse PF) 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
          jtSeries)) g4 := by rw [← hb2]; exact hg4
  -- gauges
  have hUF1 : PowerSeries.constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PF).hL (properBoardPair PF).h0]; exact one_ne_zero
  have hUF2 : PowerSeries.constantCoeff (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PF).turn.hL (properBoardPair PF).turn.h0]; exact one_ne_zero
  have hUH1 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hUH2 : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  have hV1 : ∀ n ≤ w, PowerSeries.coeff n (unitU (Prof.span PF) (Prof.properPaddedInverse PF)
      jtSeries) = PowerSeries.coeff n (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) := by
    have e1 := coeffVec_unitU_first_window hw1F c0
    have e2 := coeffVec_unitU_first_window hw1H c0H
    rw [hF0] at e1
    intro n hn
    have := congrFun (e1.trans e2.symm) ⟨n, by omega⟩
    simpa [coeffVec] using this
  have hV2 : ∀ n ≤ w, PowerSeries.coeff n (unitU (Prof.span PF)
      (antiT (Prof.properPaddedInverse PF)) jtSeries) = PowerSeries.coeff n (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) := by
    have e1 := coeffVec_unitU_first_window hw1F c0a
    have e2 := coeffVec_unitU_first_window hw1H c0Ha
    rw [hF0t] at e1
    intro n hn
    have := congrFun (e1.trans e2.symm) ⟨n, by omega⟩
    simpa [coeffVec] using this
  -- the paired sum
  have hsum := K_sum_of_profiles PF PH hm hS hw0 hwF cF cF' cFa cFa' cH cH' cHa cHa'
  dsimp only at hsum
  rw [twoSided_K_eq hUH1, twoSided_K_eq hUH2, twoSided_K_eq hUF1, twoSided_K_eq hUF2,
    ← neg_add, ← neg_add, neg_inj] at hsum
  have hsumK : kBlock w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (blk (Prof.properPaddedInverse PH) a a (w + 1)) +
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
    kBlock w (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (blk (Prof.properPaddedInverse PF) a a (w + 1)) +
      kBlock w (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1)) := hsum
  -- the neutral choices between the caps
  have nest : ∀ {x : ℤ}, (x = 0 ∨ x = 1) →
      ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ IZ : Finset (Fin (w + 1))},
        IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x →
        (∃ h : Fin (w + 1) → PhysicalCoframeField,
          Z = blk (Prof.properPaddedInverse PF) 0 0 (w + 1) +
            Matrix.vecMulVec (coeffVec w (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
              jtSeries)) h) ∧
        ∃ h' : Fin (w + 1) → PhysicalCoframeField,
          antiT Z = blk (antiT (Prof.properPaddedInverse PF)) 0 0 (w + 1) +
            Matrix.vecMulVec (coeffVec w (unitU (Prof.span PH)
              (antiT (Prof.properPaddedInverse PH)) jtSeries)) h' := by
    intro x hx Z CZ IZ hZ hflZ
    obtain ⟨n1, n2, n3, n4⟩ := neutral_nesting hbase hI hT hx hflZ
    have eIA := winSel_zero_eq_of_iff hw1H hIA
    have eCA := winSel_zero_eq_of_iff hw1H hCA
    have eIJ := winSel_zero_eq_of_iff hw1H hIJ
    have eCJ := winSel_zero_eq_of_iff hw1H hCJ
    rw [hF0, hF0t]
    exact neutral_decomp (properBoardPair PH) (properBoardPair PH).turn hw1H hw1H c0H c0Ha hZ
      (by rw [eIA]; exact n1) (by rw [eCA]; exact n2) (by rw [eIJ]; exact n3)
      (by rw [eCJ]; exact n4)
  obtain ⟨Z0, CZ0, IZ0, hZ0p, hZ0f⟩ := hZ0
  obtain ⟨Z1, CZ1, IZ1, hZ1p, hZ1f⟩ := hZ1
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwH cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwH cHa cHa'
  obtain ⟨⟨h1, hY1⟩, ⟨h1', hYt1⟩⟩ := nest he hH1 hfl
  -- reading 1: the source head and the plain mate head differ by a corner multiple
  obtain ⟨c1, hc1⟩ := kBlock_diff_corner hUF1 hUF2 hUH1 hUH2 hV1 hV2 g1 g2 h1 h1' hg1 hF1t hY1
    hYt1
  -- reading 2: the source head and a turned neutral choice differ by a corner multiple
  have cross2 : ∀ {x : ℤ}, (x = 0 ∨ x = 1) →
      ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ IZ : Finset (Fin (w + 1))},
        IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x →
        ∃ c : PhysicalCoframeField,
          kBlock w (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
              (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
              (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1)) -
            kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
              (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z) =
          c • cornerUnit w := by
    intro x hx Z CZ IZ hZ hflZ
    obtain ⟨⟨h, hZd⟩, ⟨h', hZtd⟩⟩ := nest hx hZ hflZ
    refine kBlock_diff_corner hUF2 hUF1 hUH2 hUH1 hV2 hV1 g3 g4 h' h hg3 hF2t hZtd ?_
    rw [antiT_antiT]; exact hZd
  obtain ⟨c20, hc20⟩ := cross2 (x := 0) (Or.inl rfl) hZ0p hZ0f
  obtain ⟨c21, hc21⟩ := cross2 (x := 1) (Or.inr rfl) hZ1p hZ1f
  -- the line through the two turned neutral choices
  have hZne : (IZ0.map Fin.revPerm.toEmbedding ≠ IZ1.map Fin.revPerm.toEmbedding) ∨
      (CZ0.map Fin.revPerm.toEmbedding ≠ CZ1.map Fin.revPerm.toEmbedding) := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have e1 := Finset.map_injective _ hcon.1
    have e2 := Finset.map_injective _ hcon.2
    subst e1; subst e2
    exact Grid.neutral_lists_ne hbase (hZ0f.symm.trans hZ1f)
  have hZ0t : IsPaddedInverse (mulMat w jtSeries) (antiT Z0) (IZ0.map Fin.revPerm.toEmbedding)
      (CZ0.map Fin.revPerm.toEmbedding) := by
    have := hZ0p.antiT; rwa [antiT_mulMat] at this
  have hZ1t : IsPaddedInverse (mulMat w jtSeries) (antiT Z1) (IZ1.map Fin.revPerm.toEmbedding)
      (CZ1.map Fin.revPerm.toEmbedding) := by
    have := hZ1p.antiT; rwa [antiT_mulMat] at this
  have hd : ∃ d : PhysicalCoframeField,
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z1) -
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z0) =
      d • cornerUnit w := by
    refine ⟨c20 - c21, ?_⟩
    rw [sub_smul, ← hc20, ← hc21]; abel
  have hc : ∃ c : PhysicalCoframeField,
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) -
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z0) =
      c • cornerUnit w := by
    refine ⟨c1 + c20, ?_⟩
    rw [add_smul, ← hc1, ← hc20]
    rw [eq_sub_of_add_eq' hsumK]
    abel
  rcases companion_native_alg hH2 hZ0t hZ1t hZne hUH2 hUH1 hd hc with h | h
  · refine ⟨0, Or.inl rfl, fun Zn Cn In hZn hfZn => ?_⟩
    have hEq : Zn = Z0 := padded_eq_of_flags hZn hZ0p
      (by have := congrArg Prod.fst (hfZn.trans hZ0f.symm); exact this)
      (by have := congrArg Prod.snd (hfZn.trans hZ0f.symm); exact this)
    subst hEq
    exact ⟨h, fun g => by rw [h]⟩
  · refine ⟨1, Or.inr rfl, fun Zn Cn In hZn hfZn => ?_⟩
    have hEq : Zn = Z1 := padded_eq_of_flags hZn hZ1p
      (by have := congrArg Prod.fst (hfZn.trans hZ1f.symm); exact this)
      (by have := congrArg Prod.snd (hfZn.trans hZ1f.symm); exact this)
    subst hEq
    exact ⟨h, fun g => by rw [h]⟩

/-- **`lem:native-pair`, first sentence for a spanning member, both readings.**  The head of the
plain reading of the mate is spanning (`hcorner`); then it is native (`native_pair_spanning`) and
so is the head of the turned reading at the same window (`native_pair_companion`).  Inputs: those
of `native_pair_spanning`, the equality of the first window blocks of the source and the mate in
both readings (`hF0`, `hF0t`), and padded inverses with the flags of the two neutral choices. -/
theorem native_pair_both {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
  obtain ⟨e, he, hfl, hnat⟩ := native_pair_spanning PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hspF1 hspF2 hspH2 hcorner hprod hCA hIA hCJ hIJ
    hbase hbal hI hT
  exact ⟨⟨e, he, hfl, hnat⟩, native_pair_companion PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
    cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hF0 hF0t hCA hIA hCJ hIJ hbase hI hT he hfl hZ0
    hZ1⟩

end SkewRestorationClock.Compensation
