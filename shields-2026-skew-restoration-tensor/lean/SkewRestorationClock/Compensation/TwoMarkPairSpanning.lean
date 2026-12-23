/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkPairSpanning.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkPairCaps
import SkewRestorationClock.Compensation.TwoMarkPairTwoFrames
import SkewRestorationClock.Compensation.Comp2PairSentence2
import SkewRestorationClock.Compensation.Comp2PairTurned

/-!
# Two-mark `lem:native-pair`: companion, second sentence, and exact projections

Formalizes all three sentences of `shields-2026-skew-restoration-clock.tex`, «The nonspanning
reference on a free pair» (`lem:native-pair`) using the mate's own legal mark \(\omega_K\)
(`lem:windows`), without `WindowsAgree p PF.cells PH.cells`.

* `native_pair_companion_twoMark`: if the plain head of the mate at \([a, a + w]\) is native, so
  is the turned head at the same window (`eq:two-frames` + `companion_native_alg`).
* `native_pair_both_free_twoMark`: both readings are native when the plain member spans.
* `native_pair_exact_projections_twoMark`: in the doubly nonspanning case, given a zero-corner
  neutral choice \(Z\), the two projection blocks are \(A + X\) and \(B - X\) with \(X[0, w] = 0\).
* `lem_native_pair_chart_twoMark`: unified chart-source wrapper (first and third sentences) with
  both \(k = 1\) and \(k = 2\) discharged.
* `native_pair_sentence_two_twoMark`: second sentence (`not_both_native_spanning_actual`) from
  `ωK`.
* `lem_native_pair_chart_exact_twoMark`: third sentence without externally supplying the
  nonspanning neutral choice \(Z\) (derived from the second sentence).
* `lem_native_pair_chart_turned_twoMark`: first sentence when the turned reading spans, via
  `PH.rotate` and `ωK.rotate`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **Two-mark `lem:native-pair`, the companion step on the actual boards.**  If the plain head of
the mate at \([a, a + w]\) has the flags of the neutral choice \(e\), then the turned head at the
same window is the turn of a padded inverse with the flags of a neutral choice. -/
theorem native_pair_companion_twoMark {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hw1H : 0 + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hUH1 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).hL (properBoardPair PH).h0]; exact one_ne_zero
  have hUH2 : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by
    rw [unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0]; exact one_ne_zero
  have nest : ∀ {x : ℤ}, (x = 0 ∨ x = 1) →
      ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
        {CZ IZ : Finset (Fin (w + 1))},
        IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
        (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x →
        (∃ h : Fin (w + 1) → PhysicalCoframeField,
          Z = blk (Prof.properPaddedInverse PH) 0 0 (w + 1) +
            Matrix.vecMulVec (coeffVec w (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
              jtSeries)) h) ∧
        ∃ h' : Fin (w + 1) → PhysicalCoframeField,
          antiT Z = blk (antiT (Prof.properPaddedInverse PH)) 0 0 (w + 1) +
            Matrix.vecMulVec (coeffVec w (unitU (Prof.span PH)
              (antiT (Prof.properPaddedInverse PH)) jtSeries)) h' := by
    intro x hx Z CZ IZ hZ hflZ
    obtain ⟨n1, n2, n3, n4⟩ := neutral_nesting hbase hI hT hx hflZ
    have eIA := winSel_zero_eq_of_iff hw1H hIA
    have eCA := winSel_zero_eq_of_iff hw1H hCA
    have eIJ := winSel_zero_eq_of_iff hw1H hIJ
    have eCJ := winSel_zero_eq_of_iff hw1H hCJ
    exact neutral_decomp (properBoardPair PH) (properBoardPair PH).turn hw1H hw1H c0H c0Ha hZ
      (by rw [eIA]; exact n1) (by rw [eCA]; exact n2) (by rw [eIJ]; exact n3)
      (by rw [eCJ]; exact n4)
  obtain ⟨Z0, CZ0, IZ0, hZ0p, hZ0f⟩ := hZ0
  obtain ⟨Z1, CZ1, IZ1, hZ1p, hZ1f⟩ := hZ1
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwH cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwH cHa cHa'
  change IsPaddedInverse (mulMat w jtSeries) (blk (Prof.properPaddedInverse PH) a a (w + 1))
    (winSel a w hwH (properBoardPair PH).C) (winSel a w hwH (properBoardPair PH).I) at hH1
  obtain ⟨⟨h0d, hZ0d⟩, ⟨h0t, hZ0td⟩⟩ := nest (Or.inl rfl) hZ0p hZ0f
  obtain ⟨⟨h1d, hZ1d⟩, ⟨h1t, hZ1td⟩⟩ := nest (Or.inr rfl) hZ1p hZ1f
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
      d • cornerUnit w :=
    kBlock_diff_corner hUH2 hUH1 hUH2 hUH1 (fun _ _ => rfl) (fun _ _ => rfl) h1t h1d h0t h0d
      hZ1td (by rw [antiT_antiT]; exact hZ1d) hZ0td (by rw [antiT_antiT]; exact hZ0d)
  have hc : ∃ c : PhysicalCoframeField,
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) -
      kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z0) =
      c • cornerUnit w := by
    rcases he with rfl | rfl
    · obtain ⟨c0p, hc0p⟩ := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
        cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hCA hIA hCJ hIJ hbase hI hT (x := 0)
        (Or.inl rfl) hZ0p hZ0f
      have hH1_eq : blk (Prof.properPaddedInverse PH) a a (w + 1) = Z0 :=
        padded_eq_of_flags hH1 hZ0p (congrArg Prod.fst (hfl.trans hZ0f.symm))
          (congrArg Prod.snd (hfl.trans hZ0f.symm))
      rw [hH1_eq] at hc0p
      refine ⟨c0p, ?_⟩
      rw [add_assoc] at hc0p
      have hcancel := add_left_cancel hc0p
      rw [hcancel]; abel
    · obtain ⟨c1p, hc1p⟩ := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
        cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hCA hIA hCJ hIJ hbase hI hT (x := 1)
        (Or.inr rfl) hZ1p hZ1f
      have hH1_eq : blk (Prof.properPaddedInverse PH) a a (w + 1) = Z1 :=
        padded_eq_of_flags hH1 hZ1p (congrArg Prod.fst (hfl.trans hZ1f.symm))
          (congrArg Prod.snd (hfl.trans hZ1f.symm))
      rw [hH1_eq] at hc1p
      obtain ⟨d, hd'⟩ := hd
      refine ⟨c1p + d, ?_⟩
      have hcancel : kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
        kBlock w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (antiT Z1) +
          c1p • cornerUnit w :=
        add_left_cancel (a := kBlock w (unitU (Prof.span PH)
          (Prof.properPaddedInverse PH) jtSeries) (unitU (Prof.span PH)
          (antiT (Prof.properPaddedInverse PH)) jtSeries) Z1) (by
            calc _ = _ := hc1p
              _ = _ := by abel)
      rw [add_smul, ← hd', hcancel]; abel
  rcases companion_native_alg hH2 hZ0t hZ1t hZne hUH2 hUH1 hd hc with h | h
  · refine ⟨0, Or.inl rfl, fun Zn Cn In hZn hfZn => ?_⟩
    have hEq : Zn = Z0 := padded_eq_of_flags hZn hZ0p
      (congrArg Prod.fst (hfZn.trans hZ0f.symm)) (congrArg Prod.snd (hfZn.trans hZ0f.symm))
    subst hEq
    exact ⟨h, fun g => by rw [h]⟩
  · refine ⟨1, Or.inr rfl, fun Zn Cn In hZn hfZn => ?_⟩
    have hEq : Zn = Z1 := padded_eq_of_flags hZn hZ1p
      (congrArg Prod.fst (hfZn.trans hZ1f.symm)) (congrArg Prod.snd (hfZn.trans hZ1f.symm))
    subst hEq
    exact ⟨h, fun g => by rw [h]⟩

/-- **Two-mark `native_pair_both_free`**: both readings are native at a doubly free head with a
spanning plain member. -/
theorem native_pair_both_free_twoMark {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
  obtain ⟨e, he, hfl, hnat⟩ := native_pair_spanning_free PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa'
    c0a cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner hprod hCA hIA hCJ hIJ
    hbase hbal hI hT
  exact ⟨⟨e, he, hfl, hnat⟩, native_pair_companion_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa'
    c0a cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hCA hIA hCJ hIJ hbase hI hT he hfl hZ0 hZ1⟩

/-- **Two-mark `lem:native-pair`, last sentence: exact projections of an unreturned doubly free
pair.** -/
theorem native_pair_exact_projections_twoMark {n n' : ℕ} (PF : Profile n) (PH : Profile n')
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
    {x : ℤ} (hx : x = 0 ∨ x = 1)
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {CZ IZ : Finset (Fin (w + 1))}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z CZ IZ)
    (hflZ : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t R Cb x x)
    (hZc : Z 0 (Fin.last w) = 0)
    (hH1c : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0)
    (hH2c : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
          twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
            mulMat w jtSeries + Xm ∧
        blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a (w + 1) =
          twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
              (antiT Z) * mulMat w jtSeries - Xm ∧
        Xm 0 (Fin.last w) = 0 := by
  have hwH : a + (w + 1) ≤ Prof.span PH + 1 := by omega
  obtain ⟨c, hc⟩ := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H
    cHa cHa' c0Ha hIp hIp' hIm hIm' hCA hIA hCJ hIJ hbase hI hT hx hZ hflZ
  obtain ⟨hP1, hP2⟩ := proj_block_two_sided (properBoardPair PH) hwH cH cH' cHa cHa'
  have hU1 : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) = 1 := unitU_const (properBoardPair PH).hL (properBoardPair PH).h0
  have hU2 : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) = 1 :=
    unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0
  have hU1' : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hU2' : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) ≠ 0 := by rw [hU2]; exact one_ne_zero
  set U1 := unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries with hU1d
  set U2 := unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries with hU2d
  set H1 := blk (Prof.properPaddedInverse PH) a a (w + 1) with hH1d
  set H2 := blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) with hH2d
  have e1 := kBlock_mul_proj hU1' hU2' H1
  have e2 := kBlock_mul_proj hU2' hU1' H2
  have e3 := kBlock_mul_proj hU1' hU2' Z
  have e4 := kBlock_mul_proj hU2' hU1' (antiT Z)
  rw [mul_comm U1 U2] at e2 e4
  have hW := congrArg (fun Q => Q * mulMat w (U2 * U1 * jtSeries)) hc
  simp only [Matrix.add_mul, Matrix.smul_mul, e1, e2, e3, e4] at hW
  have hcorner := congrFun (congrFun hW 0) (Fin.last w)
  have hE : (cornerUnit w * mulMat w (U2 * U1 * jtSeries)) 0 (Fin.last w) = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
    · simp [cornerUnit, mulMat_apply, map_mul, hU1, hU2, constantCoeff_jtSeries]
    · intro k _ hk
      simp [cornerUnit, Ne.symm hk]
    · simp
  have hP1c : (twoSided w U1 H1 * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU1]; exact hH1c
  have hP2c : (twoSided w U2 H2 * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU2]; exact hH2c
  have hAc : (twoSided w U1 Z * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU1]; exact hZc
  have hBc : (twoSided w U2 (antiT Z) * mulMat w jtSeries) 0 (Fin.last w) = 0 := by
    rw [proj_corner hU2, antiT_apply]
    simpa using hZc
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hE, hP1c, hP2c, hAc, hBc,
    mul_one, zero_add, add_zero] at hcorner
  have hc0 : c = 0 := hcorner.symm
  subst hc0
  rw [zero_smul, add_zero] at hW
  refine ⟨twoSided w U1 H1 * mulMat w jtSeries - twoSided w U1 Z * mulMat w jtSeries, ?_, ?_, ?_⟩
  · rw [hP1]; abel
  · rw [hP2, eq_sub_of_add_eq' hW]; abel
  · rw [Matrix.sub_apply, hP1c, hAc, sub_zero]

/-- **Two-mark `lem:native-pair` on a chart source**, first and third sentences, with both
\(k = 1\) and \(k = 2\) discharged unconditionally from the mate's legal mark \(\omega_K\). -/
theorem lem_native_pair_chart_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0 ∧
      (∀ x : ℤ, (x = 0 ∨ x = 1) →
        ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
          (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
            (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x) ∧
      (blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) ≠ 0 →
        (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
          ((winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).I).image Fin.val,
            (winSel a w (window_le_span_of_chart hχ hF PF PH hS v hFeq hwid hat htM)
              (properBoardPair PH).C).image Fin.val) = slotHead cs s t' R Cb e e ∧
          ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
            In.image Fin.val = (slotHead cs s t' R Cb e e).1 →
            Cn.image Fin.val = (slotHead cs s t' R Cb e e).2 →
            blk (Prof.properPaddedInverse PH) a a (w + 1) = Ln ∧ ∀ g : PhysicalCoframeField⟦X⟧,
              gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
                gaugedHead jtSeries g Ln) ∧
        ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
          ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
            (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t' R Cb e' e' →
            blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = antiT Zn ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
                  gaugedHead jtSeries g (antiT Zn)) ∧
      (∀ {x : ℤ}, (x = 0 ∨ x = 1) →
        ∀ {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
          {CZ IZ : Finset (Fin (w + 1))},
          IsPaddedInverse (mulMat w jtSeries) Z CZ IZ →
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x →
          Z 0 (Fin.last w) = 0 →
          blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 →
          blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0 →
          ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
            blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
                twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
                  mulMat w jtSeries + Xm ∧
              blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a
                  (w + 1) =
                twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
                    (antiT Z) * mulMat w jtSeries - Xm ∧
              Xm 0 (Fin.last w) = 0) := by
  classical
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩ :=
    chart_neutral_data_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK ht1 htM
  have hBoth (x : ℤ) (hx : x = 0 ∨ x = 1) :
      ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
        (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x := by
    rcases hx with rfl | rfl
    · exact hZ0
    · exact hZ1
  refine ⟨cs, s, t', R, Cb, hbase, hI, hT, hBoth, ?_, ?_⟩
  all_goals
    obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
    have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
      rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
    have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
      (Prof.span_cells (P := PF)).symm.trans hN
    have hm : Prof.span PH = Prof.span PF := by
      have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
      rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
      exact this.symm
    subst hwid hat
    have htp : t * p + p ≤ span χ.D * p := by
      have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
      rw [Nat.succ_mul] at this
      exact this
    have hw0 : 0 < Prof.span PF := by omega
    have hwin1 : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
    have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
    have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
        Prof.span PF + 1 := by omega
    have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
    obtain ⟨⟨c0, c0a⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 hch
      hχ.2 rfl hp (by omega) hwp hN'
    obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
      hχ.2 rfl hp (by omega) hwp hN'
    obtain ⟨cF, cFa⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH cHa
    obtain ⟨cF', cFa'⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH' cHa'
    obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin1
      (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
    have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
    have hwlt : χ.ω.width < Prof.span PH := by omega
    have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
    have hI' := cap_initial_of_headLists PH hwlt hI
    have hT' := cap_terminal_of_headLists PH hwlt hMp hT
    have hbal := hbal_of_neutral hbase hZ1
  · intro hcorner
    exact native_pair_both_free_twoMark PF PH hm hS hw0 hw ha cF cF' c0 cFa cFa' c0a
      cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' hcorner
      (by
        by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1) 0
            (Fin.last χ.ω.width) = 0
        · exact prodCondition_of_turned_corner_zero hχ hF PF PH hS v hFeq rfl rfl ht1 htM hw cHa
            cHa' hc2
        · exact prodCondition_of_spanning PH hw hwinH cH cH' cHa cHa' c0H c0Ha hcorner hc2)
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) hbase hbal hI' hT' hZ0 hZ1
  · intro x hx Z CZ IZ hZ hflZ hZc hH1c hH2c
    exact native_pair_exact_projections_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a
      cH cH' c0H cHa cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
      (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' hx hZ hflZ hZc hH1c hH2c

/-- **Two-mark `lem:native-pair`, second sentence:** if a doubly free nonspanning pair remains,
one of the two native choices of the mate's cap table through \(\omega_K\) is nonspanning. -/
theorem native_pair_sentence_two_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      ∀ {Z0 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
        {CZ0 IZ0 : Finset (Fin (w + 1))}
        {Z1 : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
        {CZ1 IZ1 : Finset (Fin (w + 1))},
        IsPaddedInverse (mulMat w jtSeries) Z0 CZ0 IZ0 →
        (IZ0.image Fin.val, CZ0.image Fin.val) = slotHead cs s t' R Cb 0 0 →
        Z0 0 (Fin.last w) ≠ 0 →
        IsPaddedInverse (mulMat w jtSeries) Z1 CZ1 IZ1 →
        (IZ1.image Fin.val, CZ1.image Fin.val) = slotHead cs s t' R Cb 1 1 →
        Z1 0 (Fin.last w) ≠ 0 →
        ¬ (blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0 ∧
          blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) := by
  classical
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hZ0, hZ1⟩ :=
    chart_neutral_data_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK ht1 htM
  refine ⟨cs, s, t', R, Cb, hbase, ?_⟩
  intro Z0 CZ0 IZ0 Z1 CZ1 IZ1 hZ0' hf0 hc0 hZ1' hf1 hc1 ⟨hz1, hz2⟩
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  subst hwid hat
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hw0 : 0 < Prof.span PF := by omega
  have hwin1 : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0, c0a⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨cF, cFa⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH cHa
  obtain ⟨cF', cFa'⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH' cHa'
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin1
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hwlt : χ.ω.width < Prof.span PH := by omega
  have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
  have hI' := cap_initial_of_headLists PH hwlt hI
  have hT' := cap_terminal_of_headLists PH hwlt hMp hT
  have hUne : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) = 1 := unitU_const (properBoardPair PH).hL (properBoardPair PH).h0
  have hU'ne : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) = 1 :=
    unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0
  have hX0 := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa
    cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 0) (Or.inl rfl) hZ0' hf0
  have hX1 := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa
    cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 1) (Or.inr rfl) hZ1' hf1
  obtain ⟨e0, he0⟩ := hX0
  obtain ⟨e1, he1⟩ := hX1
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwinH cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwinH cHa cHa'
  set U := unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries with hUdef
  set U' := unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries with hU'def
  have hUn : PowerSeries.constantCoeff U ≠ 0 := by rw [hUne]; exact one_ne_zero
  have hU'n : PowerSeries.constantCoeff U' ≠ 0 := by rw [hU'ne]; exact one_ne_zero
  have hrel : ∀ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
      (e : PhysicalCoframeField),
      kBlock χ.ω.width U U' (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        kBlock χ.ω.width U' U
          (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      kBlock χ.ω.width U U' Z + kBlock χ.ω.width U' U (antiT Z) + e • cornerUnit χ.ω.width →
      gaugedHead jtSeries U (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        gaugedHead jtSeries U'
          (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      (gaugedHead jtSeries U Z + gaugedHead jtSeries U' (antiT Z)) +
        e • (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) := by
    intro Z e h
    rw [gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      show jtSeries * U' * U = jtSeries * U * U' by ring, ← Matrix.add_mul, h, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul]
  refine not_both_native_spanning_actual hw hbase hZ0' hf0 hc0 hZ1' hf1 hc1 hUne hU'ne hH1 hH2 hz1
    hz2 (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) ?_ e0 e1 (hrel Z0 e0 he0)
    (hrel Z1 e1 he1)
  rw [cornerUnit_mul_corner]
  simp [hUne, hU'ne, constantCoeff_jtSeries]

/-- **Two-mark `lem:native-pair`, second and third sentences combined:** at a doubly nonspanning
free pair of a mate of a chart source (with legal mark \(\omega_K\)), one of the two neutral padded
inverses of the mate's cap table has corner zero and gives the exact projections \(A + X\) and
\(B - X\) with \(X[0, w] = 0\) (the nonspanning reference used in `lem:last-column`). -/
theorem lem_native_pair_chart_exact_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1)))
    (hz1 : blk (Prof.properPaddedInverse PH) a a (w + 1) 0 (Fin.last w) = 0)
    (hz2 : blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) = 0) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t' R Cb 0 1 ∧
      headLists (wordX PH.cells) (wordY PH.cells) p w (span χ.D) = slotHead cs s t' R Cb 1 0 ∧
      (∀ x : ℤ, (x = 0 ∨ x = 1) →
        ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
          (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
            (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x) ∧
      ∃ x : ℤ, (x = 0 ∨ x = 1) ∧
        ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
          (CZ IZ : Finset (Fin (w + 1))),
          IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x ∧
          Z 0 (Fin.last w) = 0 ∧
          ∃ Xm : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField,
            blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) a a (w + 1) =
                twoSided w (unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) Z *
                  mulMat w jtSeries + Xm ∧
              blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries) a a
                  (w + 1) =
                twoSided w (unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
                    (antiT Z) * mulMat w jtSeries - Xm ∧
              Xm 0 (Fin.last w) = 0 := by
  classical
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hZ0ex, hZ1ex⟩ :=
    chart_neutral_data_twoMark hχ hF PF PH hS v hFeq hωK hperK hwinK hwid hwK ht1 htM
  obtain ⟨Z0, CZ0, IZ0, hZ0', hf0⟩ := hZ0ex
  obtain ⟨Z1, CZ1, IZ1, hZ1', hf1⟩ := hZ1ex
  refine ⟨cs, s, t', R, Cb, hbase, hI, hT, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact ⟨Z0, CZ0, IZ0, hZ0', hf0⟩
    · exact ⟨Z1, CZ1, IZ1, hZ1', hf1⟩
  obtain ⟨hspanF, -, hM, hp, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
    rw [← SkewGluing.span_translate v, ← hFeq, hspanF]
  have hsp : Prof.span PF = span χ.D * p + χ.ω.width :=
    (Prof.span_cells (P := PF)).symm.trans hN
  have hm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  subst hwid hat
  have htp : t * p + p ≤ span χ.D * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ span χ.D by omega)
    rw [Nat.succ_mul] at this
    exact this
  have hw0 : 0 < Prof.span PF := by omega
  have hwin1 : t * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hwinH : t * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have ha : t * p + (χ.ω.width + 1) + (Prof.span PF + 1 - (t * p + (χ.ω.width + 1))) =
      Prof.span PF + 1 := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF v hFeq
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hN' : SkewGluing.span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hN, hM']
  obtain ⟨⟨c0, c0a⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) rfl hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨⟨c0H, c0Ha⟩, -⟩ := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ.1 hch
    hχ.2 rfl hp (by omega) hwp hN'
  obtain ⟨cF, cFa⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH cHa
  obtain ⟨cF', cFa'⟩ := mate_cuts_of_source_cuts PH PF hS.symm cH' cHa'
  obtain ⟨hIp, hIp', hIm, hIm'⟩ := Domino.chart_hsrcIncl hχ hF PF v hFeq ht1 htM hsp hwin1
    (properBoardPair PF).C (properBoardPair PF).I (properBoardPair PF).hL
  have hw0H : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hwlt : χ.ω.width < Prof.span PH := by omega
  have hMp : span χ.D * p + χ.ω.width = Prof.span PH := by omega
  have hI' := cap_initial_of_headLists PH hwlt hI
  have hT' := cap_terminal_of_headLists PH hwlt hMp hT
  have hUne : PowerSeries.constantCoeff (unitU (Prof.span PH) (Prof.properPaddedInverse PH)
      jtSeries) = 1 := unitU_const (properBoardPair PH).hL (properBoardPair PH).h0
  have hU'ne : PowerSeries.constantCoeff (unitU (Prof.span PH)
      (antiT (Prof.properPaddedInverse PH)) jtSeries) = 1 :=
    unitU_const (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0
  have hX0 := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa
    cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 0) (Or.inl rfl) hZ0' hf0
  have hX1 := paired_sum_cross_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H cHa
    cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
    (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (x := 1) (Or.inr rfl) hZ1' hf1
  obtain ⟨e0, he0⟩ := hX0
  obtain ⟨e1, he1⟩ := hX1
  have hH1 := isPaddedInverse_blk (properBoardPair PH).hL hwinH cH cH'
  have hH2 := isPaddedInverse_blk (properBoardPair PH).turn.hL hwinH cHa cHa'
  set U := unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries with hUdef
  set U' := unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries with hU'def
  have hUn : PowerSeries.constantCoeff U ≠ 0 := by rw [hUne]; exact one_ne_zero
  have hU'n : PowerSeries.constantCoeff U' ≠ 0 := by rw [hU'ne]; exact one_ne_zero
  have hrel : ∀ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) PhysicalCoframeField)
      (e : PhysicalCoframeField),
      kBlock χ.ω.width U U' (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        kBlock χ.ω.width U' U
          (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      kBlock χ.ω.width U U' Z + kBlock χ.ω.width U' U (antiT Z) + e • cornerUnit χ.ω.width →
      gaugedHead jtSeries U (blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)) +
        gaugedHead jtSeries U'
          (blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)) =
      (gaugedHead jtSeries U Z + gaugedHead jtSeries U' (antiT Z)) +
        e • (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) := by
    intro Z e h
    rw [gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      gaugedHead_eq_kBlock_mul U U' hU'n, gaugedHead_eq_kBlock_mul U' U hUn,
      show jtSeries * U' * U = jtSeries * U * U' by ring, ← Matrix.add_mul, h, Matrix.add_mul,
      Matrix.add_mul, Matrix.smul_mul]
  by_cases c0z : Z0 0 (Fin.last χ.ω.width) = 0
  · exact ⟨0, Or.inl rfl, Z0, CZ0, IZ0, hZ0', hf0, c0z,
      native_pair_exact_projections_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H
        cHa cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
        (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (Or.inl rfl) hZ0' hf0 c0z
        hz1 hz2⟩
  by_cases c1z : Z1 0 (Fin.last χ.ω.width) = 0
  · exact ⟨1, Or.inr rfl, Z1, CZ1, IZ1, hZ1', hf1, c1z,
      native_pair_exact_projections_twoMark PF PH hm hS hw0 ha cF cF' c0 cFa cFa' c0a cH cH' c0H
        cHa cHa' c0Ha hIp hIp' hIm hIm' (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _)
        (mem_winSel_zero hw0H _) (mem_winSel_zero hw0H _) hbase hI' hT' (Or.inr rfl) hZ1' hf1 c1z
        hz1 hz2⟩
  exfalso
  refine not_both_native_spanning_actual hw hbase hZ0' hf0 c0z hZ1' hf1 c1z hUne hU'ne hH1 hH2 hz1
    hz2 (cornerUnit χ.ω.width * mulMat χ.ω.width (jtSeries * U * U')) ?_ e0 e1 (hrel Z0 e0 he0)
    (hrel Z1 e1 he1)
  rw [cornerUnit_mul_corner]
  simp [hUne, hU'ne, constantCoeff_jtSeries]

/-- **Two-mark `lem_native_pair_chart_turned`**: first sentence when the turned reading spans,
using `ωK.rotate` on `PH.rotate`. -/
theorem lem_native_pair_chart_turned_twoMark {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    (hS : PF.schur = PH.schur) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = (p : ℤ))
    (hwinK : WindowsAgree p ωK.E PH.cells)
    {t w a : ℕ} (hwid : χ.ω.width = w) (hwK : ωK.width = w) (hat : a = t * p)
    (ht1 : 1 ≤ t) (htM : t < span χ.D) (hw : 0 < w)
    (cH : IsCut (Prof.properPaddedInverse PH) a)
    (cH' : IsCut (Prof.properPaddedInverse PH) (a + (w + 1)))
    (cHa : IsCut (antiT (Prof.properPaddedInverse PH)) a)
    (cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (a + (w + 1))) :
    ∃ (cs : SkewGluing.AttachCase) (s t' : ℕ) (R Cb : Finset ℕ), IsBase cs s t' R Cb ∧
      headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p w 0 =
        slotHead cs s t' R Cb 0 1 ∧
      headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p w (span χ.rotate.D) =
        slotHead cs s t' R Cb 1 0 ∧
      (∀ x : ℤ, (x = 0 ∨ x = 1) →
        ∃ (Z : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
          (CZ IZ : Finset (Fin (w + 1))), IsPaddedInverse (mulMat w jtSeries) Z CZ IZ ∧
            (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s t' R Cb x x) ∧
      (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) 0 (Fin.last w) ≠ 0 →
        (∃ e : ℤ, (e = 0 ∨ e = 1) ∧
          ∀ hwin : a + (w + 1) ≤ Prof.span PH.rotate + 1,
          ((winSel a w hwin (properBoardPair PH.rotate).I).image Fin.val,
            (winSel a w hwin (properBoardPair PH.rotate).C).image Fin.val) =
              slotHead cs s t' R Cb e e ∧
          ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Ln Cn In →
            In.image Fin.val = (slotHead cs s t' R Cb e e).1 →
            Cn.image Fin.val = (slotHead cs s t' R Cb e e).2 →
            blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1) = Ln ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (antiT (Prof.properPaddedInverse PH)) a a (w + 1)) =
                  gaugedHead jtSeries g Ln) ∧
        ∃ e' : ℤ, (e' = 0 ∨ e' = 1) ∧
          ∀ (Zn : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField)
            (Cn In : Finset (Fin (w + 1))),
            IsPaddedInverse (mulMat w jtSeries) Zn Cn In →
            (In.image Fin.val, Cn.image Fin.val) = slotHead cs s t' R Cb e' e' →
            blk (Prof.properPaddedInverse PH) a a (w + 1) = antiT Zn ∧
              ∀ g : PhysicalCoframeField⟦X⟧,
                gaugedHead jtSeries g (blk (Prof.properPaddedInverse PH) a a (w + 1)) =
                  gaugedHead jtSeries g (antiT Zn)) := by
  classical
  have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
  have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
  obtain ⟨v', hFeq'⟩ := rotate_mate_cells PF hFeq
  have hS' : PF.rotate.schur = PH.rotate.schur := by
    rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS
  have hwid' : χ.rotate.ω.width = w := by rw [← hwid]; exact MarkedInner.width_rotate _
  have hwK' : ωK.rotate.width = w := by rw [← hwK]; exact MarkedInner.width_rotate _
  have hωK' : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hperK' : ωK.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hperK
  have hM' : t < span χ.rotate.D := by
    change t < span (SkewGluing.rotate χ.D); rw [span_rotate]; exact htM
  have hwinK' : WindowsAgree p ωK.rotate.E PH.rotate.cells := by
    have h1 := windowsAgree_rotate hωK.1.1 PH.isConnectedSkew_cells hwinK
    obtain ⟨c, hc⟩ : ∃ c, SkewGluing.rotate PH.cells = translate c PH.rotate.cells :=
      ⟨_, Windows.rotate_cells_eq PH⟩
    have hne := (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1
    have h2 := Domino.windowsAgree_translate_right hne (-c) h1
    rwa [hc, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  obtain ⟨cs, s, t', R, Cb, hbase, hI, hT, hBoth, h1, -⟩ :=
    lem_native_pair_chart_twoMark hχ' hF' PF.rotate
    PH.rotate hS' v' hFeq' hωK' hperK' hwinK' hwid' hwK' hat ht1 hM' hw
    ((isCut_rotate_iff PH a).mpr cHa) ((isCut_rotate_iff PH _).mpr cHa')
    ((isCut_antiT_rotate PH a).mpr cH) ((isCut_antiT_rotate PH _).mpr cH')
  refine ⟨cs, s, t', R, Cb, hbase, hI, hT, hBoth, fun hc => ?_⟩
  rw [← blk_rotate PH a w] at hc
  obtain ⟨⟨e, he, hfl, hnat⟩, e', he', hturn⟩ := h1 hc
  refine ⟨⟨e, he, fun hwin => ⟨hfl, ?_⟩⟩, e', he', ?_⟩
  · intro Ln Cn In hLn hI hC
    have := hnat Ln Cn In hLn hI hC
    rwa [blk_rotate] at this
  · intro Zn Cn In hZn hf
    have := hturn Zn Cn In hZn hf
    rwa [blk_antiT_rotate] at this

end SkewRestorationClock.Compensation
