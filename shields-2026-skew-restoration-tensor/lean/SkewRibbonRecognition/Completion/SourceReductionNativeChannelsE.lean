-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelsE.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelsE.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeChannelsE.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeChannels
import SkewRibbonRecognition.Completion.SourceReductionMaskBudgetE

/-!
# The native-channel budgets for the actual source

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the three native-channel budgets of `SourceReductionNativeChannels`
instantiated at the actual source `E = V ∘_μ J` (`e_mask_budget_native_right`,
`e_mask_budget_native_left`, `e_mask_budget_native_native`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section maskNativeE

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **Native-right channel of the actual source.** -/
theorem e_mask_budget_native_right [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    (x : Fin (betaX V).card) {qq : Fin (eIM μ V).card}
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) % 2 = 0) (Kq : ℕ)
    (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (span V : ℤ) + 2 * (portXs V x : ℤ) -
      pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) - 2 * L0) :
    ∃ W : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (∑ a, ∑ b, ellNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
              (nativePΛ μ.period s (eCM μ t V) (eCM_card hl hc hph hW V) (portXs V))
              (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det x a *
              nativeKΛ μ.period s t (μ.period * span V + μ.width - w) (eIM μ V) (eCM μ t V) rfl
                (eCM_card hl hc hph hW V) (portXs V) (portYs V) a b *
              selectorCol (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) qq b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (cutBm μ) (cutCm μ) ^ (span V + span V))) * W ∧
      GoodAt (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) Kq
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1) W) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hPr := pivot_A_prime hl hc hph hW
  have hZ := ord_pivot_top_good_local hl hc hph hW q hqw hqe
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * (μ.width : ℤ) - w) (by omega) (by omega)
    n (by rw [hn]; ring) q hqw hqe
  exact mask_budget_native_right hdat hr (span V) rfl (eCM_card hl hc hph hW V) hs0 hs ht0 ht hw0
    hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn x hq
    (jtDet_zdeg_zero hr hv0 hv (pot_bm hdat hr) (pot_cm hdat hr))
    (O := localAtPrime _ hPr) (A := algebraMap Lambda (FractionRing Lambda)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
    (fun x => by
      have : (x : FractionRing Lambda) =
          algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C x) := by
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
        exact (eq_ratCast (algebraMap ℚ (FractionRing Lambda)) x).symm
      rw [this]
      exact alg_mem_localAtPrime hPr _)
    (fun n _ => alg_mem_localAtPrime hPr _)
    q hqw hqt hZ Kq hKq


include hl hc hph hW hV in
/-- **Native-left channel of the actual source.** -/
theorem e_mask_budget_native_left [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    {pp : Fin (eIM μ V).card}
    (hp : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) % 2 = 0)
    (y : Fin (betaX V).card) (Kq : ℕ)
    (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (span V : ℤ) +
      pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) - 2 * (portYs V y : ℤ) - 2 * L0) :
    ∃ W : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (∑ a, ∑ b, selectorRow (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) pp a *
              nativeKΛ μ.period s t (μ.period * span V + μ.width - w) (eIM μ V) (eCM μ t V) rfl
                (eCM_card hl hc hph hW V) (portXs V) (portYs V) a b *
              uNum (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V))
                (nativeQΛ μ.period t (eIM μ V) rfl (portYs V))
                (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)).det y b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (cutBm μ) (cutCm μ) ^ (span V + span V))) * W ∧
      GoodAt (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) Kq
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1) W) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hPr := pivot_A_prime hl hc hph hW
  have hZ := ord_pivot_top_good_local hl hc hph hW q hqw hqe
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * (μ.width : ℤ) - w) (by omega) (by omega)
    n (by rw [hn]; ring) q hqw hqe
  exact mask_budget_native_left hdat hr (span V) rfl (eCM_card hl hc hph hW V) hs0 hs ht0 ht hw0
    hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn hp y
    (jtDet_zdeg_zero hr hv0 hv (pot_bm hdat hr) (pot_cm hdat hr))
    (O := localAtPrime _ hPr) (A := algebraMap Lambda (FractionRing Lambda)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
    (fun x => by
      have : (x : FractionRing Lambda) =
          algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C x) := by
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
        exact (eq_ratCast (algebraMap ℚ (FractionRing Lambda)) x).symm
      rw [this]
      exact alg_mem_localAtPrime hPr _)
    (fun n _ => alg_mem_localAtPrime hPr _)
    q hqw hqt hZ Kq hKq


include hl hc hph hW hV in
/-- **Native/native channel of the actual source.** -/
theorem e_mask_budget_native_native [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    {pp qq : Fin (eIM μ V).card}
    (hp : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) % 2 = 0)
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) % 2 = 0) (Kq : ℕ)
    (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (span V : ℤ) +
      pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl pp) -
      pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) - 2 * L0) :
    ∃ W : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (∑ a, ∑ b, selectorRow (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) pp a *
              nativeKΛ μ.period s t (μ.period * span V + μ.width - w) (eIM μ V) (eCM μ t V) rfl
                (eCM_card hl hc hph hW V) (portXs V) (portYs V) a b * selectorCol (nativeNΛ (eIM μ V) (eCM μ t V) rfl (eCM_card hl hc hph hW V)) qq b))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (cutBm μ) (cutCm μ) ^ (span V + span V))) * W ∧
      GoodAt (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) Kq
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1) W) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hPr := pivot_A_prime hl hc hph hW
  have hZ := ord_pivot_top_good_local hl hc hph hW q hqw hqe
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * (μ.width : ℤ) - w) (by omega) (by omega)
    n (by rw [hn]; ring) q hqw hqe
  exact mask_budget_native_native hdat hr (span V) rfl (eCM_card hl hc hph hW V) hs0 hs ht0 ht hw0
    hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn hp hq
    (jtDet_zdeg_zero hr hv0 hv (pot_bm hdat hr) (pot_cm hdat hr))
    (O := localAtPrime _ hPr) (A := algebraMap Lambda (FractionRing Lambda)
      (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
    (fun x => by
      have : (x : FractionRing Lambda) =
          algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C x) := by
        rw [← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply ℚ Lambda (FractionRing Lambda)]
        exact (eq_ratCast (algebraMap ℚ (FractionRing Lambda)) x).symm
      rw [this]
      exact alg_mem_localAtPrime hPr _)
    (fun n _ => alg_mem_localAtPrime hPr _)
    q hqw hqt hZ Kq hKq

end maskNativeE

end SkewRibbonRecognition
