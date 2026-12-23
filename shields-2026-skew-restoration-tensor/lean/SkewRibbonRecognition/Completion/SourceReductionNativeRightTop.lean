-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionNativeRightTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionNativeRightMix
import SkewRibbonRecognition.Completion.SourceReductionNativeRightClear
import SkewRibbonRecognition.Completion.SourceReductionNativeChannelsE
import SkewRibbonRecognition.Completion.SourceReductionMainJet

/-!
# The leading form of the cleared native-right channel

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the cleared native-right channel `eNatRightX` of the actual source
`E = V ∘_μ J` has derivative with leading form divisible by `C^{2M}` and good at `A`
(`e_native_right_top`).  The coefficients `(BC)^{x} adj(G)(y₀, x)` of the port rows are jets of
weight `Σ 2 x_a - 2 x - Σ 2 y_b + 2 y₀` (`eRl_jet`, `Jet.adjugate`), so the combination of the rows
has the complementary weight `Σ 2 x_a - Σ 2 y_b + 2 y₀`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section nativeRightTop

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **Native-right channel of the actual source, cleared with its port-row coefficients.** -/
theorem e_native_right_top [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    (y0 : Fin (betaX V).card) (hy0 : portYs V y0 = 0) {qq : Fin (eIM μ V).card}
    (hq : pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) % 2 = 0) (Kq : ℕ)
    (hKq : ((2 * Kq : ℕ) : ℤ) = 2 * (span V : ℤ) + (∑ a, 2 * (portXs V a : ℤ)) -
      (∑ b, 2 * (portYs V b : ℤ)) -
      pot μ.period μ.width ((eIM μ V).orderEmbOfFin rfl qq) - 2 * L0) :
    ∃ W : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (eNatRightX hl hc hph hW (V := V) (μ.period * span V + μ.width - w) y0 qq))) =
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
  have hM : ∀ a b, Jet (pivW μ.period μ.width) (dh n)
      (2 * (portXs V a : ℤ) - 2 * (portYs V b : ℤ)) (2 * L0 + 2)
      (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t
        (portXs V) (portYs V) a b) := fun a b =>
    coarseGm_jet hdat hs0 hs hsB ht0 ht htC (portXs V) (portYs V) hL
      (e := 2 * (μ.width : ℤ) - w) (by omega) n (by rw [hn]; ring) a b
  have hcw : ∀ x, Jet (pivW μ.period μ.width) (dh n)
      (0 + ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y0 : ℤ)))) (2 * L0 + 2)
      (eRl μ t V x * (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ)
        s t (portXs V) (portYs V))) y0 x) := fun x =>
    (eRl_jet hl hc hph hW hw0 hwv hL n hn _ x).mul
      (Jet.adjugate _ (fun a => 2 * (portXs V a : ℤ)) (fun b => 2 * (portYs V b : ℤ)) hM y0 x)
  have hmain := mask_budget_native_right_mix hdat hr (span V) rfl (eCM_card hl hc hph hW V)
    hs0 hs ht0 ht hw0 hwv (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn
    (cw := fun x => eRl μ t V x * (adjugate (coarseGm μ.period (cutBp μ) (cutBm μ) (cutCp μ t)
        (cutCm μ) s t (portXs V) (portYs V))) y0 x)
    (wt := fun x => 0 + ((∑ a, 2 * (portXs V a : ℤ) - 2 * (portXs V x : ℤ)) -
          (∑ b, 2 * (portYs V b : ℤ) - 2 * (portYs V y0 : ℤ))))
    (β := (∑ a, 2 * (portXs V a : ℤ)) - ∑ b, 2 * (portYs V b : ℤ) + 2 * (portYs V y0 : ℤ))
    (δ := 2 * L0 + 2) (by omega) hcw (fun x => by ring) hq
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
    q hqw hqt hZ Kq (by rw [hKq, hy0]; push_cast; ring)
  unfold eNatRightX eNatRightInner
  exact hmain

end nativeRightTop

end SkewRibbonRecognition
