-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudgetE.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudgetE.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudgetE.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget2

/-!
# The normalized mask budget of the actual source

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget", `rt:principal-mask-budget`): for the actual source `E = V ∘_μ J` of an ordinary finer,
the part of exact `f`-weight `q + d` of the compensated derivative along the tag
`t_* = r L₀ + 2v - w` of the cleared restoration kernel in the pivot coordinates is `C^{2M}` times
a polynomial `W` with `[f^ν] W ∈ A^{|ν|} C^{-(q+d)} 𝒪_A` (`e_mask_budget_cleared`), where `𝒪_A` is
the local ring at the prime `A = s_W`, `d = M - L₀`, `q = X_x - Y_y`.  No relation between `A` and
`C` is used.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section maskE

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty) {V : Diagram} (hV : IsConnectedSkew V)

include hl hc hph hW hV in
/-- **`rt:principal-mask-budget`, for the actual source.** -/
theorem e_mask_budget_cleared [CharZero (FractionRing Lambda)] {w : ℤ} (hw0 : 0 ≤ w)
    (hwv : w < μ.width) {L0 : ℤ} (hL : 0 < L0) (n : ℕ+)
    (hn : (n : ℤ) = μ.period * L0 + 2 * μ.width - w)
    (q : Fin (span V) → MvPolynomial (Fin (span V)) (FractionRing Lambda))
    (hqw : ∀ j : Fin (span V), WDeg (wPiv (M := span V)) (wPiv j) (q j))
    (hqe : ∀ j : Fin (span V), MvPolynomial.aeval q
      (coord (fun i : Fin (span V) => pivIdx μ.period μ.width i)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((j : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X j)
    (x y : Fin (betaX V).card) (Kq : ℕ)
    (hKq : (Kq : ℤ) = span V + portXs V x - portYs V y - L0) :
    ∃ W' : MvPolynomial (Fin (span V)) (FractionRing Lambda),
      ztop (wPiv (M := span V)) ((2 * Kq : ℕ) : ℤ)
          (dD n (substΨ (fun j : Fin (span V) => pivIdx μ.period μ.width j) q
            (eKernelNum hl hc hph hW (V := V) (μ.period * span V + μ.width - w) x y))) =
        MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (cutBm μ) (cutCm μ) ^ (2 * span V))) * W' ∧
      GoodAt (localAtPrime (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))
          (pivot_A_prime hl hc hph hW))
        (algebraMap Lambda (FractionRing Lambda)
          (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
        (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) Kq
        (MvPolynomial.rename (fun i : Fin (span V) => (i : ℕ) + 1) W') := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨hs0, hs, hsB, ht0, ht, htC⟩ := eHyps hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hPr := pivot_A_prime hl hc hph hW
  have hZ := ord_pivot_top_good_local hl hc hph hW q hqw hqe
  have hqt := ord_tag_bound hl hc hph hW hL (e := 2 * (μ.width : ℤ) - w) (by omega) (by omega)
    n (by rw [hn]; ring) q hqw hqe
  unfold eKernelNum
  exact mask_budget_cleared hdat hr (span V) rfl (eCM_card hl hc hph hW V) hs0 hs ht0 ht hw0 hwv
    (fun a => portXs_le hV a) (fun b => portYs_le hV b) n L0 hL hn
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
    (jtDet_zdeg_zero hr hv0 hv (pot_bm hdat hr) (pot_cm hdat hr))
    q hqw hqt hZ x y Kq hKq

end maskE

end SkewRibbonRecognition
