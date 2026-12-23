-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBudgetOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionBudgetGood
import SkewRibbonRecognition.Completion.SourceReductionWeightOrd

/-!
# The pivot budget at an ordinary finer

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, equation
`rt:principal-pivot-budget`, first bound).  At an ordinary finer with the triangular raw pivots
`z_k = h_{rk+v}`, any solution `q` of `G_k = A f_k` of weight `deg_f z_k ≤ k` (as produced by
`pivot_coordinates`) has top parts `Z_k = Top_k z_k` of budget `A^{|ν|} C^{-k} O`
(`ord_pivot_top_good`): `A = s_W` is the marked source determinant, `C` the private determinant,
and `O` any subring containing `ℚ`, the spectator letters, and the units `a_k / C^k`.  The
statement never uses a relation between `A` and `C`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp SkewGluing SkewRibbonRecognition.Comparison

section ordBudget

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW in
/-- **The first bound of `rt:principal-pivot-budget`, at an ordinary finer.** -/
theorem ord_pivot_top_good [CharZero (FractionRing Lambda)] {M : ℕ}
    {O : Subring (FractionRing Lambda)} (hQ : ∀ x : ℚ, (x : FractionRing Lambda) ∈ O)
    (hsp : ∀ n : ℕ+, pivW μ.period μ.width n = 0 →
      algebraMap Lambda (FractionRing Lambda) (MvPolynomial.X n) ∈ O)
    (hunit : ∀ k : Fin M,
      algebraMap Lambda (FractionRing Lambda)
          (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
            ((k : ℕ) + 1)) /
        algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ)) ^ ((k : ℕ) + 1) ∈ O ∧
      (algebraMap Lambda (FractionRing Lambda)
          (pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
            ((k : ℕ) + 1)) /
        algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ)) ^ ((k : ℕ) + 1))⁻¹ ∈ O)
    (q : Fin M → MvPolynomial (Fin M) (FractionRing Lambda))
    (hqw : ∀ k : Fin M, WDeg (wPiv (M := M)) (wPiv k) (q k))
    (hqe : ∀ k : Fin M, MvPolynomial.aeval q
      (coord (fun j : Fin M => pivIdx μ.period μ.width j)
        (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))) =
      MvPolynomial.C (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)))) * MvPolynomial.X k) :
    ∀ k : Fin M, GoodAt O
      (algebraMap Lambda (FractionRing Lambda)
        (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))))
      (algebraMap Lambda (FractionRing Lambda) (jtDet hh (cutBm μ) (cutCm μ))) ((k : ℕ) + 1)
      (MvPolynomial.rename (fun i : Fin M => (i : ℕ) + 1)
        (ztop (wPiv (M := M)) (wPiv k) (q k))) := by
  obtain ⟨hr, hv0, hv⟩ := ord_bounds hl hc hph hW
  obtain ⟨h0s, hsv', hsB, h0t, htv', htC⟩ := eHyps hl hc hph hW
  obtain ⟨hv1, h01⟩ := pivot_ord_ends hl hc hph hW
  have hdat := ordinaryNativeData hl hc hph hW
  have hpv : ∀ k : Fin M, (((pivIdx μ.period μ.width k : ℕ+) : ℕ) : ℤ) =
      μ.period * (((k : ℕ) + 1 : ℕ) : ℤ) + μ.width := fun k => by
    rw [pivIdx_coe hr hv0]; push_cast; ring
  have hex : ∀ k : Fin M, ∃ Ψl : Lambda,
      ztop (pivW μ.period μ.width) (2 * (((k : ℕ) + 1 : ℕ) : ℤ))
          (insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1)) =
        pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
            ((k : ℕ) + 1) * hh ((pivIdx μ.period μ.width k : ℕ+) : ℤ) +
          jtDet hh (cutBm μ) (cutCm μ) ^ ((k : ℕ) + 1) * Ψl ∧
      ztop (pivW μ.period μ.width) (2 * (((k : ℕ) + 1 : ℕ) : ℤ)) Ψl = Ψl ∧
      ∀ j : ℕ, (k : ℕ) + 1 ≤ j → ∀ m : ℕ+, (m : ℤ) = μ.period * j + μ.width → dh m Ψl = 0 :=
    fun k => by
      have := top_insG hdat hsB htC h0s hsv' h0t htv' ((k : ℕ) + 1) (by omega)
        (ordWidth hl hc hph hW) rfl hv1 h01 (eHB hl hc hph hW) (eHC hl hc hph hW)
        (pivIdx μ.period μ.width k) (hpv k)
      exact this
  choose Ψ hΨ using hex
  have hC' : jtDet hh (cutBm μ) (cutCm μ) ≠ 0 := by
    intro h
    apply eHC hl hc hph hW
    rw [jtDet_hΛ_eq, h, map_zero]
  exact pivot_top_good hr hv0 hv hQ hsp
    (fun k => insG hh μ.period (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t ((k : ℕ) + 1))
    (fun k => pivotCoeff (cutBp μ) (cutBm μ) (cutCp μ t) (cutCm μ) s t (ordWidth hl hc hph hW)
      ((k : ℕ) + 1))
    Ψ (jtDet hh (cutBm μ) (cutCm μ)) (jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t))) hC'
    (fun k => by
      have := insG_zdeg hdat h0s hsv' h0t htv' hsB htC ((k : ℕ) + 1)
      exact this)
    (fun k => (hΨ k).1)
    (fun k => pivotCoeff_zdeg hdat h0s hsv' h0t htv' (ordWidth hl hc hph hW) rfl ((k : ℕ) + 1))
    (jtDet_zdeg_zero hr hv0 hv (pot_bm hdat hr) (pot_cm hdat hr))
    (fun k => ord_coeff_ne_zero hl hc hph hW ((k : ℕ) + 1))
    (fun k => (hΨ k).2.1) (fun k => (hΨ k).2.2) hunit q hqw hqe

end ordBudget

end SkewRibbonRecognition
