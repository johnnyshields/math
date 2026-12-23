-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/WholeCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/WholeCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/WholeCap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.LastBand
import SkewRibbonPeriod.Empty.ExitOne
import SkewRibbonPeriod.Aligned.Conormal.Compensator
import SkewRibbonPeriod.Empty.SeamWords

/-!
# The whole-parent cap product on the last open band

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the fine
side of `eq:whole-cap-product`:
`[z^t] g_F g_{F*} = ∂_{h_{N_F - t}} s_F / ∂_{h_{N_F}} s_F = ∂_{h_{Kq+u-t}} y_K / c_K`.

Let `Φ_η(s_C) = 𝓝 S` with `𝓝` below the period, `C` connected of span `K`, and `S = s_F` the
function of a profile with top label `N_F = Kq + u`.  The top cofactor `∂_{h_{N_F}} S` is fixed on
the last open band (`last_band_top_fixed`), so the gradient of the normalized function
`f = S / ∂_{h_{N_F}} S` there is `∂_{h_s} S / ∂_{h_{N_F}} S`, and `eq:gradient-product` reads it as
the coefficient of `z^{N_F - s}` in the product `R L` of the two endpoint coframes of `F`
(`coframe_coeff_of_fixed`).  The last-band ratio then identifies it with the native ratio of
`y_K = Φ_η(h_K)` (`whole_cap_fine`).

`whole_cap_product` compares the whole parent `C ∘_η U` with the row probe `Row_K ∘_η U`, whose
endpoint coframes are the native window coframes `g_{U,±}` on the last band.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **The endpoint coframe product of a profile at a label where its top cofactor is fixed.**
`[z^{N - s}] (R L) · ∂_{h_N} s_P = ∂_{h_s} s_P`, read in the fraction field. -/
theorem coframe_coeff_of_fixed {n : ℕ} (P : Profile n) (top : ℕ+)
    (htop : ((top : ℕ) : ℤ) = P.xi 0) (s : ℕ+) (hsN : ((s : ℕ) : ℤ) ≤ P.xi 0)
    (hfix : pderiv s (pderiv top P.schur) = 0) :
    (srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) *
        srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff (P.xi 0 - s).toNat *
      iota (pderiv top P.schur) = iota (pderiv s P.schur) := by
  have hR : ((top : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n) := by rw [P.zeta_last]; omega
  have hκc : pderiv top P.schur = (-1 : Lambda) ^ n *
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := pderiv_schur_top P top hR
  have hκ := kappa_ne_zero_profile P
  have e := iota_det_eq P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last
    (fun k => by have := P.xi_sub_zeta k; have := P.r_pos k; omega) hκ
  rw [← schur_eq_det_jtMatrix, ← hκc] at e
  have hg := congrArg (gradK s) e
  have hfixK : gradK s (iota (pderiv top P.schur)) = 0 := by
    rw [PivotSystem.gradK_iota, hfix, map_zero]
  rw [PivotSystem.gradK_iota, derivation_mul_of_eq_zero _ hfixK] at hg
  have hC : ∀ j, 0 ≤ (P.zeta ∘ Fin.castSucc) j := fun j => by
    have := P.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc j))
    rw [P.zeta_last] at this
    exact this
  have hI : ∀ i, (P.xi ∘ Fin.succ) i ≤ P.xi 0 := fun i =>
    (P.xi_strictAnti (Fin.succ_pos i)).le
  rw [gradient_product _ _ _ hκ hC hI s hsN] at hg
  rw [hg, mul_comm]

/-- **`eq:whole-cap-product`, fine side.**  On the last open band `(K - 1) q + u < s ≤ K q + u`,
`s ≥ q`, of a whole parent `S` with `Φ_η(s_C) = 𝓝 S`, the endpoint coframe product of `S` satisfies
`[z^{N_F - s}] (R L) · c_K = ∂_{h_s} y_K`, where `y_K = Φ_η(h_K)` and `c_K = ∂_{h_{N_F}} y_K`. -/
theorem whole_cap_fine {η : MarkedInner} (hη : η.IsLegal) {C : Diagram} (hC : IsConnectedSkew C)
    (K : ℕ+) (hK : (K : ℕ) = span C) {N : Lambda} (hN0 : N ≠ 0)
    (hN : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat}) {n : ℕ} (P : Profile n)
    (hS : compositionMap η (cellSchur C) = N * P.schur)
    (htop : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) = P.xi 0)
    {s : ℕ+} (hqs : η.period.toNat ≤ (s : ℕ))
    (hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s)
    (hs2 : (s : ℕ) ≤ (K : ℕ) * η.period.toNat + η.width) :
    (srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) *
        srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff (P.xi 0 - s).toNat *
      iota (pderiv (pv (periodPNat η hη) η.width K) (compositionMap η (X K))) =
      iota (pderiv s (compositionMap η (X K))) := by
  set top := pv (periodPNat η hη) η.width K with htopdef
  have htops : (s : ℕ) ≤ top := by rw [htopdef, pv_coe, periodPNat_coe]; exact hs2
  have hfix := last_band_top_fixed hη hC K hK hN0 hN hS hqs hs1 hs2
  have hco := coframe_coeff_of_fixed P top htop s (by omega) hfix
  have hrat := last_band_ratio hη hC K hK hN0 hN hS hqs hs1 hs2
  have hκ0 : iota (pderiv top P.schur) ≠ 0 := by
    have hR : ((top : ℕ) : ℤ) = P.xi 0 - P.zeta (Fin.last n) := by rw [P.zeta_last]; omega
    rw [pderiv_schur_top P top hR]
    refine (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_)
    exact kappa_ne_zero_profile P
  apply mul_right_cancel₀ hκ0
  have h2 := congrArg iota hrat
  simp only [map_mul] at h2
  linear_combination iota (pderiv top (compositionMap η (X K))) * hco + h2

/-- The fresh pivot coefficient `c_K = ∂_{h_{Kq+u}} Φ_η(h_K)` is nonzero. -/
theorem pivot_coeff_ne_zero {η : MarkedInner} (hη : η.IsLegal) (K : ℕ+) :
    pderiv (pv (periodPNat η hη) η.width K) (compositionMap η (X K)) ≠ 0 := by
  obtain ⟨c, d, hc0, hcl, hd, -, -, hform⟩ := compositionMap_primitive_form hη
  have hc : pderiv (pv (periodPNat η hη) η.width K) (c K) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' (hcl K)
    simp only [Set.mem_ofPred_eq, not_lt, pv_coe]
    nlinarith [K.pos]
  have hdt : pderiv (pv (periodPNat η hη) η.width K) (d K) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' (hd K)
    simp
  rw [hform, aeval_X, map_add, Derivation.leibniz, hc, pderiv_X_self, hdt]
  simpa using hc0 K

/-- **`eq:whole-cap-product`.**  For a legal fine mark `η` and a connected outer `C` of span
`K`, the endpoint coframe products of the whole parent `C ∘_η U` and of the row probe
`Row_K ∘_η U` agree in every coefficient `z^t` read from the last open band
`(K - 1) q + u < N - t ≤ N`, `N - t ≥ q`, where `N = K q + u` is their common top label. -/
theorem whole_cap_product {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) (K : ℕ+) (hK : (K : ℕ) = span C) {s : ℕ+}
    (hqs : η.period.toNat ≤ (s : ℕ)) (hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s)
    (hs2 : (s : ℕ) ≤ (K : ℕ) * η.period.toNat + η.width) :
    let Pf := (cellProfile (η.compose C)).2
    let Pr := (cellProfile (η.compose (rowCells 0 (K : ℤ)))).2
    Pf.xi 0 = Pr.xi 0 ∧
    (srcR (Pf.xi ∘ Fin.succ) (Pf.zeta ∘ Fin.castSucc) *
        srcL (Pf.xi ∘ Fin.succ) (Pf.zeta ∘ Fin.castSucc) (Pf.xi 0)).coeff (Pf.xi 0 - s).toNat =
      (srcR (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) *
        srcL (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) (Pr.xi 0)).coeff (Pr.xi 0 - s).toNat := by
  intro Pf Pr
  have hKz : (0 : ℤ) < (K : ℕ) := by exact_mod_cast K.pos
  have hRow : IsConnectedSkew (rowCells 0 (K : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast K.pos)
  have hRK : (K : ℕ) = span (rowCells 0 (K : ℤ)) := by
    rw [SkewMarkedFactor.span_rowCells']
  have hGc := hη.isConnectedSkew_compose hC
  have hGr := hη.isConnectedSkew_compose hRow
  have hq0 := hη.period_pos
  have htopf : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) = Pf.xi 0 := by
    rw [← span_eq_xi_zero hGc, MarkedInner.span_compose hC hη, pv_coe, periodPNat_coe, ← hK]
    push_cast; rw [Int.toNat_of_nonneg hq0.le]
  have htopr : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) = Pr.xi 0 := by
    rw [← span_eq_xi_zero hGr, MarkedInner.span_compose hRow hη, pv_coe, periodPNat_coe, ← hRK]
    push_cast; rw [Int.toNat_of_nonneg hq0.le]
  have hSf : compositionMap η (cellSchur C) = fullNormalizer η C * Pf.schur := by
    rw [compositionMap_cellSchur hη hC, cellSchur_of_isConnectedSkew hGc]
  have hSr : compositionMap η (cellSchur (rowCells 0 (K : ℤ))) =
      fullNormalizer η (rowCells 0 (K : ℤ)) * Pr.schur := by
    rw [compositionMap_cellSchur hη hRow, cellSchur_of_isConnectedSkew hGr]
  have ef := whole_cap_fine hη hC K hK (fullNormalizer_ne_zero hη C)
    (fullNormalizer_mem_supported hη C) Pf hSf htopf hqs hs1 hs2
  have er := whole_cap_fine hη hRow K hRK (fullNormalizer_ne_zero hη _)
    (fullNormalizer_mem_supported hη _) Pr hSr htopr hqs hs1 hs2
  refine ⟨htopf.symm.trans htopr, ?_⟩
  have hc0 : iota (pderiv (pv (periodPNat η hη) η.width K) (compositionMap η (X K))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 (pivot_coeff_ne_zero hη K)
  exact mul_right_cancel₀ hc0 (ef.trans er.symm)

end SkewRibbonPeriod
