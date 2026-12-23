-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/LastBand.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/LastBand.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/LastBand.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FreshPrimitive
import SkewRibbonPeriod.Aligned.PivotLow
import SkewRibbonPeriod.Faithful.TopVariable

/-!
# The last open band of a fine composite

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`), the fine
side of `eq:whole-cap-product`: "Differentiate the whole-parent image above at a raw label in its
last open `q`-band.  Earlier selected images use smaller labels, and later pivots exceed `N_F`, so
only `y_K` contributes."

Let `Φ_η(s_C) = 𝓝 S` with `𝓝` below the period, `C` connected of span `K`, and `s` a raw label with
`q ≤ s`, `(K-1)q + u < s ≤ Kq + u`.  Then
`∂_{h_{Kq+u}} y_K · ∂_{h_s} S = ∂_{h_s} y_K · ∂_{h_{Kq+u}} S`, where `y_K = Φ_η(h_K)`: the ratio
`∂_s S / ∂_{Kq+u} S` is the native ratio `∂_s y_K / c_K` (`last_band_ratio`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- The fine row map sends a polynomial in `h_j`, `j < K`, to one in labels below `s` whenever
`(K-1)q + u < s` and `q ≤ s`. -/
theorem compositionMap_mem_below {η : MarkedInner} (hη : η.IsLegal) {K : ℕ} {s : ℕ}
    (hqs : η.period.toNat ≤ s) (hs : (K - 1) * η.period.toNat + η.width < s) {f : Lambda}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < K}) :
    compositionMap η f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s} := by
  obtain ⟨c, d, -, hc, hd, -, -, hform⟩ := compositionMap_primitive_form hη
  rw [hform]
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq] at hj
    rw [aeval_X]
    have hpj : ((pv (periodPNat η hη) η.width j : ℕ+) : ℕ) < s := by
      rw [pv_coe, periodPNat_coe]
      have : (j : ℕ) * η.period.toNat ≤ (K - 1) * η.period.toNat :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_
    · refine supported_mono (fun k hk => ?_) (hc j)
      simp only [Set.mem_ofPred_eq, periodPNat_coe] at hk ⊢; omega
    · exact (X_mem_supported (R := ℚ)).2 (by simpa using hpj)
    · refine supported_mono (fun k hk => ?_) (hd j)
      simp only [Set.mem_ofPred_eq] at hk ⊢
      have : (k : ℕ) < (pv (periodPNat η hη) η.width j : ℕ) := hk
      omega
  | algebraMap a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ a
  | add f g _ _ hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact Subalgebra.mul_mem _ hf hg

theorem pderiv_eq_zero_of_mem_below {f : Lambda} {s : ℕ} (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s})
    {m : ℕ+} (hm : s ≤ (m : ℕ)) : pderiv m f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  apply notMem_vars_of_mem_supported' hf
  simp only [Set.mem_ofPred_eq, not_lt]; exact hm

/-- On the last open band, every derivative of `S` is the same low multiple of the derivative of
`y_K = Φ_η(h_K)`: `𝓝 ∂_m S = Φ_η(c) ∂_m y_K` for `m ≥ s`, with `Φ_η(c)` using labels below `s`. -/
theorem last_band_core {η : MarkedInner} (hη : η.IsLegal) {C : Diagram} (hC : IsConnectedSkew C)
    (K : ℕ+) (hK : (K : ℕ) = span C) {N S : Lambda}
    (hN : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hS : compositionMap η (cellSchur C) = N * S) {s : ℕ+} (hqs : η.period.toNat ≤ (s : ℕ))
    (hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s) :
    ∃ a : Lambda, a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s} ∧ ∀ m : ℕ+, (s : ℕ) ≤ m →
      N * pderiv m S = a * pderiv m (compositionMap η (X K)) := by
  obtain ⟨c, r, hc, hr, -, hdec⟩ := cellSchur_top_decomp hC K hK
  have hsm := cellSchur_mem_smallGens hC.1
  -- `c` and `r` use only `h_j`, `j < K`
  have hlowK : ∀ f : Lambda, f ∈ supported ℚ {k : ℕ+ | k ≠ K} →
      f ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ span C} → f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < K} := by
    intro f h1 h2
    rw [mem_supported] at h1 h2 ⊢
    intro k hk
    have a := h1 hk; have b := h2 hk
    simp only [Set.mem_ofPred_eq] at a b ⊢
    have : (k : ℕ) ≠ K := fun e => a (PNat.eq e)
    omega
  have hcs : c ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ span C} := by
    have hd : pderiv K (cellSchur C) = c := by
      rw [hdec, map_add, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars
        (notMem_vars_of_mem_supported hc), pderiv_eq_zero_of_notMem_vars
        (notMem_vars_of_mem_supported hr), pderiv_X_self]
      simp
    rw [← hd]
    exact pderiv_mem_supported hsm
  have hrs : r ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ span C} := by
    have : r = cellSchur C - c * X K := by rw [hdec]; ring
    rw [this]
    refine Subalgebra.sub_mem _ hsm (Subalgebra.mul_mem _ hcs ?_)
    exact (X_mem_supported (R := ℚ)).2 (by simp [hK])
  have hΦc := compositionMap_mem_below hη hqs hs1 (hlowK c hc hcs)
  have hΦr := compositionMap_mem_below hη hqs hs1 (hlowK r hr hrs)
  have himg : compositionMap η (cellSchur C) =
      compositionMap η c * compositionMap η (X K) + compositionMap η r := by
    rw [hdec, map_add, map_mul]
  have hNlow : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s} :=
    supported_mono (fun k hk => by simp only [Set.mem_ofPred_eq] at hk ⊢; omega) hN
  refine ⟨compositionMap η c, hΦc, fun m hm => ?_⟩
  have e := congrArg (pderiv m) hS
  rw [himg, map_add, Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_mem_below hΦc hm, pderiv_eq_zero_of_mem_below hΦr hm,
    pderiv_eq_zero_of_mem_below hNlow hm] at e
  simp only [smul_eq_mul, mul_zero, add_zero] at e
  exact e.symm

/-- **The last-band ratio.** -/
theorem last_band_ratio {η : MarkedInner} (hη : η.IsLegal) {C : Diagram} (hC : IsConnectedSkew C)
    (K : ℕ+) (hK : (K : ℕ) = span C) {N S : Lambda} (hN0 : N ≠ 0)
    (hN : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hS : compositionMap η (cellSchur C) = N * S) {s : ℕ+} (hqs : η.period.toNat ≤ (s : ℕ))
    (hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s)
    (hs2 : (s : ℕ) ≤ (K : ℕ) * η.period.toNat + η.width) :
    pderiv (pv (periodPNat η hη) η.width K) (compositionMap η (X K)) * pderiv s S =
      pderiv s (compositionMap η (X K)) * pderiv (pv (periodPNat η hη) η.width K) S := by
  set top := pv (periodPNat η hη) η.width K with htop
  have htops : (s : ℕ) ≤ top := by rw [htop, pv_coe, periodPNat_coe]; exact hs2
  obtain ⟨a, -, hd1⟩ := last_band_core hη hC K hK hN hS hqs hs1
  have e1 := hd1 s le_rfl
  have e2 := hd1 top htops
  apply mul_left_cancel₀ hN0
  linear_combination pderiv top (compositionMap η (X K)) * e1 -
    pderiv s (compositionMap η (X K)) * e2

/-- **The top cofactor is fixed on the last open band**: `∂_{h_s} ∂_{h_{Kq+u}} S = 0`. -/
theorem last_band_top_fixed {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) (K : ℕ+) (hK : (K : ℕ) = span C) {N S : Lambda} (hN0 : N ≠ 0)
    (hN : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat})
    (hS : compositionMap η (cellSchur C) = N * S) {s : ℕ+} (hqs : η.period.toNat ≤ (s : ℕ))
    (hs1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s)
    (hs2 : (s : ℕ) ≤ (K : ℕ) * η.period.toNat + η.width) :
    pderiv s (pderiv (pv (periodPNat η hη) η.width K) S) = 0 := by
  set top := pv (periodPNat η hη) η.width K with htop
  have htops : (s : ℕ) ≤ top := by rw [htop, pv_coe, periodPNat_coe]; exact hs2
  obtain ⟨a, ha, hd1⟩ := last_band_core hη hC K hK hN hS hqs hs1
  obtain ⟨c, d, -, hc, hd, -, -, hform⟩ := compositionMap_primitive_form hη
  have hy : compositionMap η (X K) = c K * X top + d K := by rw [hform, aeval_X]
  have hcs : c K ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s} :=
    supported_mono (fun k hk => by simp only [Set.mem_ofPred_eq, periodPNat_coe] at hk ⊢; omega)
      (hc K)
  have hdtop : pderiv top (d K) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' (hd K)
    simp [htop]
  have hct : pderiv top (c K) = 0 := pderiv_eq_zero_of_mem_below hcs htops
  have hyt : pderiv top (compositionMap η (X K)) = c K := by
    rw [hy, map_add, Derivation.leibniz, hct, pderiv_X_self, hdtop]
    simp
  have e := congrArg (pderiv s) (hd1 top htops)
  have hNlow : N ∈ supported ℚ {k : ℕ+ | (k : ℕ) < s} :=
    supported_mono (fun k hk => by simp only [Set.mem_ofPred_eq] at hk ⊢; omega) hN
  rw [hyt, Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_mem_below hNlow le_rfl,
    pderiv_eq_zero_of_mem_below ha le_rfl, pderiv_eq_zero_of_mem_below hcs le_rfl] at e
  simp only [smul_eq_mul, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_left hN0

end SkewRibbonPeriod
