-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/WeightedPeeling.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/WeightedPeeling.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/WeightedPeeling.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.RibbonDerivative
import SkewRibbonPeriod.Empty.RowCount
import SkewRibbonPeriod.Empty.Defs
import SkewMarkedFactor.WeightedOperator
import SkewMarkedFactor.Covariance

/-!
# Weighted peeling at an empty mark

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `lem:weighted-peeling`).

For a connected inner `X` of span `d` and a ribbon `T` of `m ≥ 2` cells with the horizontal empty
mark, composition covariance at offset `θ = 0` and the ribbon derivative
`V_{m-1} s_T = (-1)^{rows T - 1} h_1` give
`V_{(m-1)d} s_{T ∘ X} = d ξ^{m-1} (-1)^{rows T - 1} s_X`, `ξ = δ_d s_X`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial

theorem wDeriv_eq_weightDer {k : ℕ} (hk : 1 ≤ k) :
    (SkewMarkedFactor.wDeriv k : Derivation ℚ Lambda Lambda) =
      (weightDer k : Derivation ℚ SkewJacobiNegative.CompleteRing SkewJacobiNegative.CompleteRing) := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [SkewMarkedFactor.wDeriv_X, weightDer_X, hh_eq_complete, MvPolynomial.smul_eq_C_mul]
  push_cast; rfl

theorem compose_singleton_emptyMark (X : Diagram) :
    (emptyMarkH X).compose {((0 : ℤ), (0 : ℤ))} = X := by
  unfold MarkedInner.compose
  have hne : ({((0 : ℤ), (0 : ℤ))} : Diagram) ≠ ∅ := by simp
  rw [if_neg hne]
  have hf : ({((0 : ℤ), (0 : ℤ))} : Diagram).filter ((emptyMarkH X).SameRibbon {(0, 0)}) = ∅ := by
    apply Finset.filter_false_of_mem
    intro d _ h
    have := h.2
    simp [emptyMarkH] at this
  rw [hf]
  have : SkewGluing.translate (((emptyMarkH X).origin {(0, 0)} (0, 0))) X = X := by
    have h0 : (emptyMarkH X).origin {(0, 0)} (0, 0) = 0 := by
      simp [MarkedInner.origin, emptyMarkH, content, eCell]
    rw [h0]; exact SkewGluing.translate_zero
  simpa [emptyMarkH] using this

theorem fullNormalizer_empty_ribbon {X T : Diagram} (hT : GaugeExample.IsRibbon T) :
    SkewMarkedFactor.fullNormalizer (emptyMarkH X) T = 1 := by
  have hcase : (emptyMarkH X).case = .a := rfl
  have hso : SkewMarkedFactor.signExponent (emptyMarkH X) T = 0 :=
    SkewMarkedFactor.signExponent_ordinary (by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hcase]) T
  have hcard : T.card = span T := by
    unfold span contents
    exact (Finset.card_image_of_injOn
      (fun a ha b hb h => IsRibbon.content_injOn hT ha hb h)).symm
  unfold SkewMarkedFactor.fullNormalizer SkewMarkedFactor.normalizationFactor
    SkewMarkedFactor.normalizerRow SkewMarkedFactor.normalizerColumn
    SkewMarkedFactor.normalizerDiagonal
  rw [hso]
  have hW : (emptyMarkH X).W = ∅ := rfl
  rw [hW, Plan.EsDiff.hatMarkFin_empty hW, cellSchur_empty, hcard]
  simp

theorem period_emptyMarkH {X : Diagram} (hX : IsConnectedSkew X) :
    (emptyMarkH X).period = (span X : ℤ) := by
  have hne := hX.2.1
  change content (vH X) = (span X : ℤ)
  unfold vH
  rw [content_add, MarkedInner.content_sub, content_ne hne, content_sw hne,
    span_eq_of_isConnectedSkew hX]
  simp [content]

/-- **`lem:weighted-peeling`.**  For a connected inner `X` of span `d` and a ribbon `T` of
`m ≥ 2` cells, `V_{(m-1)d} s_{T ∘ X} = d ξ^{m-1} (-1)^{rows T - 1} s_X`, `ξ = δ_d s_X`. -/
theorem weighted_peeling {X T : Diagram} (hX : IsConnectedSkew X) (hT : GaugeExample.IsRibbon T)
    (hm : 2 ≤ T.card) :
    SkewMarkedFactor.wDeriv ((T.card - 1) * span X) (cellSchur ((emptyMarkH X).compose T)) =
      C ((span X : ℕ) : ℚ) * (pDeriv (span X) (cellSchur X)) ^ (T.card - 1) *
        ((-1 : Lambda) ^ (numRows T - 1) * cellSchur X) := by
  set η := emptyMarkH X with hη
  have hleg : η.IsLegal := emptyMarkH_isLegal hX
  have hca : η.case = .a := rfl
  have hord : η.IsOrdinary := by
    unfold MarkedInner.IsOrdinary AttachCase.IsMixed; simp [hca]
  have hper : η.period.toNat = span X := by
    rw [hη, period_emptyMarkH hX]; simp
  obtain ⟨-, hcov, -, -⟩ := SkewMarkedFactor.ordinary_covariance hleg hord
  have h1 := hcov (T.card - 1) (by omega) (cellSchur T)
  have hRO : SkewMarkedFactor.readoutMap η = SkewMarkedFactor.compositionMap η := by
    unfold SkewMarkedFactor.readoutMap; simp [hca]
  have hθ : SkewMarkedFactor.readoutOffset η = 0 := by
    unfold SkewMarkedFactor.readoutOffset
    simp only [hca]
    exact SkewMarkedFactor.ordTheta_eq_zero_empty ⟨hleg, rfl⟩
  rw [hRO, hθ, hper] at h1
  have hTc := hT.1
  rw [SkewMarkedFactor.compositionMap_cellSchur hleg hTc,
    fullNormalizer_empty_ribbon hT, one_mul] at h1
  rw [h1]
  have hmix : SkewMarkedFactor.mixedOp ((η.period : ℤ) : ℚ) (((0 : ℤ) : ℚ)) (T.card - 1)
      (cellSchur T) =
      C ((span X : ℕ) : ℚ) * SkewMarkedFactor.wDeriv (T.card - 1) (cellSchur T) := by
    rw [SkewMarkedFactor.mixedOp_apply, hη, period_emptyMarkH hX]; simp
  rw [hmix]
  have hrib : SkewMarkedFactor.wDeriv (T.card - 1) (cellSchur T) =
      (-1 : Lambda) ^ (numRows T - 1) * MvPolynomial.X 1 := by
    rw [wDeriv_eq_weightDer (by omega)]
    exact weightDer_cellSchur_ribbon hT hm
  rw [hrib, map_mul, map_mul, map_pow, map_neg, map_one]
  have hX1 : SkewMarkedFactor.compositionMap η (MvPolynomial.X 1) = cellSchur X := by
    have := SkewMarkedFactor.compositionMap_hPos η (n := 1) le_rfl
    rw [show hPos 1 = (MvPolynomial.X 1 : Lambda) from hPos_pnat 1] at this
    rw [this]
    simp [SkewMarkedFactor.normalizerRow]
    have e : rowCells 0 (1 : ℤ) = {((0 : ℤ), (0 : ℤ))} := by
      ext ⟨a, b⟩; simp [mem_rowCells]; omega
    rw [e, hη, compose_singleton_emptyMark]
  have hC : ∀ a : ℚ, SkewMarkedFactor.compositionMap η (C a) = C a := by
    intro a
    simp [SkewMarkedFactor.compositionMap, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hX1, hC]
  have hxi : SkewMarkedFactor.xi η = pDeriv (span X) (cellSchur X) := by
    unfold SkewMarkedFactor.xi; rw [hper]; rfl
  rw [hxi]
  ring

/-- **Cancellation after peeling** (`prop:empty-exit`, `μ ≥ 2`): if `T ∘ X` and `T' ∘ Y` have the
same skew Schur function, `T`, `T'` agree in cells and rows, `X`, `Y` agree in span and `ξ`, and
`ξ ≠ 0`, then `s_X = s_Y`. -/
theorem peeling_cancel {X Y T T' : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y)
    (hT : GaugeExample.IsRibbon T) (hT' : GaugeExample.IsRibbon T') (hm : 2 ≤ T.card)
    (hcard : T'.card = T.card) (hrows : numRows T' = numRows T) (hspan : span Y = span X)
    (hF : cellSchur ((emptyMarkH X).compose T) = cellSchur ((emptyMarkH Y).compose T'))
    (hxi : pDeriv (span Y) (cellSchur Y) = pDeriv (span X) (cellSchur X))
    (hxi0 : pDeriv (span X) (cellSchur X) ≠ 0) : cellSchur X = cellSchur Y := by
  have h1 := weighted_peeling hX hT hm
  have h2 := weighted_peeling hY hT' (hcard ▸ hm)
  rw [hspan] at hxi
  rw [hcard, hspan, ← hF, h1, hxi, hrows] at h2
  have hd : (C ((span X : ℕ) : ℚ) : Lambda) ≠ 0 := by
    have : 0 < span X := Finset.card_pos.mpr (hX.2.1.image _)
    simpa using this.ne'
  have hs : C ((span X : ℕ) : ℚ) * pDeriv (span X) (cellSchur X) ^ (T.card - 1) ≠ 0 :=
    mul_ne_zero hd (pow_ne_zero _ hxi0)
  have h3 := mul_left_cancel₀ hs h2
  have hu : ((-1 : Lambda) ^ (numRows T - 1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_left_cancel₀ hu h3

/-- The Schur function of a connected diagram involves no variable beyond its span. -/
theorem cellSchur_vars_le {X : Diagram} (hX : IsConnectedSkew X) :
    ∀ k ∈ (cellSchur X).vars, (k : ℕ) ≤ span X := by
  intro k hk
  by_contra hlt
  push Not at hlt
  rw [cellSchur_of_isConnectedSkew hX] at hk
  set P := (cellProfile X).2
  have hsp : (span X : ℤ) = P.xi 0 := by
    obtain ⟨v, hv⟩ := hX.exists_translate_cells
    have h1 := congrArg span hv
    rw [span_translate] at h1
    rw [h1]; exact Profile.span_cells _
  refine notMem_vars_of_mem_supported (L := k) ?_ hk
  rw [schur_eq_det_jtMatrix]
  refine det_mem_subalgebra _ _ fun i j => ?_
  refine hh_mem_supported _ k ?_
  have h1 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have h2 : 0 ≤ P.zeta j := P.zeta_nonneg j
  omega

/-- `δ_d` agrees with `∂_{h_d}` on polynomials in `h_1, …, h_d`. -/
theorem pDeriv_eq_pderiv {d : ℕ+} {f : Lambda} (hf : ∀ k ∈ f.vars, (k : ℕ) ≤ d) :
    pDeriv d f = pderiv d f := by
  refine derivation_eqOn_supported (s := {k : ℕ+ | (k : ℕ) ≤ d}) ?_ (mem_supported.mpr ?_)
  · intro k hk
    simp only [Function.comp_apply]
    rw [pDeriv_X, pderiv_X]
    have hk' : (k : ℕ) ≤ d := hk
    rcases Nat.lt_or_ge (k : ℕ) d with h | h
    · rw [hh_of_neg (by omega)]
      rw [Pi.single_apply, if_neg (by intro e; subst e; omega)]
    · have : k = d := PNat.eq (by omega)
      subst this
      simp
  · intro k hk
    exact hf k hk

theorem derivation_C_mul' (D : Derivation ℚ Lambda Lambda) (a : ℚ) (f : Lambda) :
    D (C a * f) = C a * D f := by
  have h : (C a : Lambda) = algebraMap ℚ Lambda a := by rw [MvPolynomial.algebraMap_eq]
  rw [Derivation.leibniz, h, Derivation.map_algebraMap]
  simp [smul_eq_mul]

/-- The numerator `Q_D = (-1)^{rows D - 1} s_D`. -/
noncomputable def QN (D : Diagram) : Lambda := (-1 : Lambda) ^ (numRows D - 1) * cellSchur D

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : Lambda) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := b), h]

/-- **`lem:weighted-peeling`, numerator form.**  For `d = span X` and a ribbon `T` of `m ≥ 2` cells,
`V_{(m-1)d} Q_{T∘X} = d (∂_{h_d} Q_X)^{m-1} Q_X`. -/
theorem weighted_peeling_Q {X T : Diagram} (hX : IsConnectedSkew X) (hT : GaugeExample.IsRibbon T)
    (hm : 2 ≤ T.card) (d : ℕ+) (hd : (d : ℕ) = span X) :
    SkewMarkedFactor.wDeriv ((T.card - 1) * span X) (QN ((emptyMarkH X).compose T)) =
      C ((span X : ℕ) : ℚ) * (pderiv d (QN X)) ^ (T.card - 1) * QN X := by
  have hpeel := weighted_peeling hX hT hm
  have hrow := numRows_compose_empty_ribbon (ω := emptyMarkH X) hX ⟨rfl, rfl, rfl⟩ hT
  have hXpos : 1 ≤ numRows X := by
    unfold numRows; exact Finset.card_pos.mpr (hX.2.1.image _)
  have hTpos : 1 ≤ numRows T := by
    unfold numRows; exact Finset.card_pos.mpr (hT.1.2.1.image _)
  have hrowN : numRows ((emptyMarkH X).compose T) = T.card * (numRows X - 1) + numRows T := by
    have : ((numRows ((emptyMarkH X).compose T) : ℕ) : ℤ) =
        ((T.card * (numRows X - 1) + numRows T : ℕ) : ℤ) := by
      rw [hrow]; push_cast [Nat.cast_sub hXpos]; rfl
    exact_mod_cast this
  have hxi : pDeriv (span X) (cellSchur X) = pderiv d (cellSchur X) := by
    have := pDeriv_eq_pderiv (d := d) (f := cellSchur X) (fun k hk => hd ▸ cellSchur_vars_le hX k hk)
    rw [← hd] at *; exact this
  have hQd : pderiv d (QN X) = (-1 : Lambda) ^ (numRows X - 1) * pderiv d (cellSchur X) := by
    unfold QN
    have : ((-1 : Lambda) ^ (numRows X - 1)) = C ((-1 : ℚ) ^ (numRows X - 1)) := by simp
    rw [this]; exact derivation_C_mul' (pderiv d) _ _
  have hL : SkewMarkedFactor.wDeriv ((T.card - 1) * span X) (QN ((emptyMarkH X).compose T)) =
      (-1 : Lambda) ^ (numRows ((emptyMarkH X).compose T) - 1) *
        SkewMarkedFactor.wDeriv ((T.card - 1) * span X) (cellSchur ((emptyMarkH X).compose T)) := by
    unfold QN
    have : ((-1 : Lambda) ^ (numRows ((emptyMarkH X).compose T) - 1)) =
        C ((-1 : ℚ) ^ (numRows ((emptyMarkH X).compose T) - 1)) := by simp
    rw [this]; exact derivation_C_mul' _ _ _
  rw [hL, hpeel, hQd, hxi, hrowN]
  obtain ⟨m', hm'⟩ : ∃ m', T.card = m' + 1 := ⟨T.card - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, numRows T = b + 1 := ⟨numRows T - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, numRows X = a + 1 := ⟨numRows X - 1, by omega⟩
  have key : (-1 : Lambda) ^ (T.card * (numRows X - 1) + numRows T - 1) *
      (-1 : Lambda) ^ (numRows T - 1) =
      ((-1 : Lambda) ^ (numRows X - 1)) ^ (T.card - 1) * (-1 : Lambda) ^ (numRows X - 1) := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    apply neg_one_pow_congr
    rw [hm', hb, ha]
    simp only [Nat.add_sub_cancel]
    have : (m' + 1) * a + (b + 1) - 1 + b = (m' + 1) * a + 2 * b := by omega
    rw [this]
    have : a * m' + a = (m' + 1) * a := by ring
    rw [this]; omega
  rw [show QN X = (-1 : Lambda) ^ (numRows X - 1) * cellSchur X from rfl]
  linear_combination (C ((span X : ℕ) : ℚ) * pderiv d (cellSchur X) ^ (T.card - 1) *
    cellSchur X) * key

end SkewRibbonPeriod
