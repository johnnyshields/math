-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptyParentCross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptyParentCross.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptyParentCross.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SquareCapRoot
import SkewPeriodComparison.UniformPositiveGapProbes
import SkewRibbonPeriod.Aligned.SourceCurrent
import SkewRibbonPeriod.Aligned.FineCurrent
import SkewPeriodComparison.EmptyParentBands

/-!
# The normalized row-probe fraction

For `prop:empty-parent-entry`, the weighted current of the coarse ribbon
and the empty candidate's corner are read in the same normalized row map.
-/

namespace SkewPeriodComparison.EmptyParentCross

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewGluing.Plan
open SkewPeriodComparison.SquareCapRoot
open OutsideHighRay (BandLattice)

private noncomputable abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)
private noncomputable abbrev normProduct (ω : MarkedInner) :=
  normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω

noncomputable local instance : Algebra ℚ (FractionRing Lambda) := OreLocalization.instAlgebra

private noncomputable abbrev toFraction : Lambda →ₐ[ℚ] FractionRing Lambda :=
  (algebraMap Lambda (FractionRing Lambda)).toRatAlgHom

private theorem corner_ne_zero {D : Diagram} (hD : IsSkew D) : corner D ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior D) ≠ 0
  rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hD)]
  exact CornerGluing.cellSchur_ne_zero _ _


private theorem normalized_weight (β : ℕ+ → Lambda) (K P : Lambda) (hK : K ≠ 0)
    {j : ℕ} (hP : P.IsWeightedHomogeneous degWeight j) :
    toFraction (MvPolynomial.aeval β P) = toFraction K ^ j * normalizedRowEval β K P := by
  have hw (d : ℕ+ →₀ ℕ) (hd : d ∈ P.support) : Finsupp.weight degWeight d = j :=
    hP (mem_support_iff.mp hd)
  have he : clearedNumerator β K P j = MvPolynomial.aeval β P := by
    unfold clearedNumerator
    conv_rhs => rw [P.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun d hd => ?_
    have h : Finsupp.weight (fun i : ℕ+ => (i : ℕ)) d = j := hw d hd
    rw [h, Nat.sub_self, pow_zero, one_mul]
  have h := clearedNumerator_map β K P hK j (fun d hd => (hw d hd).le)
  change toFraction (clearedNumerator β K P j) = _ at h
  rwa [he] at h

private theorem empty_normProduct {η : MarkedInner} (hη : η.IsLegal) (hEmpty : η.W = ∅) :
    normProduct η = corner η.E := by
  have hn : ¬ (toCornerMark η).W.Nonempty := by
    change ¬ η.W.Nonempty
    simp [hEmpty]
  change normalizerRow η * normalizerColumn η * normalizerDiagonal η = corner η.E
  rw [normalizerRow_eq hη, normalizerColumn_eq hη, normalizerDiagonal_eq hη]
  simp only [CornerGluing.MarkedInner.normalA, CornerGluing.MarkedInner.normalB,
    CornerGluing.MarkedInner.normalC, dite_eq_right hn, one_mul]
  exact (skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hη.1.1.1)).symm

theorem composition_corner {η : MarkedInner} (hη : η.IsLegal) {Y : Diagram}
    (hY : IsConnectedSkew Y) :
    ∃ ε : ℚ, ε ≠ 0 ∧
      fullNormalizer η Y * corner (η.compose Y) =
        C ε * (corner η.E * normProduct η ^ (span Y - 1) * compositionMap η (corner Y)) := by
  let Z := η.compose Y
  let M : ℕ+ := ⟨span Y, card_pos.mpr (hY.2.1.image _)⟩
  have hZ := hη.isConnectedSkew_compose hY
  let L : ℕ+ := ⟨span Z, card_pos.mpr (hZ.2.1.image _)⟩
  have hspan : (L : ℤ) = (M : ℤ) * η.period + η.width := MarkedInner.span_compose hY hη
  obtain ⟨e, he, h⟩ := pderiv_top_image hη hY M L rfl hspan
  have hl : η.period.toNat ≤ (L : ℕ) := by
    have h1 : (1 : ℤ) ≤ M := by exact_mod_cast M.pos
    have hp := hη.period_pos
    have hw : (0 : ℤ) ≤ η.width := Int.natCast_nonneg _
    have hh := mul_le_mul_of_nonneg_right h1 hp.le
    have hcast : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hp.le
    omega
  have hz : pderiv L (fullNormalizer η Y) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' (fullNormalizer_mem_supported hη Y)
    exact not_lt.mpr hl
  have hZtop := CornerGluing.pderiv_cellSchur_corner hZ L (by rfl : (L : ℕ) = span Z)
  rw [← cellSchur_eq_corner hZ, cornerCellSchur_eq] at hZtop
  rw [compositionMap_cellSchur hη hY, Derivation.leibniz, hz] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [hZtop] at h
  let u : ℕ := (Z.image Prod.fst).card - 1
  have he' : ∃ r : ℚ, r ≠ 0 ∧ e = C r := by
    rcases he with he | he
    · exact ⟨1, one_ne_zero, by simp [he]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [he]⟩
  obtain ⟨r, hr, he⟩ := he'
  refine ⟨(-1) ^ u * r, mul_ne_zero (pow_ne_zero _ (by norm_num)) hr, ?_⟩
  have hu : ((-1 : Lambda) ^ u) * ((-1 : Lambda) ^ u) = 1 :=
    (IsSign.neg_one.pow _).mul_self
  change fullNormalizer η Y * ((-1 : Lambda) ^ u * corner Z) =
    e * corner η.E * normProduct η ^ (span Y - 1) * compositionMap η (corner Y) at h
  calc
    _ = (-1 : Lambda) ^ u * (fullNormalizer η Y * ((-1 : Lambda) ^ u * corner Z)) := by
      calc
        _ = fullNormalizer η Y * (((-1 : Lambda) ^ u * (-1) ^ u) * corner Z) := by
          rw [hu, one_mul]
        _ = _ := by ring
    _ = _ := by rw [h, he]; simp only [map_mul, map_pow, map_neg, map_one]; ring

/-- In the horizontal empty gauge, the raw modified composition map is
substitution by the actual row Schur functions. -/
theorem map_empty_eq_rows {n : ℕ} (U : CornerGluing.Profile n) :
    let η := emptyMarkH U.cells
    let β := (CornerGluing.emptyMarkH U.cells).rowSchur
      (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
    compositionMap η = MvPolynomial.aeval β := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegal := emptyMarkH_isLegal U.isConnectedSkew_cells
  change compositionMap η = MvPolynomial.aeval _
  rw [compositionMap_eq_modified hη]
  apply MvPolynomial.algHom_ext
  intro j
  rw [SkewPeriodComparison.modified_map_generator, MvPolynomial.aeval_X]
  have hn : ¬ (toCornerMark η).W.Nonempty := Finset.not_nonempty_empty
  simp only [CornerGluing.MarkedInner.normalA, dite_eq_right hn, one_pow, one_mul]
  rfl

private theorem empty_current {η : MarkedInner} (hη : η.IsLegalEmpty) {Y : Diagram}
    (hY : IsConnectedSkew Y) {j : ℕ} (hj : 0 < j) :
    ∃ r : ℚ, r ≠ 0 ∧
      fullNormalizer η Y * wDeriv (j * η.period.toNat) (cellSchur (η.compose Y)) =
        C r * corner η.E ^ j * compositionMap η (wDeriv j (cellSchur Y)) := by
  have hca : η.case = .a := by
    rcases hη.1.1.2 with h | h
    · exact h.2.2
    · exact (h.1.ne_empty hη.2).elim
  have hord : η.IsOrdinary := by simp [MarkedInner.IsOrdinary, AttachCase.IsMixed, hca]
  have hCov := weightedCov_ordinary hη.1 hord
  obtain ⟨u, hu, hχ⟩ := hCov.1
  have h := hCov.2 j hj (cellSchur Y)
  rw [compositionMap_cellSchur hη.1 hY, Derivation.leibniz,
    vKilled_fullNormalizer hη.1 Y j hj] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [ordTheta_eq_zero_empty hη, hχ] at h
  have hProd : normalizerRow η * normalizerColumn η * normalizerDiagonal η = corner η.E :=
    empty_normProduct hη.1 hη.2
  rw [hProd, mixedOp_apply] at h
  simp only [Int.cast_zero, map_zero, zero_mul, add_zero, map_mul,
    SkewRibbonPeriod.compositionMap_C'] at h
  obtain ⟨e, he, hu'⟩ : ∃ e : ℚ, e ≠ 0 ∧ u = C e := by
    rcases hu with hu | hu
    · exact ⟨1, one_ne_zero, by simp [hu]⟩
    · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [hu]⟩
  have hp : (0 : ℚ) < η.period := by exact_mod_cast hη.1.period_pos
  refine ⟨e ^ j * (η.period : ℚ), mul_ne_zero (pow_ne_zero _ he) hp.ne', ?_⟩
  rw [h, hu']; simp only [map_mul, map_pow, mul_pow]; ring

private theorem cancel_currents {P Q H I N K L T : Lambda} {j M : ℕ} {r s c₀ : ℚ}
    (hr : r ≠ 0)
    (hSource : I * P = C c₀ * Q * H)
    (hDerivative : N * P = C r * K ^ j * T)
    (hCorner : N * H = C s * K ^ M * L) :
    I * (K ^ j * T) = C (c₀ * s / r) * Q * (K ^ M * L) := by
  have he : I * (N * P) = C c₀ * Q * (N * H) := by
    calc
      _ = N * (I * P) := by ring
      _ = _ := by rw [hSource]; ring
  rw [hDerivative, hCorner] at he
  have hCr : (C r : Lambda) ≠ 0 := C_ne_zero.mpr hr
  apply mul_left_cancel₀ hCr
  calc
    _ = I * (C r * K ^ j * T) := by ring
    _ = C c₀ * Q * (C s * K ^ M * L) := he
    _ = _ := by
      have hx : r * (c₀ * s / r) = c₀ * s := by field_simp
      calc
        _ = C (c₀ * s) * Q * (K ^ M * L) := by rw [map_mul]; ring
        _ = C (r * (c₀ * s / r)) * Q * (K ^ M * L) := by rw [hx]
        _ = _ := by rw [map_mul]; ring

private theorem normalized_cross_of_current {n : ℕ} (U : CornerGluing.Profile n)
    {ω : CornerGluing.MarkedInner} (hω : ω.IsLegal) (b : ℕ)
    {Y : Diagram} (hY : IsConnectedSkew Y) {j : ℕ}
    (hj : 0 < j) (hjY : j ≤ Y.card) {c₀ : ℚ} (hc₀ : c₀ ≠ 0)
    (hS : let Q := ω.compose (CornerGluing.horizontalRow (b + 1))
      let η := emptyMarkH U.cells
      corner Q * wDeriv (j * η.period.toNat) (cellSchur (η.compose Y)) =
        C c₀ * cellSchur Q * corner (η.compose Y)) :
    let Q := ω.compose (CornerGluing.horizontalRow (b + 1))
    let hQ := hω.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
    let β := (CornerGluing.emptyMarkH U.cells).rowSchur
      (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
    ∃ F G : Lambda, G ≠ 0 ∧
      normalizedRowEval β K G *
          algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
        algebraMap Lambda (FractionRing Lambda)
          (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
          normalizedRowEval β K F := by
  let η := emptyMarkH U.cells
  have hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  let β := (CornerGluing.emptyMarkH U.cells).rowSchur
    (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
  let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
  let Q := ω.compose (CornerGluing.horizontalRow (b + 1))
  let Z := η.compose Y
  let M := span Y
  let T := wDeriv j (cellSchur Y)
  have hQ' := hω.isConnectedSkew_compose_horizontalRow_all (Nat.le_add_left 1 b)
  have hK : K ≠ 0 := CornerGluing.cellSchur_ne_zero _ _
  have hK' : corner η.E = K := skewCellSchur_eq_corner U.isSkew_cells.interior
  obtain ⟨r, hr, hV⟩ := empty_current hη hY hj
  obtain ⟨s, hs, hH⟩ := composition_corner hη.1 hY
  have hM : 0 < M := card_pos.mpr (hY.2.1.image _)
  have hPow : K * K ^ (M - 1) = K ^ M := by
    rw [← pow_succ', Nat.sub_add_cancel hM]
  rw [empty_normProduct hη.1 hη.2, hK', hPow] at hH
  rw [hK'] at hV
  have hmap : compositionMap η = MvPolynomial.aeval β := map_empty_eq_rows U
  rw [hmap] at hV hH
  have hH' : fullNormalizer η Y * corner Z =
      C s * K ^ M * MvPolynomial.aeval β (corner Y) := hH.trans (by ring)
  have hC := cancel_currents hr hS hV hH'
  let c := c₀ * s / r
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hc₀ hs) hr
  have hT : T.IsWeightedHomogeneous degWeight (Y.card - j) := by
    have he := (mixedOp_homogeneous (1 : ℚ) (0 : ℚ) hj
      (isWeightedHomogeneous_cellSchur hY.1)).1
    simpa only [mixedOp_apply, map_one, map_zero, one_mul, zero_mul, add_zero] using he
  have hCard := CornerGluing.card_eq_span_add_interior hY.1
  change Y.card = M + (CornerGluing.diagramInterior Y).card at hCard
  have hL : (corner Y).IsWeightedHomogeneous degWeight (Y.card - M) := by
    rw [hCard, Nat.add_sub_cancel_left]
    exact isWeightedHomogeneous_cellSchur (CornerGluing.IsSkew.interior hY.1)
  have hMapT := normalized_weight β K T hK hT
  have hMapL := normalized_weight β K (corner Y) hK hL
  have he := congrArg toFraction hC
  change toFraction (corner Q * (K ^ j * MvPolynomial.aeval β T)) =
    toFraction (C c * cellSchur Q * (K ^ M * MvPolynomial.aeval β (corner Y))) at he
  simp only [map_mul, map_pow] at he
  rw [hMapT, hMapL, ← mul_assoc (toFraction K ^ j), ← mul_assoc (toFraction K ^ M),
    ← pow_add, ← pow_add, Nat.add_sub_cancel' hjY,
    Nat.add_sub_cancel' (show M ≤ Y.card by omega)] at he
  have hk' : toFraction K ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).mpr hK
  let Ψ := normalizedRowEval β K
  have hc' : toFraction (corner Q) * Ψ T = Ψ (C c * corner Y) * toFraction (cellSchur Q) := by
    apply mul_left_cancel₀ (pow_ne_zero Y.card hk')
    rw [map_mul, show Ψ (C c) = toFraction (C c) by simp only [algHom_C]]
    calc
      _ = toFraction (corner Q) * (toFraction K ^ Y.card * Ψ T) := by ring
      _ = _ := by rw [he]; ring
  refine ⟨T, C c * corner Y, mul_ne_zero ?_ (corner_ne_zero hY.1), ?_⟩
  · exact C_ne_zero.mpr hc
  · change toFraction (cellSchur (CornerGluing.diagramInterior Q)) * Ψ T =
      Ψ (C c * corner Y) * toFraction (cellSchur Q) at hc'
    rw [skewCellSchur_eq_corner hQ'.1, skewCellSchur_eq_corner hQ'.1.interior] at hc'
    exact hc'.symm

private theorem unit_row_normalizers (S : RowShift) (hw : S.w = 1) :
    normalizerRow (rowMark S) = X 1 ∧
    normalizerColumn (rowMark S) = 1 ∧ normalizerDiagonal (rowMark S) = 1 := by
  let μ := rowMark S
  have hW (x : ℤ × ℤ) (hx : x ∈ μ.W) : x.1 = 0 := (mem_rowCells.mp hx).1
  have hMid (x : ℤ × ℤ) (hx : x ∈ μ.middle) : x.1 = 0 := by
    rw [show μ = rowMark S from rfl, rowMark_middle] at hx
    exact (mem_rowCells.mp hx).1
  have hPer (x : ℤ × ℤ) (hx : x ∈ Plan.periodicWindow μ) : x.1 = 0 := by
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hx
    have h := (mem_rowCells.mp (SkewGluing.mem_translate.mp hk)).1
    simpa [μ, rowMark] using h
  have hB : Plan.hatMarkFin μ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [Plan.hatMarkFin, mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      have hx₁ := hW _ h1
      have hx₂ := hPer _ h2
      simp only [Prod.fst_add, eCell] at hx₁
      omega
    · obtain ⟨h1, h2⟩ := mem_filter.mp hx
      have hx₁ := hW _ h1
      have hx₂ := hPer _ h2
      simp only [Prod.fst_add, eCell] at hx₂
      omega
  have hZ : Plan.hatMiddleFin μ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    have hx₁ := hMid _ h1
    have hx₂ := hMid _ h2
    simp only [Prod.fst_add, eCell] at hx₂
    omega
  constructor
  · change cellSchur (rowCells 0 (S.w : ℤ)) = _
    rw [hw]
    exact (SkewMarkedFactor.cellSchur_rowCells 1).trans (SkewGluing.hh_pnat 1)
  exact ⟨by rw [normalizerColumn, hB, cellSchur_empty],
    by rw [normalizerDiagonal, hZ, cellSchur_empty]⟩

private theorem row_schur_generator (k : ℕ+) : cellSchur (rowCells 0 (k : ℤ)) = X k :=
  (SkewMarkedFactor.cellSchur_rowCells (k : ℕ)).trans (SkewGluing.hh_pnat k)

/-- Apply the two ordinary covariance laws at the row mark of period `b`
and width one. Its extra Hall contribution changes the phase to `p + ρ`. -/
theorem regrouped_source_quotient {D R : Diagram} {b K t : ℕ}
    (hb : 2 ≤ b) (hK : 2 ≤ K) (hR : Plan.IsRibbon R) (hCard : R.card = K)
    (hRows : numRows R = t + 1)
    (hD : cellSchur D = cellSchur ((rowMark (⟨b, 1, hb, by omega⟩ : RowShift)).compose R))
    {p ρ : ℚ} (hp : 0 < p) (hρ : |ρ| < p) :
    ∃ c : ℚ, c ≠ 0 ∧ mixedOp p ρ (b * (K - 1)) (cellSchur D) =
      C c * X 1 ^ t * X b.succPNat := by
  let S : RowShift := ⟨b, 1, hb, by omega⟩
  let μ := rowMark S
  let s := K - 1
  let e := K - (t + 1)
  let X₁ : Lambda := X 1
  have hs : 0 < s := by dsimp [s]; omega
  have hμ : μ.IsLegal := rowMark_isLegal S
  have hOrd : μ.IsOrdinary := by simp [μ, rowMark, MarkedInner.IsOrdinary, AttachCase.IsMixed]
  have hbp : μ.period = (b : ℤ) := rowMark_period S
  have hbN : μ.period.toNat = b := by rw [hbp, Int.toNat_natCast]
  have hbQ : (μ.period : ℚ) = b := by exact_mod_cast hbp
  have hμo : ordTheta μ = 1 := by
    rw [ordTheta_eq_period_sub_span hμ, hbp, show μ.middle = rowCells 1 (b : ℤ) from rowMark_middle S,
      span_rowCells]
    omega
  obtain ⟨hA, hB, hZ⟩ := unit_row_normalizers S rfl
  change normalizerRow μ = X₁ at hA
  change normalizerColumn μ = 1 at hB
  change normalizerDiagonal μ = 1 at hZ
  have hχ : ooChi μ = X₁ := by
    rw [ooChi_eq hμ hOrd, hA, hB, hZ]
    simp [μ, rowMark]
  have hNr : fullNormalizer μ R = X₁ ^ e := by
    rw [fullNormalizer, signExponent_ordinary hOrd, pow_zero, one_mul, normalizationFactor,
      hA, hB, hZ, one_pow, one_pow, mul_one, mul_one, hCard, hRows]
  have hΦ := compositionMap_cellSchur hμ hR.1
  rw [← hD] at hΦ
  have hV := oo_weighted_covariance hμ hOrd hs (cellSchur R)
  have hHall := oo_hall_covariance hμ hOrd hs (cellSchur R)
  have hClock : s * μ.period.toNat = b * (K - 1) := by rw [hbN, mul_comm b]
  have hv₀ := vKilled_fullNormalizer hμ R s hs
  have hp₀ : pDeriv (s * μ.period.toNat) (fullNormalizer μ R) = 0 := by
    unfold fullNormalizer
    rw [Derivation.leibniz, derivation_eq_zero_pow (by simp) _,
      normalization_killed hμ.readoutLegal R hs]
    simp
  rw [hΦ, Derivation.leibniz, hv₀, hClock, hχ, mixedOp_apply, hbQ, hμo] at hV
  rw [hΦ, Derivation.leibniz, hp₀, hClock, hχ, show ooSigma μ = 1 from rfl] at hHall
  simp only [smul_eq_mul, mul_zero, add_zero, one_mul, Int.cast_one,
    map_one, map_mul, map_add, SkewRibbonPeriod.compositionMap_C'] at hV hHall
  obtain ⟨σ, τ, hσ, hτ, hv, hh⟩ := ribbon_pred_derivs hR (by omega)
  rw [hCard] at hv hh
  have hRow : compositionMap μ (X 1) = X b.succPNat := by
    rw [compositionMap_X_one]
    change cellSchur (rowCells 0 ((b : ℤ) + 1)) = _
    exact (show cellSchur (rowCells 0 (b.succPNat : ℤ)) = _ from row_schur_generator _)
  rw [hv, hh, map_mul, map_mul, SkewRibbonPeriod.compositionMap_C',
    SkewRibbonPeriod.compositionMap_C', hRow] at hV
  rw [hh, map_mul, SkewRibbonPeriod.compositionMap_C', hRow] at hHall
  let c : ℚ := (p * (b : ℚ)) * σ + (p + ρ) * τ
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hbp' : 0 < p * (b : ℚ) := mul_pos hp (by linarith)
  have hle : (2 : ℚ) * p ≤ p * (b : ℚ) := by nlinarith
  have hρ' := abs_lt.mp hρ
  have hc : c ≠ 0 := const_ne_zero_of_lt hbp' (by linarith) (by linarith) hσ hτ
  refine ⟨c, hc, ?_⟩
  have h : (fullNormalizer μ R) * mixedOp p ρ (b * (K - 1)) (cellSchur D) =
      C c * X₁ ^ s * X b.succPNat := by
    rw [mixedOp_apply]
    simp only [c, map_add, map_mul]
    linear_combination C p * hV + C ρ * hHall
  have hCardRows : numRows R ≤ R.card := card_image_le
  have hts : s = e + t := by dsimp [s, e]; omega
  rw [hNr, hts, pow_add] at h
  apply mul_left_cancel₀ (pow_ne_zero e (X_ne_zero 1))
  exact (by rw [← mul_assoc]; exact h.trans (by ring))

private theorem sign_as_constant {u : Lambda} (h : IsSign u) :
    ∃ r : ℚ, r ≠ 0 ∧ u = C r := by
  rcases h with h | h
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by simp [h]⟩

theorem source_row_current {ω : MarkedInner} (hω : ω.IsLegal) (hOrd : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) (hDis : CornerGluing.HasDiscreteInterior D)
    {b k t : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) (ht : (CornerGluing.diagramInterior D).card = t)
    (ht₀ : 0 < t) (hSpan : span D = 1 + b * k) {r : ℚ} (hr : r ≠ 0)
    (hQuot : mixedOp (ω.period : ℚ) (ordTheta ω : ℚ) (b * (k - 1)) (cellSchur D) =
      C r * X 1 ^ t * X b.succPNat) :
    let Q := ω.compose (CornerGluing.horizontalRow (b + 1))
    let F := ω.compose D
    ∃ c : ℚ, c ≠ 0 ∧
      corner Q * wDeriv ((b * (k - 1)) * ω.period.toNat) (cellSchur F) =
        C c * cellSchur Q * corner F := by
  let B := rowCells 0 ((b + 1 : ℕ) : ℤ)
  let Q := ω.compose B
  let F := ω.compose D
  let d := b * (k - 1)
  let N := fullNormalizer ω D
  let A := normalizerRow ω
  let L := normProduct ω
  let f := cellSchur ω.E
  let I := corner ω.E
  let T := wDeriv (d * ω.period.toNat) (cellSchur F)
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hB : IsConnectedSkew B := isConnectedSkew_rowCells (by dsimp [B]; positivity)
  have hBs : span B = b + 1 := by simp [B, span_rowCells]
  have hBI : CornerGluing.diagramInterior B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := mem_filter.mp hx
    have h1 := (mem_rowCells.mp h.1).1
    have h2 := (mem_rowCells.mp h.2).1
    simp only [CornerGluing.eCell] at h2
    omega
  have hNB : fullNormalizer ω B = A ^ b := by
    have hBR : numRows B = 1 := numRows_rowCells (by omega : 1 ≤ b + 1)
    have hBC : numCols B = b + 1 := numCols_rowCells
    have hBa : B.card = b + 1 := SkewGluing.card_rowCells (b + 1)
    rw [fullNormalizer, signExponent_ordinary hOrd, pow_zero, one_mul, normalizationFactor,
      hBa, hBR, hBC, hBs, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one, Nat.add_sub_cancel]
  obtain ⟨e, he, hQ⟩ := composition_corner hω hB
  have hQ' : A ^ b * corner Q = C e * (I * L ^ b) := by
    change fullNormalizer ω B * corner Q =
      C e * (I * L ^ (span B - 1) * compositionMap ω (corner B)) at hQ
    simpa only [corner, hNB, hBs, Nat.add_sub_cancel, hBI, cellSchur_empty, map_one, mul_one] using hQ
  obtain ⟨u, hu, hF⟩ := source_corner_identity hω hD hDis ht ht₀
  obtain ⟨g, hg, hu'⟩ := sign_as_constant hu
  change N * corner F = u * I * L ^ (span D - 1) * f ^ t at hF
  rw [hu', hSpan, Nat.add_sub_cancel_left] at hF
  have hCov := weightedCov_ordinary hω hOrd
  obtain ⟨z, hz, hz'⟩ := hCov.1
  obtain ⟨v, hv, hz''⟩ := sign_as_constant hz
  have hV := hCov.2 d hd (cellSchur D)
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, vKilled_fullNormalizer hω D d hd,
    hQuot, map_mul, map_mul, map_pow, SkewRibbonPeriod.compositionMap_C', compositionMap_X_one] at hV
  have hX : compositionMap ω (X b.succPNat) = A ^ b * cellSchur Q := by
    have hh := compositionMap_hPos ω (n := b + 1) (Nat.le_add_left 1 b)
    have hx : hPos (b + 1) = X b.succPNat := hPos_pnat b.succPNat
    rw [hx, Nat.add_sub_cancel] at hh
    exact hh
  rw [hX, hz', hz'', mul_pow, ← map_pow] at hV
  simp only [smul_eq_mul, mul_zero, add_zero] at hV
  have hV' : N * T = C (v ^ d) * L ^ d * (C r * f ^ t * (A ^ b * cellSchur Q)) := hV
  have he' : b * k = d + b := by
    change b * k = b * (k - 1) + b
    conv_rhs => rhs; rw [← mul_one b]
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  let c : ℚ := v ^ d * r * e / g
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv) hr) he) hg
  refine ⟨c, hc, ?_⟩
  change corner (ω.compose (CornerGluing.horizontalRow (b + 1))) * T =
    C c * cellSchur (ω.compose (CornerGluing.horizontalRow (b + 1))) * corner F
  rw [← rowCells_eq_horizontalRow]
  change corner Q * T = C c * cellSchur Q * corner F
  apply mul_left_cancel₀ (SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
  have hCg : (C c : Lambda) * C g = C (v ^ d * r * e) := by
    rw [← map_mul]
    congr 1
    dsimp [c]
    field_simp
  calc
    _ = C (v ^ d) * C r * L ^ d * f ^ t * (A ^ b * corner Q) * cellSchur Q := by
      linear_combination corner Q * hV'
    _ = C (v ^ d * r * e) * cellSchur Q * (I * L ^ (b * k) * f ^ t) := by
      rw [hQ', he', pow_add]
      simp only [map_mul]
      ring
    _ = _ := by
      calc
        _ = (C c * C g) * cellSchur Q * (I * L ^ (b * k) * f ^ t) := by rw [hCg]
        _ = C c * cellSchur Q * (N * corner F) := by rw [hF]; ring
        _ = _ := by ring

/-- Recover the ordered coarse ribbon by deleting the literal overlap from
each length and dividing by `b`. Normalization of the source to its cell
profile changes only the placement, not its Schur function. -/
theorem actual_source_regroup {n b k t : ℕ} {D : Diagram}
    (hDis : CornerGluing.HasDiscreteInterior D)
    (hRows : (D.image Prod.fst).card = t + 1) (ht : (CornerGluing.diagramInterior D).card = t)
    (hb : 2 ≤ b) (P : CornerGluing.Profile n) (z : ℤ × ℤ)
    (hDP : D = SkewGluing.translate z P.cells)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (hlen : ∀ i, P.r i = 1 + b * d i) (hk : ∑ i, d i = k) :
    ∃ R : Diagram, Plan.IsRibbon R ∧ R.card = k ∧ numRows R = t + 1 ∧
      cellSchur D = cellSchur ((rowMark (⟨b, 1, hb, by omega⟩ : RowShift)).compose R) := by
  have hRow := hRows
  rw [← ht] at hRow
  have hg := P.gaps_eq_one_of_discrete_row_count z hDP hDis hRow
  have hmult : P.rowMultiset = (univ : Finset (Fin (n + 1))).val.map (fun i => 1 + b * d i) := by
    unfold CornerGluing.Profile.rowMultiset
    apply congrArg (fun f : Fin (n + 1) → ℕ => (univ : Finset (Fin (n + 1))).val.map f)
    exact funext hlen
  obtain ⟨R, _, _, _, hR, hCard, hEq⟩ :=
    UniformPositiveGapProbes.regroup_positive_profile hb (by omega : 1 < b) P hg d hd hmult
  have hDrows : ((SkewGluing.translate z P.cells).image Prod.fst).card = n + 1 :=
    (CornerGluing.rowCount_translate P.cells z).trans P.rowCount_cells
  rw [← hDP, hRows] at hDrows
  refine ⟨R.cells, hR, hCard.trans hk, ?_, ?_⟩
  · have he : numRows R.cells = n + 1 := by
      simpa only [SkewGluing.translate_zero] using SkewGluing.numRows_translate_cells R 0
    exact he.trans hDrows.symm
  · rw [hEq, hDP, cellSchur_translate]

/-- The normalized cross witness from the strict section lengths and
the no-zero-join row count. The source is regrouped literally before
applying covariance; no coarse upper marked chart is assumed. -/
theorem normalized_source_row_cross {n N a b k : ℕ}
    (U : CornerGluing.Profile n) {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    {D Y : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hDis : CornerGluing.HasDiscreteInterior D) (ht : 0 < (CornerGluing.diagramInterior D).card)
    (hRows : (D.image Prod.fst).card = (CornerGluing.diagramInterior D).card + 1)
    (hb : 2 ≤ b) (ha : 0 < a) (hk : 2 ≤ k)
    (hClock : b * ω.period.toNat = a * (emptyMarkH U.cells).period.toNat)
    (hSpan : span D = 1 + b * k) (hjY : a * (k - 1) ≤ Y.card)
    (P : CornerGluing.Profile N) (z : ℤ × ℤ) (hDP : D = SkewGluing.translate z P.cells)
    (d : Fin (N + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (hlen : ∀ i, P.r i = 1 + b * d i) (hK : ∑ i, d i = k)
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y)) :
    let Q := (toCornerMark ω).compose (CornerGluing.horizontalRow (b + 1))
    let hQ := (toCornerMark_isLegal hω).isConnectedSkew_compose_horizontalRow_all
      (Nat.le_add_left 1 b)
    let β := (CornerGluing.emptyMarkH U.cells).rowSchur
      (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
    ∃ F G : Lambda, G ≠ 0 ∧
      normalizedRowEval β K G *
          algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
        algebraMap Lambda (FractionRing Lambda)
          (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
          normalizedRowEval β K F := by
  let η := emptyMarkH U.cells
  have hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  let t := (CornerGluing.diagramInterior D).card
  obtain ⟨R, hR, hCard, hRrows, hRegroup⟩ :=
    actual_source_regroup hDis hRows (show (CornerGluing.diagramInterior D).card = t from rfl)
      hb P z hDP d hd hlen hK
  have hp : (0 : ℚ) < ω.period := by exact_mod_cast hω.period_pos
  have hPhase := SkewPeriodComparison.MixedLongIdentity.ordinary_long_phase_bound hω
  obtain ⟨r, hr, hQuot⟩ := regrouped_source_quotient hb hk hR hCard hRrows hRegroup hp hPhase
  obtain ⟨c, hc, hS⟩ := source_row_current hω ho hD hDis hb hk rfl ht hSpan hr hQuot
  have hShift : (b * (k - 1)) * ω.period.toNat = (a * (k - 1)) * η.period.toNat := by
    calc
      _ = (b * ω.period.toNat) * (k - 1) := by ring
      _ = _ := by rw [hClock]; ring
  have hEq' := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq
    (hω.isConnectedSkew_compose hD) (hη.isConnectedSkew_compose hY) hPar
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at hEq'
  change corner (ω.compose D) = corner (η.compose Y) at hEq'
  change corner (ω.compose (CornerGluing.horizontalRow (b + 1))) *
      wDeriv ((b * (k - 1)) * ω.period.toNat) (cellSchur (ω.compose D)) =
    C c * cellSchur (ω.compose (CornerGluing.horizontalRow (b + 1))) * corner (ω.compose D) at hS
  rw [hShift, hPar, hEq', ← toCornerMark_compose] at hS
  exact normalized_cross_of_current U (toCornerMark_isLegal hω) b hY (Nat.mul_pos ha (by omega)) hjY hc hS

open OutsideDeterminant in
/-- Once the actual source gaps are all one, the response-board diagonals
are the literal profile rows in reverse order. -/
theorem source_board_row_lengths {D : Diagram} {t : ℕ}
    (P : ProbeOutsideBoard D (t + 1)) (hRows : (D.image Prod.fst).card = t + 1)
    {b k : ℕ} (l : Fin (t + 1) → ℕ)
    (hl : ∀ i, 0 < l i ∧ (P.length i : ℕ) = 1 + b * l i) (hk : ∑ i, l i = k) :
    ∃ d : Fin (P.rows + 1) → ℕ,
      (∀ i, 0 < d i) ∧ (∀ i, P.profile.r i = 1 + b * d i) ∧ ∑ i, d i = k := by
  classical
  have hnc := (CornerGluing.rowCount_translate P.profile.cells P.translation).trans
    P.profile.rowCount_cells
  change ((SkewGluing.translate P.translation P.profile.cells).image Prod.fst).card = _ at hnc
  rw [← P.diagram_eq, hRows] at hnc
  let j : Fin (t + 1) ≃ Fin (P.rows + 1) :=
    (finCongr hnc).trans Fin.revPerm
  have hj : StrictAnti j := by
    intro i i' hii
    change (Fin.cast hnc i').rev < (Fin.cast hnc i).rev
    exact Fin.rev_strictAnti hii
  let Xs := xiSet P.profile
  let Zs := zetaSet P.profile
  have hXs : Xs.card = P.rows + 1 := by
    simp only [Xs, xiSet, card_image_of_injective _ P.profile.xi_strictAnti.injective,
      card_univ, Fintype.card_fin]
  have hSep : Disjoint Xs Zs := by
    have hcount := P.sink_count
    change (Xs \ Zs).card = _ at hcount
    rw [disjoint_iff_inter_eq_empty]
    apply card_eq_zero.mp
    have e := card_sdiff_add_card_inter Xs Zs
    omega
  have hxSet : Xs \ Zs = Xs := sdiff_eq_self_iff_disjoint.mpr hSep
  have hzSet : Zs \ Xs = Zs := sdiff_eq_self_iff_disjoint.mpr hSep.symm
  have hx : (fun i => P.profile.xi (j i)) = ⇑((Xs \ Zs).orderEmbOfFin P.sink_count) :=
    orderEmbOfFin_unique P.sink_count (fun _ => hxSet.symm ▸ mem_image_of_mem _ (mem_univ _))
      (P.profile.xi_strictAnti.comp hj)
  have hz : (fun i => P.profile.zeta (j i)) = ⇑((Zs \ Xs).orderEmbOfFin P.source_count) :=
    orderEmbOfFin_unique P.source_count (fun _ => hzSet.symm ▸ mem_image_of_mem _ (mem_univ _))
      (P.profile.zeta_strictAnti.comp hj)
  refine ⟨fun i => l (j.symm i), fun i => (hl _).1, ?_, ?_⟩
  · intro i
    have he := P.length_eq (j.symm i)
    change (P.length (j.symm i) : ℤ) = (Xs \ Zs).orderEmbOfFin P.sink_count (j.symm i) -
      (Zs \ Xs).orderEmbOfFin P.source_count (j.symm i) at he
    rw [← congrFun hx, ← congrFun hz] at he
    simp only [Equiv.apply_symm_apply, P.profile.xi_sub_zeta] at he
    exact (Nat.cast_inj.mp he).symm.trans (hl _).2
  · exact (Equiv.sum_comp j.symm l).trans hk

/-- The strict narrow ordinary/empty comparison produces the exact
fraction witness from its actual outside-board section lengths. The original
corner equality supplies the no-zero-join row count before regrouping. -/
theorem normalized_cross_of_sections {n a b : ℕ}
    (U : CornerGluing.Profile n) {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    (hW : 0 < ω.width) (hw : ω.width < span U.cells)
    {D Y V : Diagram} (hY : IsConnectedSkew Y) (hY₂ : 2 ≤ Y.card)
    (hV : IsConnectedSkew V) (hm : 2 ≤ span V) (hRibbon : CornerGluing.diagramInterior V = ∅)
    (hIn : cellSchur ω.E = cellSchur ((emptyMarkH U.cells).compose V))
    (hDis : CornerGluing.HasDiscreteInterior D) (hb : 2 ≤ b) (ha : 0 < a)
    (hClock : b * ω.period.toNat = a * (emptyMarkH U.cells).period.toNat)
    (W : BandLattice) (P : ProbeOutsideBoard D (W.t + 1))
    (hGrid : ProbeHighRayRealization.SectionGrid W P) (hB : W.a = b) (hM : W.m = 1)
    (ht : (CornerGluing.diagramInterior D).card = W.t)
    (hPar : cellSchur (ω.compose D) = cellSchur ((emptyMarkH U.cells).compose Y)) :
    let Q := (toCornerMark ω).compose (CornerGluing.horizontalRow (b + 1))
    let hQ := (toCornerMark_isLegal hω).isConnectedSkew_compose_horizontalRow_all
      (Nat.le_add_left 1 b)
    let β := (CornerGluing.emptyMarkH U.cells).rowSchur
      (CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := CornerGluing.cellSchur (CornerGluing.diagramInterior U.cells) U.isSkew_cells.interior
    ∃ F G : Lambda, G ≠ 0 ∧
      normalizedRowEval β K G *
          algebraMap Lambda (FractionRing Lambda) (CornerGluing.cellSchur Q hQ.1) =
        algebraMap Lambda (FractionRing Lambda)
          (CornerGluing.cellSchur (CornerGluing.diagramInterior Q) hQ.1.interior) *
          normalizedRowEval β K F := by
  classical
  let η := emptyMarkH U.cells
  have hη := emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηE : η.IsLegalEmpty := ⟨hη, rfl⟩
  let ω' := toCornerMark ω
  have hω' := toCornerMark_isLegal hω
  let η' := CornerGluing.emptyMarkH U.cells
  have hη' := CornerGluing.emptyMarkH_isLegal U.isConnectedSkew_cells
  have hηEq : toCornerMark η = η' := rfl
  have hD := P.connected
  let t := W.t
  let l (i : Fin (t + 1)) := W.k i
  let k := ∑ i, l i
  have ht₀ : 0 < t := W.t_pos
  have hl (i : Fin (t + 1)) : 0 < l i ∧ (P.length i : ℕ) = 1 + b * l i := by
    refine ⟨W.k_pos i, ?_⟩
    rw [hGrid.diagonal, hB, hM]
  have hk : ∑ i, l i = k := rfl
  have hSource := OrdinaryNarrowFinish.source_span_on_grid W P
    (OutsideDeterminant.heightTwo_of_discrete P.translation P.diagram_eq hDis) hGrid
  have hSpan : span D = 1 + b * k := by
    rw [hSource]
    dsimp only [BandLattice.span, BandLattice.sink, BandLattice.source, k, l, t]
    rw [Fin.sum_univ_eq_sum_range, hB, hM]
  let m := span V
  have hWidth : (η.width : ℤ) = 0 := hηE.width_zero
  have hp := hω.period_pos
  have hq := hη.period_pos
  have hEspanZ := MarkedInner.span_compose hV hη
  rw [hWidth, add_zero] at hEspanZ
  have hEspanZ' : (span ω.E : ℤ) = (m : ℤ) * η.period := by
    rw [span_eq_of_cellSchur_eq hω.1.1 (hη.isConnectedSkew_compose hV) hIn]
    exact hEspanZ
  have hEspan : CornerGluing.span ω'.E = m * CornerGluing.span U.cells := by
    have he : (CornerGluing.span U.cells : ℤ) = η.period := hηE.span_eq
    rw [← he] at hEspanZ'
    exact_mod_cast hEspanZ'
  have hDy := MarkedInner.span_compose hD hω
  have hYy := MarkedInner.span_compose hY hη
  rw [hWidth, add_zero] at hYy
  have hParentSpan := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hY) hPar
  have hYspanZ : (span Y : ℤ) * η.period = (m : ℤ) * η.period + (b : ℤ) * k * ω.period := by
    rw [← hYy, ← hParentSpan, hDy, hSpan]
    have he := hω.1.span_eq
    rw [hEspanZ'] at he
    push_cast
    linear_combination -he
  have hPeriod : (b : ℤ) * ω.period = (a : ℤ) * η.period := by
    have he := congrArg (fun n : ℕ => (n : ℤ)) hClock
    change ((b * ω.period.toNat : ℕ) : ℤ) = ((a * η.period.toNat : ℕ) : ℤ) at he
    have hq' : (↑(emptyMarkH U.cells).period.toNat : ℤ) = η.period :=
      Int.toNat_of_nonneg hq.le
    rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg hp.le, hq'] at he
    exact he
  have hYspan : span Y = m + a * k := by
    apply Nat.cast_injective (R := ℤ)
    apply mul_right_cancel₀ hq.ne'
    push_cast
    calc
      _ = (m : ℤ) * η.period + k * ((b : ℤ) * ω.period) := hYspanZ.trans (by ring)
      _ = _ := by rw [hPeriod]; ring
  have hmD : span Y ≤ m * span D := by
    have he := hω.1.span_eq
    rw [hEspanZ'] at he
    have hle : ω.period ≤ (m : ℤ) * η.period := by have := Int.natCast_nonneg ω.width; omega
    have hm : (a : ℤ) ≤ m * b := by
      apply le_of_mul_le_mul_right _ hq
      rw [← hPeriod]
      calc
        _ ≤ (b : ℤ) * ((m : ℤ) * η.period) :=
          mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg b)
        _ = _ := by ring
    have hm' : a ≤ m * b := by exact_mod_cast hm
    rw [hYspan, hSpan]
    calc
      _ ≤ m + (m * b) * k := Nat.add_le_add_left (Nat.mul_le_mul_right k hm') _
      _ = _ := by ring
  have hD₂ : 2 ≤ D.card := by
    have h := CornerGluing.card_eq_span_add_interior hD.1
    have hS : 0 < span D := card_pos.mpr (hD.2.1.image _)
    change D.card = span D + (CornerGluing.diagramInterior D).card at h
    omega
  have hV₂ : 2 ≤ V.card := hm.trans card_image_le
  have hInner' : CornerGluing.cellSchur ω'.E hω'.1.1.1 =
      CornerGluing.cellSchur (η'.compose V) (hη'.connected_compose hV).1 := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq,
      show η'.compose V = η.compose V by rw [← hηEq, toCornerMark_compose]]
    exact hIn
  have hInner := (CornerGluing.interiorSchur_eq_of_cellSchur_eq hω'.1.1
    (hη'.connected_compose hV) hInner').trans (empty_outer_corner hη' rfl hV hV₂ hRibbon)
  have hPar' : CornerGluing.cellSchur (ω'.compose D) (hω'.connected_compose hD).1 =
      CornerGluing.cellSchur (η'.compose Y) (hη'.connected_compose hY).1 := by
    rw [cornerCellSchur_eq, cornerCellSchur_eq,
      show ω'.compose D = ω.compose D from toCornerMark_compose _ _,
      show η'.compose Y = η.compose Y by rw [← hηEq, toCornerMark_compose]]
    exact hPar
  obtain ⟨hCount, hChild⟩ :=
    EmptyParentBands.candidate_child_inventory_of_parent U hω' hD hY hD₂ hY₂ hDis
      hw hEspan hInner hPar'
  let E := CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)
  have hSpanI : CornerGluing.span (CornerGluing.diagramInterior Y) =
      (CornerGluing.diagramInterior D).card * m := by
    rw [← CornerGluing.sum_component_spans (CornerGluing.IsSkew.interior hY.1)]
    calc
      _ = ∑ _Z ∈ E, m := sum_congr rfl fun Z hZ => (hChild ⟨Z, hZ⟩).1
      _ = _ := by rw [sum_const, show E.card = _ from hCount]; rfl
  let f := CornerGluing.cellSchur ω'.E hω'.1.1.1
  have hProd : η'.childProduct hη' Y hY.1 = f ^ (CornerGluing.diagramInterior D).card := by
    unfold CornerGluing.MarkedInner.childProduct
    calc
      _ = ∏ _Z ∈ E.attach, f := prod_congr rfl fun Z _ => (hChild Z).2
      _ = _ := by rw [prod_const, card_attach, show E.card = _ from hCount]
  have hOrd : ω'.case = .a ∨ ω'.case = .b := by
    have hc : ω.case = .a ∨ ω.case = .b := by
      cases h : ω.case <;> simp_all [MarkedInner.IsOrdinary, AttachCase.IsMixed]
    rcases hc with h | h
    · left; simp [ω', toCornerMark, toCornerCase, h]
    · right; simp [ω', toCornerMark, toCornerCase, h]
  have hRows := EmptyParentBands.source_rows_of_prime_orders U hω' hD hY hD₂ hY₂ hDis
    hW hmD (EmptyParentBands.mark_not_dvd_hat hω' hW hOrd) hSpanI hProd hPar' hInner
  have hRows' : (D.image Prod.fst).card = t + 1 := hRows.trans (congrArg (· + 1) ht)
  obtain ⟨d, hd, hLen, hSum⟩ := source_board_row_lengths P hRows' l hl hk
  have hk₂ : 2 ≤ k := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin (t + 1)))) (f := fun _ => 1)
      (g := l) (fun i _ => (hl i).1)
    rw [hk] at h
    have h' : t + 1 ≤ k := by simpa using h
    omega
  have hjY : a * (k - 1) ≤ Y.card := by
    calc
      _ ≤ a * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ span Y := by rw [hYspan]; omega
      _ ≤ _ := card_image_le
  exact normalized_source_row_cross U hω ho hD hY hDis (ht.symm ▸ ht₀) hRows hb ha hk₂
    hClock hSpan hjY P.profile P.translation P.diagram_eq d hd hLen hSum hPar


end SkewPeriodComparison.EmptyParentCross
