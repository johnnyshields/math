-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/UniformPositiveGapProbes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/UniformPositiveGapProbes.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/UniformPositiveGapProbes.lean (dependency closure of the cell admission)
import SkewPeriodComparison.SuppliedGapTest
import SkewPeriodComparison.MixedProbeConsumers
import SkewPeriodComparison.OoCovariance
import CornerGluing.RowConnected
import SkewPeriodComparison.OrdinaryBetaFinish
import SkewMarkedFactor.MixedChain
import SkewMarkedFactor.TwoRowFormulas

/-!
# Probes for a supplied positive-gap candidate

The ordered coarse ribbon is reconstructed from the literal candidate rows, not by permuting
those rows to match the source. Row powers and their overlapping ends use the supplied fine mark.
-/

noncomputable section

namespace SkewPeriodComparison.UniformPositiveGapProbes

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open OutsideHighRay ProbeHighRayRealization
open SkewGluing.Plan

private def skewProfile {n : ℕ} (P : CornerGluing.Profile n) : SkewGluing.Profile n :=
  ⟨P.r, P.g, P.r_pos, P.g_lt_castSucc, P.g_lt_succ⟩

/-- Literal positive-gap rows are a lift of a ribbon profile. Each coarse row is length
`(r_i - m)/a` in candidate order, and the sum of these lengths is the source total. -/
theorem regroup_positive_profile {a m n ℓ : ℕ} (ha : 2 ≤ a) (hma : m < a)
    (P : CornerGluing.Profile n) (hg : ∀ j, P.g j = m)
    (k : Fin ℓ → ℕ) (hk : ∀ i, 0 < k i)
    (hrows : P.rowMultiset = (univ : Finset (Fin ℓ)).val.map (fun i => m + a * k i)) :
    ∃ Q : SkewGluing.Profile n, (∀ i, Q.r i = (P.r i - m) / a) ∧ (∀ j, Q.g j = 0) ∧
      Q.rowMultiset = (univ : Finset (Fin ℓ)).val.map k ∧
      Plan.IsRibbon Q.cells ∧ Q.cells.card = ∑ i, k i ∧
      (rowMark (⟨a, m, ha, hma⟩ : RowShift)).compose Q.cells = P.cells := by
  classical
  have ha₀ : 0 < a := by omega
  let d (i : Fin (n + 1)) := (P.r i - m) / a
  have hlen (i : Fin (n + 1)) : ∃ x : Fin ℓ, P.r i = m + a * k x := by
    have hmem : P.r i ∈ P.rowMultiset := by
      unfold CornerGluing.Profile.rowMultiset
      exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩
    rw [hrows] at hmem
    obtain ⟨x, _, he⟩ := Multiset.mem_map.mp hmem
    exact ⟨x, he.symm⟩
  have decode (x : Fin ℓ) : (m + a * k x - m) / a = k x := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ ha₀]
  have hd (i : Fin (n + 1)) : 0 < d i ∧ P.r i = a * d i + m := by
    obtain ⟨x, hx⟩ := hlen i
    have he : d i = k x := by dsimp [d]; rw [hx, decode]
    rw [he]
    exact ⟨hk x, hx.trans (Nat.add_comm _ _)⟩
  let Q : SkewGluing.Profile n :=
    ⟨d, fun _ => 0, fun i => (hd i).1, fun j => (hd j.castSucc).1, fun j => (hd j.succ).1⟩
  have hQ : Q.rowMultiset = (univ : Finset (Fin ℓ)).val.map k := by
    have he := congrArg (Multiset.map (fun r : ℕ => (r - m) / a)) hrows
    rw [CornerGluing.Profile.rowMultiset, Multiset.map_map, Multiset.map_map] at he
    change Q.rowMultiset = _ at he
    simpa only [Function.comp_def, decode] using he
  have hQc := Q.isConnectedSkew_cells
  have hI : CornerGluing.diagramInterior Q.cells = ∅ := by
    apply card_eq_zero.mp
    change (CornerGluing.diagramInterior (toCornerProfile Q).cells).card = 0
    rw [(toCornerProfile Q).interior_card_eq_sum_g]
    simp [Q, toCornerProfile]
  have hQR : Plan.IsRibbon Q.cells := by
    refine ⟨hQc, ?_⟩
    have h := CornerGluing.card_eq_span_add_interior hQc.1
    change Q.cells.card = span Q.cells + (CornerGluing.diagramInterior Q.cells).card at h
    simpa only [hI, card_empty, add_zero] using h
  have hcard : Q.cells.card = ∑ i, k i := by
    rw [Q.card_cells]
    exact congrArg Multiset.sum hQ
  let S : RowShift := ⟨a, m, ha, hma⟩
  have hP : Q.lift S = skewProfile P := by
    apply SkewGluing.Profile.ext
    · funext i
      exact (hd i).2.symm
    · funext j
      change a * 0 + m = P.g j
      simpa using (hg j).symm
  refine ⟨Q, fun _ => rfl, fun _ => rfl, hQ, hQR, hcard, ?_⟩
  have h := rowMark_compose_translate_cells S Q 0 0
  have e : ((0, 0) : ℤ × ℤ) = 0 := rfl
  have he : (skewProfile P).cells = P.cells := rfl
  simpa only [e, sub_zero, mul_zero, add_zero, translate_zero, hP, he] using h

private theorem block_index {a m k i : ℕ} (ha : 0 < a) (hk : 0 < k) :
    i < a * k + m ↔ ∃ j < k, ∃ l < a + m, i = a * j + l := by
  constructor
  · intro hi
    let j := min (i / a) (k - 1)
    have hj : j < k := (min_le_right _ _).trans_lt (Nat.sub_lt hk Nat.one_pos)
    have hj' : a * j ≤ i := by
      have he := Nat.mul_le_mul_left a (min_le_left (i / a) (k - 1))
      exact he.trans (by simpa only [mul_comm] using Nat.div_mul_le_self i a)
    refine ⟨j, hj, i - a * j, ?_, by omega⟩
    by_cases h : i / a ≤ k - 1
    · have hq : j = i / a := min_eq_left h
      have hlt := Nat.mod_lt i ha
      have he := Nat.mod_add_div i a
      rw [hq]
      omega
    · have hq : j = k - 1 := min_eq_right (by omega)
      have he : a * (k - 1) + a = a * k := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      rw [hq]
      omega
  · rintro ⟨j, hj, l, hl, rfl⟩
    have he := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at he
    omega

/-- A row of `a*k+m` fine copies is the union of the literal `a+m` copy windows
starting at the fine indices `a*j`, for `j<k`. This is an equality of placed cells. -/
theorem regroup_row_power (η : MarkedInner) {a m k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    η.compose (rowCells 0 ((a * k + m : ℕ) : ℤ)) =
      (range k).biUnion (fun j => translate (((a * j : ℕ) : ℤ) • η.v)
        (η.compose (rowCells 0 ((a + m : ℕ) : ℤ)))) := by
  classical
  have hlen : 1 ≤ a * k + m := (Nat.mul_pos ha hk).trans_le (Nat.le_add_right _ _)
  have hwin : 1 ≤ a + m := ha.trans_le (Nat.le_add_right _ _)
  ext x
  rw [mem_compose_rowCells hlen]
  simp only [mem_biUnion, mem_range, mem_translate, mem_compose_rowCells hwin]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨j, hj, l, hl, rfl⟩ := (block_index ha hk).mp hi
    refine ⟨j, hj, l, hl, ?_⟩
    convert hx using 1
    push_cast
    rw [add_smul]
    abel
  · rintro ⟨j, hj, l, hl, hx⟩
    refine ⟨a * j + l, (block_index ha hk).mpr ⟨j, hj, l, hl, rfl⟩, ?_⟩
    convert hx using 1
    push_cast
    rw [add_smul]
    abel

/-- The proposed coarse lower mark is not a chosen subset of the end intersection:
its cells are exactly the first `m` fine copies. -/
theorem regroup_end_intersection {η : MarkedInner} (hη : η.IsLegal) {a m : ℕ}
    (hm : 0 < m) (hma : m < a) :
    let G := η.compose (rowCells 0 ((a + m : ℕ) : ℤ))
    G.filter (fun x => x + (a : ℤ) • η.v ∈ G) = η.compose (rowCells 0 (m : ℤ)) := by
  let G := η.compose (rowCells 0 ((a + m : ℕ) : ℤ))
  let U := toCornerMark η
  have hU := toCornerMark_isLegal hη
  have hwin : 1 ≤ a + m := by omega
  have hp : 0 < η.period := hη.period_pos
  have hw : (η.width : ℤ) < η.period := hη.2.2.1.2
  have bound (i : ℕ) {x : ℤ × ℤ} (hx : x - (i : ℤ) • η.v ∈ η.E) :
      minContent η.E + (i : ℤ) * η.period ≤ content x ∧
        content x ≤ minContent η.E + (i : ℤ) * η.period + η.period + η.width - 1 := by
    have hh : x ∈ CornerGluing.translate ((i : ℤ) • U.v) U.E :=
      CornerGluing.mem_translate.mpr hx
    have hb := hU.rowCopy_bounds hh
    change minContent η.E + (i : ℤ) * η.period ≤ content x ∧
      content x ≤ minContent η.E + (i : ℤ) * η.period + η.period + ((U.width : ℕ) : ℤ) - 1 at hb
    rw [show U.width = η.width from toCornerMark_width η] at hb
    exact hb
  ext x
  change x ∈ G.filter (fun y => y + (a : ℤ) • η.v ∈ G) ↔ _
  simp only [G, mem_filter, mem_compose_rowCells hwin, mem_compose_rowCells hm]
  constructor
  · rintro ⟨⟨i, hi, hx⟩, ⟨j, hj, hx'⟩⟩
    by_cases him : i < m
    · exact ⟨i, him, hx⟩
    have h₁ := (bound i hx).1
    have h₂ := (bound j hx').2
    rw [content_add, MarkedInner.content_smul] at h₂
    change content x + (a : ℤ) * η.period ≤ _ at h₂
    have he : (i : ℤ) + a ≤ (j : ℤ) + 1 := by
      by_contra! h
      have h' : (j : ℤ) + 2 ≤ i + a := by omega
      nlinarith [mul_le_mul_of_nonneg_right h' hp.le]
    have hj' : j = a + (m - 1) := by omega
    refine ⟨m - 1, by omega, ?_⟩
    convert hx' using 1
    rw [hj']
    push_cast
    rw [add_smul]
    abel
  · rintro ⟨i, hi, hx⟩
    refine ⟨⟨i, by omega, hx⟩, a + i, by omega, ?_⟩
    convert hx using 1
    push_cast
    rw [add_smul]
    abel

/-- The literal overlapping coarse mark on the fine row power. No legality is assumed. -/
def overlappingRowMark (η : MarkedInner) (a m : ℕ) : MarkedInner where
  E := η.compose (rowCells 0 ((a + m : ℕ) : ℤ))
  W := η.compose (rowCells 0 (m : ℤ))
  v := (a : ℤ) • η.v
  case := η.case

/-- The coarse collar has the printed width and is exactly the full end intersection.
The coarse displacement has the common composition period. -/
theorem overlappingRowMark_geometry {η : MarkedInner} (hη : η.IsLegal) {a m : ℕ}
    (hm : 0 < m) (hma : m < a) :
    let μ := overlappingRowMark η a m
    μ.W = μ.fullIntersection ∧
      μ.period = (a : ℤ) * η.period ∧
      (μ.width : ℤ) = (m : ℤ) * η.period + η.width ∧ μ.IsNarrow := by
  let μ := overlappingRowMark η a m
  have hI : μ.W = μ.fullIntersection := (regroup_end_intersection hη hm hma).symm
  have hp : μ.period = (a : ℤ) * η.period := by
    change content ((a : ℤ) • η.v) = _
    exact MarkedInner.content_smul _ _
  have hV := isConnectedSkew_rowCells (s := 0) (e := (m : ℤ)) (by exact_mod_cast hm)
  have hw := MarkedInner.span_compose hV hη
  have hw' : (μ.width : ℤ) = (m : ℤ) * η.period + η.width := by
    change (span (η.compose (rowCells 0 (m : ℤ))) : ℤ) = _
    simpa [span_rowCells] using hw
  refine ⟨hI, hp, hw', Int.natCast_nonneg _, ?_⟩
  rw [hp, hw']
  have hq := hη.period_pos
  have hu := hη.2.2.1.2
  have hle : (m : ℤ) + 1 ≤ a := by exact_mod_cast (show m + 1 ≤ a by omega)
  have h := mul_le_mul_of_nonneg_right hle hq.le
  linarith

private theorem row_function (j : ℕ+) : cellSchur (rowCells 0 (j : ℤ)) = X j := by
  have h := SkewMarkedFactor.cellSchur_rowCells (j : ℕ)
  rw [h]
  exact SkewGluing.hh_pnat j

private theorem hall_normalizer_zero {μ : MarkedInner} (hμ : μ.IsLegal)
    (Q : Diagram) {s : ℕ} (hs : 1 ≤ s) :
    pDeriv (s * μ.period.toNat) (fullNormalizer μ Q) = 0 := by
  unfold fullNormalizer
  exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
    (normalization_killed hμ.readoutLegal Q hs)

private theorem row_lift_short_image (S : RowShift) {A Y : Diagram}
    (hA : Plan.IsRibbon A) {K : ℕ} (hK : 2 ≤ K) (hcard : A.card = K)
    (hC : cellSchur Y = cellSchur ((rowMark S).compose A)) (q ρ : ℚ)
    (j : ℕ+) (hj : (j : ℕ) = S.q + S.w) :
    ∃ c : ℚ, fullNormalizer (rowMark S) A *
        mixedOp q ρ (S.q * (K - 1)) (cellSchur Y) =
      C c * ooChi (rowMark S) ^ (K - 1) * X j := by
  let μ := rowMark S
  let s := K - 1
  have hs : 0 < s := by dsimp [s]; omega
  have hμ : μ.IsLegal := rowMark_isLegal S
  have ho : μ.IsOrdinary := by simp [μ, rowMark, MarkedInner.IsOrdinary, AttachCase.IsMixed]
  have hμp : μ.period.toNat = S.q := by rw [show μ.period = S.q from rowMark_period S]; simp
  have hμp' : (μ.period : ℚ) = S.q := by exact_mod_cast rowMark_period S
  have hclock : s * μ.period.toNat = S.q * (K - 1) := by rw [hμp, mul_comm]
  have hV := oo_weighted_covariance hμ ho hs (cellSchur A)
  have hH := oo_hall_covariance hμ ho hs (cellSchur A)
  rw [compositionMap_cellSchur hμ hA.1, Derivation.leibniz, vKilled_fullNormalizer hμ A s hs,
    hclock, ← hC] at hV
  rw [compositionMap_cellSchur hμ hA.1, Derivation.leibniz, hall_normalizer_zero hμ A hs,
    hclock, ← hC] at hH
  simp only [smul_eq_mul, mul_zero, add_zero, show ooSigma μ = 1 by rfl, one_mul] at hV hH
  let T := mixedOp (q * S.q) (q * (ordTheta μ : ℚ) + ρ) s (cellSchur A)
  have he : fullNormalizer μ A * mixedOp q ρ (S.q * (K - 1)) (cellSchur Y) =
      ooChi μ ^ s * compositionMap μ T := by
    have hc (x : ℚ) : compositionMap μ (C x) = C x := by
      rw [← MvPolynomial.algebraMap_eq]
      exact AlgHom.commutes _ x
    rw [mixedOp_apply, hμp'] at hV
    simp only [map_add, map_mul, hc] at hV
    rw [mixedOp_apply]
    dsimp only [T]
    simp only [mixedOp_apply, map_add, map_mul, hc]
    linear_combination C q * hV + C ρ * hH
  have hwt := (mixedOp_homogeneous (q * S.q) (q * (ordTheta μ : ℚ) + ρ) hs
    (isWeightedHomogeneous_cellSchur hA.1.1)).1
  change IsWeightedHomogeneous degWeight T (A.card - s) at hwt
  rw [hcard, show K - s = 1 by dsimp [s]; omega] at hwt
  obtain ⟨c, hc⟩ := homogeneous_one hwt
  have hx : compositionMap μ (hPos 1) = X j := by
    have e : (hPos 1 : Lambda) = X (1 : ℕ+) := rfl
    rw [e, compositionMap_X_one]
    change cellSchur (rowCells 0 ((S.q : ℤ) + S.w)) = X j
    have eh : (j : ℤ) = (S.q : ℤ) + S.w := by exact_mod_cast hj
    rw [← eh, row_function]
  rw [he, hc, map_mul, show compositionMap μ (C c) = C c by
    rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ c, hx]
  exact ⟨c, by ring⟩

/-- Mixed fine covariance forces the aligned Hall derivative on the ordinary source to vanish. -/
theorem source_hall_zero_of_mixed_fine {ω η : MarkedInner}
    (hω : ω.IsLegal) (hη : η.IsLegal) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    {D C : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    {s r : ℕ} (hs : 0 < s) (hr : 0 < r) (hclock : s * ω.period.toNat = r * η.period.toNat) :
    pDeriv s (cellSchur D) = 0 := by
  have hParent := mixed_period_derivative_zero hη.readoutLegal hm hC hr
  rw [← hPar, ← hclock] at hParent
  have h := oo_hall_covariance hω ho hs (cellSchur D)
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, hall_normalizer_zero hω D hs,
    hParent] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  have hσ : ooSigma ω ≠ 0 := by unfold ooSigma; split <;> norm_num
  have hχ := (weightedCov_ordinary hω ho).ne_zero hω
  apply compositionMap_injective hω
  rw [map_zero]
  exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hσ (pow_ne_zero _ hχ))

private theorem fine_weight {Y V : Diagram} (hY : IsConnectedSkew Y) (hV : Plan.IsRibbon V)
    {a K t : ℕ} (ha : 0 < a) (hK : 2 ≤ K)
    (hspan : span Y = span V + a * K)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = t)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    {q ρ : ℚ} {T : Lambda} (hT0 : T ≠ 0)
    (hT : mixedOp q ρ (a * (K - 1)) (cellSchur Y) = cellSchur V ^ t * T) :
    IsWeightedHomogeneous degWeight T (a + span V) := by
  have hI : (CornerGluing.diagramInterior Y).card = t * span V := by
    rw [CornerGluing.card_eq_sum_edgeComponents]
    calc
      _ = ∑ _Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y), span V := by
        refine sum_congr rfl fun Z hZ => ?_
        obtain ⟨hr, hs⟩ := hcomp Z hZ
        rw [hr.2, span_eq_of_cellSchur_eq hr.1 hV.1 hs]
      _ = _ := by rw [sum_const, hCt, Nat.nsmul_eq_mul]
  have hYCard := CornerGluing.card_eq_span_add_interior hY.1
  change Y.card = span Y + (CornerGluing.diagramInterior Y).card at hYCard
  rw [hspan, hI] at hYCard
  have hsize : Y.card - a * (K - 1) = t * span V + (a + span V) := by
    have he := congrArg (a * ·) (show K - 1 + 1 = K by omega)
    rw [Nat.mul_add, mul_one] at he
    omega
  have hG0 : cellSchur V ^ t ≠ 0 := pow_ne_zero _ (irreducible_cellSchur_connected hV.1).ne_zero
  have hG : IsWeightedHomogeneous degWeight (cellSchur V ^ t) (t * span V) := by
    simpa only [hV.2, Nat.nsmul_eq_mul] using (isWeightedHomogeneous_cellSchur hV.1.1).pow t
  have hs : 0 < a * (K - 1) := Nat.mul_pos ha (by omega)
  have h := (mixedOp_homogeneous q ρ hs (isWeightedHomogeneous_cellSchur hY.1)).1
  rw [hT, hsize] at h
  obtain ⟨n, hn⟩ := exists_isWeightedHomogeneous_of_mul hT0 hG0 (by rw [mul_comm]; exact h)
  have he := (hG.mul hn).inj_right (mul_ne_zero hG0 hT0) h
  rwa [Nat.add_left_cancel he] at hn

private theorem row_factor_of_fine_short (S : RowShift) {A Y V : Diagram}
    (hA : Plan.IsRibbon A) {K t : ℕ} (hK : 2 ≤ K) (hcard : A.card = K)
    (hY : cellSchur Y = cellSchur ((rowMark S).compose A)) (hV : Plan.IsRibbon V)
    (hm : S.w = span V) (j : ℕ+) (hj : (j : ℕ) = S.q + S.w)
    {q ρ : ℚ} {T : Lambda} (hT0 : T ≠ 0)
    (hw : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hT : mixedOp q ρ (S.q * (K - 1)) (cellSchur Y) = cellSchur V ^ t * T) :
    ∃ d : ℚ, d ≠ 0 ∧ T = d • X j := by
  let μ := rowMark S
  obtain ⟨c, hc⟩ := row_lift_short_image S hA hK hcard hY q ρ j hj
  rw [hT, ← mul_assoc] at hc
  have hN0 := SkewRibbonPeriod.fullNormalizer_ne_zero (rowMark_isLegal S) A
  have hLow : IsBelow (j : ℕ) (fullNormalizer μ A * cellSchur V ^ t) := by
    have hμp : μ.period.toNat = S.q := by rw [show μ.period = S.q from rowMark_period S]; simp
    have hN := fullNormalizer_mem_supported (rowMark_isLegal S) A
    change IsBelow μ.period.toNat _ at hN
    rw [hμp] at hN
    have hNV : IsBelow (j : ℕ) (fullNormalizer μ A) :=
      supported_mono (fun _ h => h.trans_le (by omega : S.q ≤ (j : ℕ))) hN
    have hGV : IsBelow (j : ℕ) (cellSchur V) :=
      supported_mono (fun _ h => h.trans_lt (by have := S.two_le_q; omega : span V < (j : ℕ)))
        (cellSchur_mem_smallGens hV.1.1)
    exact hNV.mul (hGV.pow t)
  have hDvd : (X j : Lambda) ∣ T := by
    have hp : Prime (X j : Lambda) := X_prime
    refine (hp.dvd_or_dvd (show (X j : Lambda) ∣ _ * T by
      rw [hc]
      exact dvd_mul_left _ _)).resolve_left ?_
    intro hd
    obtain ⟨U, hU⟩ := hd
    have hL0 : fullNormalizer μ A * cellSchur V ^ t ≠ 0 :=
      mul_ne_zero hN0 (pow_ne_zero _ (irreducible_cellSchur_connected hV.1).ne_zero)
    have hU0 : U ≠ 0 := fun e => hL0 (by rw [hU, e, mul_zero])
    have hz := degreeOf_zero_of_supported hLow (k := j) (lt_irrefl (j : ℕ))
    rw [hU, degreeOf_mul_eq (X_ne_zero _) hU0, degreeOf_X_self] at hz
    omega
  obtain ⟨U, hU⟩ := hDvd
  have hU0 : U ≠ 0 := fun e => hT0 (by rw [hU, e, mul_zero])
  have h := hw
  rw [hU, mul_comm] at h
  obtain ⟨l, hl⟩ := exists_isWeightedHomogeneous_of_mul hU0 (X_ne_zero _) h
  have he := (hl.mul (isWeightedHomogeneous_X ℚ degWeight j)).inj_right
    (mul_ne_zero hU0 (X_ne_zero _)) h
  have hl0 : l = 0 := by
    change l + (j : ℕ) = (j : ℕ) at he
    omega
  rw [hl0] at hl
  let d := U.coeff 0
  have hd : U = C d := hl.weightedHomogeneousComponent_same.symm.trans
    (weightedHomogeneousComponent_zero U (fun i : ℕ+ => i.pos.ne'))
  refine ⟨d, (fun h => hU0 (by rw [hd, h, map_zero])), ?_⟩
  rw [hU, hd, MvPolynomial.smul_eq_C_mul, mul_comm]

private theorem positive_primitive_part {P : Lambda} (hP : P ≠ 0) :
    ∃ c : ℚ, 0 < c ∧ ∃ P₀ : Lambda, IsPrimitiveIntegral P₀ ∧ P = c • P₀ := by
  obtain ⟨u, hu, hp⟩ := exists_primitive_smul hP
  rcases lt_or_gt_of_ne hu with hn | hp'
  · refine ⟨(-u)⁻¹, inv_pos.mpr (neg_pos.mpr hn), -(u • P), hp.neg, ?_⟩
    rw [← neg_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hu), one_smul]
  · exact ⟨u⁻¹, inv_pos.mpr hp', u • P, hp, by rw [smul_smul, inv_mul_cancel₀ hu, one_smul]⟩

private theorem normalized_of_fine_row {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω) (hηCov : WeightedCov η χη ρη)
    {V : Diagram} (hV : Plan.IsRibbon V) {a b : ℕ}
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    (hΦ : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E)
    {R T ε : Lambda} (hε : IsSign ε)
    (hR : IsWeightedHomogeneous degWeight R (b + 1))
    (j : ℕ+) (hj : (j : ℕ) = a + span V)
    (hT : IsWeightedHomogeneous degWeight T (j : ℕ))
    (hRtop : R.coeff (Finsupp.single b.succPNat 1) ≠ 0)
    {d : ℚ} (hd : d ≠ 0) (hTd : T = d • X j)
    (hId : χω ^ b * compositionMap η T = ε * fullNormalizer η V * χη ^ a * compositionMap ω R) :
    IntegralPolynomial ((R.coeff (Finsupp.single b.succPNat 1))⁻¹ • R) := by
  let e := R.coeff (Finsupp.single b.succPNat 1)
  obtain ⟨u, hu, htop⟩ := top_coeff_eq hω hη hωCov hηCov hV hclock hL hΦ b.succPNat j
    rfl hj hR hT hε hId
  have ht : T.coeff (Finsupp.single j 1) = d := by rw [hTd, coeff_smul, coeff_X_same, smul_eq_mul, mul_one]
  have ha : |e| = |d| := by
    rw [ht] at htop
    rw [htop, abs_mul]
    rcases hu with rfl | rfl <;> simp [e]
  obtain ⟨c, hc, R₀, hRp, hRc⟩ := positive_primitive_part (P := R) (fun h => hRtop (by simp [h]))
  have hp : IsPrimitiveIntegral (X j : Lambda) :=
    isPrimitiveIntegral_of_coeff (integral_polynomial_X _) (Or.inl (coeff_X_same _))
  have hTscale : ∃ T₀ : Lambda, IsPrimitiveIntegral T₀ ∧ T = |d| • T₀ := by
    rcases lt_or_gt_of_ne hd with h | h
    · refine ⟨-X j, hp.neg, ?_⟩
      rw [abs_of_neg h, smul_neg, ← neg_smul, neg_neg, hTd]
    · exact ⟨X j, hp, by rwa [abs_of_pos h]⟩
  obtain ⟨T₀, hTp, hTc⟩ := hTscale
  have hcc := content_eq_of_identity hη hω hωCov hηCov (V := V) hε hRp hTp
    (abs_pos.mpr hd) hc (by simpa only [← hRc, ← hTc] using hId)
  have hce : |e| = c := ha.trans hcc
  change IntegralPolynomial (e⁻¹ • R)
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h] at hce
    rw [hce, hRc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hRp.1
  · rw [abs_of_nonpos h] at hce
    have h' : e = -c := by linarith
    have h'' : (-c)⁻¹ * c = -1 := by field_simp
    rw [h', hRc, smul_smul, h'', neg_one_smul]
    exact hRp.neg.1

/-- The direct weighted construction for the positive-gap branch. The source may have zero
joins. When its Hall output vanishes, its short quotient can be recognized with any positive
phase below the source period, without changing the original quotient or supplied mark. -/
theorem positive_gap_weighted_probes {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    {χω χη : Lambda} {ρω ρη : ℤ}
    (hωCov : WeightedCov ω χω (ρω : ℚ)) (hηCov : WeightedCov η χη (ρη : ℚ))
    (hphase : |(ρω : ℚ)| < (ω.period : ℚ))
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hV : Plan.IsRibbon V)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      cellSchur Z = cellSchur V)
    {a b n : ℕ} (hb : 2 ≤ b) (ha : 2 ≤ a) (hm : span V < a)
    (hclock : b * ω.period.toNat = a * η.period.toNat)
    (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)) (hG : SectionGrid W B)
    (hWa : W.a = b) (hWm : W.m = 1)
    (hDt : (CornerGluing.diagramInterior D).card = W.t)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = W.t)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hYP : Y = translate v P.cells)
    (hgap : ∀ j, P.g j = span V)
    (hrows : P.rowMultiset = (univ : Finset (Fin (W.t + 1))).val.map
      (fun i : Fin (W.t + 1) => span V + a * W.k (i : ℕ)))
    (hθ : 0 < ρω ∨ pDeriv W.shift (cellSchur D) = 0) :
    let K := ∑ i ∈ range (W.t + 1), W.k i
    ∃ J F : Diagram, Plan.IsRibbon J ∧ Plan.IsRibbon F ∧ J.card = b + 1 ∧ F.card = a + span V ∧
      (Chart.mk J ω).IsProperLegal ∧ (Chart.mk F η).IsProperLegal ∧
      cellSchur (ω.compose J) = cellSchur (η.compose F) ∧
      (ω.compose J).card = (η.compose F).card ∧
      (ω.compose J).card ≤ (ω.compose D).card - b * ω.period.toNat * (K - 1) ∧
      (ω.compose J).card < (ω.compose D).card := by
  classical
  let K := ∑ i ∈ range (W.t + 1), W.k i
  have hKt : W.t + 1 ≤ K := by
    simpa [K] using (Finset.sum_le_sum (s := range (W.t + 1))
      (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i))
  have hK : 2 ≤ K := by have := W.t_pos; omega
  have hWshift : W.shift = b * (K - 1) := by
    rw [shift_eq_of_total W (show ∑ i ∈ range (W.t + 1), W.k i = K from rfl), hWa]
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  obtain ⟨Q, -, -, -, hQ, hQsize, hLift⟩ := regroup_positive_profile ha hm P hgap
    (fun i : Fin (W.t + 1) => W.k (i : ℕ)) (fun i => W.k_pos i) hrows
  have hQK : Q.cells.card = K := hQsize.trans (Fin.sum_univ_eq_sum_range _ _)
  let S : RowShift := ⟨a, span V, ha, hm⟩
  have hYgeo : Y = translate v ((rowMark S).compose Q.cells) :=
    hYP.trans (congrArg (SkewGluing.translate v) hLift.symm)
  have hYschur : cellSchur Y = cellSchur ((rowMark S).compose Q.cells) := by
    rw [hYgeo, cellSchur_translate]
  have hYspan : span Y = span V + a * K := by
    have h := MarkedInner.span_compose hQ.1 (rowMark_isLegal S)
    rw [rowMark_period, rowMark_width, ← hQ.2, hQK] at h
    rw [hYgeo, span_translate]
    change (span ((rowMark S).compose Q.cells)) = span V + a * K
    exact_mod_cast (show (span ((rowMark S).compose Q.cells) : ℤ) =
      (span V : ℤ) + (a : ℤ) * K by
      change (span ((rowMark S).compose Q.cells) : ℤ) = (K : ℤ) * a + span V at h
      linear_combination h)
  have hW : OutsideDeterminant.HeightTwo B.profile :=
    OutsideDeterminant.heightTwo_of_discrete B.translation B.diagram_eq hdis
  have hDspan : span D = 1 + b * K :=
    (OrdinaryNarrowFinish.source_span_on_grid W B hW hG).trans (by
      simp only [BandLattice.span, BandLattice.sink, BandLattice.source, hWm, hWa, K])
  have hg (i : Fin W.t) : B.entry i.succ i.castSucc = X 1 := by
    apply B.singleton_entry i.succ i.castSucc
    change outsideSink B i.castSucc = outsideSource B i.succ + 1
    have e := hG.band i
    rw [hWm, Nat.cast_one] at e
    omega
  obtain ⟨R, T, _, _, hRw, _, hRtop, hnT, hR, hT, _, _⟩ :=
    MixedHighQuotients.high_quotients_of_section_grid hωl hηl hωCov hηCov hphase hη.1 hV.1
      hPar hinner hdis (a := a) (b := b) (K := K) (by omega) hb hclock W B hG hWm hWa hDt rfl
  have hT0 : T ≠ 0 := fun h => hnT (by rw [h]; exact dvd_zero _)
  have hcomp' (Z : Diagram) (hZ : Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)) :
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V := by
    have hc := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hZ
    exact ⟨⟨hc, (SkewGluing.card_eq_of_cellSchur_eq hV.1 hc.1 (hcomp Z hZ)).trans
      (hV.2.trans (span_eq_of_cellSchur_eq hc hV.1 (hcomp Z hZ)).symm)⟩, hcomp Z hZ⟩
  let j : ℕ+ := ⟨a + span V, by omega⟩
  have hTw : IsWeightedHomogeneous degWeight T (j : ℕ) :=
    fine_weight hη.1 hV (by omega) hK hYspan hCt hcomp' hT0 hT
  obtain ⟨d, hd, hTd⟩ := row_factor_of_fine_short S hQ hK hQK hYschur hV rfl j rfl hT0 hTw hT
  have hLm : 0 < span V := card_pos.mpr (hV.1.2.1.image _)
  have hL : span ω.E = span V * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hV.1 hηl
    rw [span_eq_of_cellSchur_eq (hηl.isConnectedSkew_compose hV.1) hωl.1.1 hinner,
      ← Int.toNat_of_nonneg hηl.period_pos.le] at h
    exact_mod_cast h
  have hΦ : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hηl hV.1, hinner]
  obtain ⟨ε, hε, hId⟩ := exact_high_identity hωl hηl hωCov hηCov hω.1 hη.1 hPar
    (by omega) (by omega) hK W.t_pos hclock hdis hDt hDspan hV hcomp' hCt hYspan
    hinner.symm hL hR.symm hT.symm
  have hIR := normalized_of_fine_row hωl hηl hωCov hηCov hV hclock hL hΦ
    hε hRw j rfl hTw hRtop hd hTd hId
  have hR' : mixedOp (ω.period : ℚ) (ρω : ℚ) W.shift (cellSchur D) = X 1 ^ W.t * R := by
    rw [hWshift]
    exact hR
  obtain ⟨θ, hθ0, hθp, hRQ⟩ : ∃ θ : ℚ, 0 < θ ∧ θ < (ω.period : ℚ) ∧
      mixedOp (ω.period : ℚ) θ W.shift (cellSchur D) = X 1 ^ W.t * R := by
    rcases hθ with hpos | hzero
    · have hpos' : 0 < (ρω : ℚ) := by exact_mod_cast hpos
      exact ⟨(ρω : ℚ), hpos', (abs_lt.mp hphase).2, hR'⟩
    · have hp : (0 : ℚ) < ω.period := by exact_mod_cast hωl.period_pos
      refine ⟨(ω.period : ℚ) / 2, by linarith, by linarith, ?_⟩
      have e : mixedOp (ω.period : ℚ) ((ω.period : ℚ) / 2) W.shift (cellSchur D) =
          mixedOp (ω.period : ℚ) (ρω : ℚ) W.shift (cellSchur D) := by
        simp only [mixedOp_apply, hzero, mul_zero, add_zero]
      exact e.trans hR'
  have hEnds := sourceEndWords hW hG hWm
  obtain ⟨hf, hl⟩ := hEnds.complements (ω.period : ℚ) θ
  obtain ⟨J, hJ, hJsize, c, hc, hJR⟩ := probe_realize_of_actual_pencil
    W B hW hG (X_ne_zero 1) hg (ω.period : ℚ) θ hθ0 hθp hEnds hf hl
    (j := b.succPNat) (by simp [hWa, hWm]) hRQ hRtop hIR
  rw [hWa, hWm] at hJsize
  let F := rowCells 0 (j : ℤ)
  have hFc := isConnectedSkew_rowCells (s := 0) (e := (j : ℤ)) (by exact_mod_cast j.pos)
  have hFcard : F.card = (j : ℕ) := SkewGluing.card_rowCells (j : ℕ)
  have hF : Plan.IsRibbon F := ⟨hFc, hFcard.trans (by simp [F, span_rowCells])⟩
  have hFsize : F.card = a + span V := hFcard
  have hTF : T = d • cellSchur F := by rw [hTd, show cellSchur F = X j from row_function j]
  have hJlegal : (Chart.mk J ω).IsProperLegal :=
    ⟨hJ.1, (show 2 ≤ J.card by omega), hω.2.2.1, hωl⟩
  have hFlegal : (Chart.mk F η).IsProperLegal :=
    ⟨hF.1, (show 2 ≤ F.card by omega), hη.2.2.1, hηl⟩
  obtain ⟨_, _, hEq, _, _, hle, hlt⟩ := MixedProbeConsumers.equal_smaller_composites
    hωl hηl hωCov hω.1 hJ hF hb hK hclock hJsize hFsize hLm hL hc hd hJR hTF hR hId
  have hJC := hωl.isConnectedSkew_compose hJ.1
  have hFC := hηl.isConnectedSkew_compose hF.1
  exact ⟨J, F, hJ, hF, hJsize, hFsize, hJlegal, hFlegal, hEq,
    SkewGluing.card_eq_of_cellSchur_eq hFC hJC.1 hEq, hle, hle.trans_lt hlt⟩

/-- The uniform positive-gap branch of `prop:older-probe-consumers`. The row data are
the outputs of `supplied_gap_test`, not inferred from a gauge-changed candidate. -/
theorem uniform_positive_gap_exclusion {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hV : Plan.IsRibbon V)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      cellSchur Z = cellSchur V)
    (hβ : 2 ≤ span V) (hStrict : η.period < ω.period)
    {a b n : ℕ} {d : ℤ} (hb : 2 ≤ b) (hm : span V < a)
    (hcop : IsCoprime (a : ℤ) b) (hd : 0 < d)
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)) (hG : SectionGrid W B)
    (hWa : W.a = b) (hWm : W.m = 1)
    (hDt : (CornerGluing.diagramInterior D).card = W.t)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior Y)).card = W.t)
    (hκ : cellSchur (CornerGluing.diagramInterior Y) = cellSchur V ^ W.t)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hYP : Y = translate v P.cells)
    (hgap : ∀ j, P.g j = span V)
    (hrows : P.rowMultiset = (univ : Finset (Fin (W.t + 1))).val.map
      (fun i : Fin (W.t + 1) => span V + a * W.k (i : ℕ)))
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) : False := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hclock : b * ω.period.toNat = a * η.period.toNat := by
    have he : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hωl.period_pos.le, Int.toNat_of_nonneg hηl.period_pos.le, hp, hq]
      ring
    exact_mod_cast he
  have finish {χω χη : Lambda} {ρω ρη : ℤ}
      (hωCov : WeightedCov ω χω (ρω : ℚ)) (hηCov : WeightedCov η χη (ρη : ℚ))
      (hphase : |(ρω : ℚ)| < (ω.period : ℚ))
      (hθ : 0 < ρω ∨ pDeriv W.shift (cellSchur D) = 0) : False := by
    obtain ⟨J, F, hJ, hF, _, _, hJl, hFl, he, _, _, hArea⟩ :=
      positive_gap_weighted_probes hω hη hωCov hηCov hphase hPar hinner hdis hV hcomp
        hb (by omega) hm hclock W B hG hWa hWm hDt hCt P v hYP hgap hrows hθ
    exact MixedProbeConsumers.mixed_zero_join_rooted_exclusion hFl hJ.1 hJl.2.1
      (hωl.isConnectedSkew_compose hJ.1) (hηl.isConnectedSkew_compose hF.1)
      he hArea hStrict hmin hnl hKeys
  by_cases hmω : ω.case.IsMixed
  · obtain ⟨s, t, hφ⟩ := (dForm_legalNonempty hωl hmω).exists_phases
    have hw := weightedCov_mixed hωl hmω hφ
    have hph := MixedLongIdentity.mixed_long_phase_bound hωl hmω hφ
    have hθ := Or.inl (b := pDeriv W.shift (cellSchur D) = 0)
      (mixed_covariance_paper hωl hmω hφ).1.1
    by_cases hmη : η.case.IsMixed
    · obtain ⟨s', t', hφ'⟩ := (dForm_legalNonempty hηl hmη).exists_phases
      exact finish hw (weightedCov_mixed hηl hmη hφ') hph hθ
    · exact finish hw (weightedCov_ordinary hηl hmη) hph hθ
  · by_cases hmη : η.case.IsMixed
    · obtain ⟨s, t, hφ⟩ := (dForm_legalNonempty hηl hmη).exists_phases
      let K := ∑ i ∈ range (W.t + 1), W.k i
      have hK' : W.t + 1 ≤ K := by
        simpa [K] using (Finset.sum_le_sum (s := range (W.t + 1))
          (f := fun _ => 1) (g := W.k) (fun i _ => W.k_pos i))
      have hK : 2 ≤ K := by have := W.t_pos; omega
      have hWshift : W.shift = b * (K - 1) := by
        rw [shift_eq_of_total W (show ∑ i ∈ range (W.t + 1), W.k i = K from rfl), hWa]
      have hEqual : W.shift * ω.period.toNat = a * (K - 1) * η.period.toNat := by
        rw [hWshift, Nat.mul_right_comm b, hclock, Nat.mul_right_comm a]
      have hzero := source_hall_zero_of_mixed_fine hωl hηl hmω hmη hω.1 hη.1 hPar
        (W.m_pos.trans W.component_lt_shift) (Nat.mul_pos (by omega) (by omega)) hEqual
      exact finish (weightedCov_ordinary hωl hmω) (weightedCov_mixed hηl hmη hφ)
        (MixedLongIdentity.ordinary_long_phase_bound hωl) (Or.inr hzero)
    · have hpos : 0 < (CornerGluing.diagramInterior D).card := hDt.symm ▸ W.t_pos
      have hκ' : cellSchur (CornerGluing.diagramInterior Y) =
          cellSchur V ^ (CornerGluing.diagramInterior D).card := by rwa [hDt]
      have hdiv := OrdinaryBetaFinish.ordinary_beta_finish hω hη hmin hnl hmω hmη hPar
        hdis hpos hV hVmem hβ hκ' hinner hcop hd hb hp hq hKeys
      exact (not_lt_of_ge (Int.le_of_dvd hηl.period_pos hdiv)) hStrict

/-- The positive-gap exclusion with the literal candidate rows and the component power
supplied by the proved gap test. Both branches of the source gap pattern are allowed. -/
theorem uniform_positive_gap_of_actual_charts {ω η : MarkedInner} {D Y V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk Y η).IsProperLegal)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : CornerGluing.HasDiscreteInterior D) (hV : IsConnectedSkew V)
    (hV₂ : 2 ≤ V.card)
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y))
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      cellSchur Z = cellSchur V)
    (hspace : ∀ A ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior Y),
      span A = span V → ∀ x ∈ A, (span V : ℤ) < content x - minContent Y ∧
        content x - minContent Y + 1 < (span Y : ℤ) - span V)
    (hStrict : η.period < ω.period)
    {a b n : ℕ} {d : ℤ} (hb : 2 ≤ b) (hm : span V < a)
    (hcop : IsCoprime (a : ℤ) b) (hd : 0 < d)
    (hp : ω.period = a * d) (hq : η.period = b * d)
    (W : BandLattice) (B : ProbeOutsideBoard D (W.t + 1)) (hG : SectionGrid W B)
    (hWa : W.a = b) (hWm : W.m = 1)
    (hDt : (CornerGluing.diagramInterior D).card = W.t)
    (P : CornerGluing.Profile n) (v : ℤ × ℤ) (hYP : Y = translate v P.cells)
    (hPositive : ∀ j, 0 < P.g j)
    (hmin : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hnl : ¬ GluingCore.LineInner (toCornerMark ω).toGluing)
    (hKeys : ∀ G : Diagram, GluingCore.IsConnectedSkew G → G.card < (ω.compose D).card →
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur G)) : False := by
  have hωl := hω.2.2.2
  have hηl := hη.2.2.2
  have hclock : b * ω.period.toNat = a * η.period.toNat := by
    have he : (b : ℤ) * (ω.period.toNat : ℤ) = (a : ℤ) * (η.period.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hωl.period_pos.le, Int.toNat_of_nonneg hηl.period_pos.le, hp, hq]
      ring
    exact_mod_cast he
  have cov (μ : MarkedInner) (hμ : μ.IsLegal) :
      ∃ χ : Lambda, ∃ ρ : ℚ, WeightedCov μ χ ρ ∧ |ρ| < (μ.period : ℚ) := by
    by_cases hmix : μ.case.IsMixed
    · obtain ⟨s, t, hφ⟩ := (dForm_legalNonempty hμ hmix).exists_phases
      exact ⟨_, _, weightedCov_mixed hμ hmix hφ, MixedLongIdentity.mixed_long_phase_bound hμ hmix hφ⟩
    · exact ⟨_, _, weightedCov_ordinary hμ hmix, MixedLongIdentity.ordinary_long_phase_bound hμ⟩
  obtain ⟨χω, ρω, hωCov, hw⟩ := cov ω hωl
  obtain ⟨χη, ρη, hηCov, _⟩ := cov η hηl
  obtain ⟨_, _, hVR, hCt, hκ, _, hRow, _⟩ := SuppliedGapTest.supplied_gap_test
    hωl hηl hη.1 hωCov hηCov hw hPar hinner hdis hV hV₂ hVmem hcomp hspace hb hclock
    W B hG hWa hWm hDt P v hYP
  obtain ⟨_, hgap, _, hrows⟩ := hRow hPositive
  have hβ : 2 ≤ span V := by rwa [← hVR.2]
  exact uniform_positive_gap_exclusion hω hη hPar hinner hdis hVR hVmem hcomp hβ
    hStrict hb hm hcop hd hp hq W B hG hWa hWm hDt hCt hκ P v hYP hgap hrows hmin hnl hKeys

end SkewPeriodComparison.UniformPositiveGapProbes
