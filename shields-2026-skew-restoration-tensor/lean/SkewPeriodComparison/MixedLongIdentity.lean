-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedLongIdentity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedLongIdentity.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedLongIdentity.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ExactHighIdentity
import SkewPeriodComparison.SeamHighLong
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonPeriod.Aligned.CurrentTools

/-!
# Long identities for actual marked charts

Both displays of `lem:long-high-identity`. The effective phases and signed multipliers
enter through `WeightedCov`, which includes the mixed and both ordinary readings.
The pullback does not require a uniform candidate inventory or a ribbon inherited outer.
-/

noncomputable section

namespace SkewPeriodComparison.MixedLongIdentity

open Finset MvPolynomial SkewGluing SkewMarkedFactor SkewRibbonPeriod
open SkewGluing.Plan

private abbrev corner (D : Diagram) := cellSchur (CornerGluing.diagramInterior D)

private abbrev normProduct (ω : MarkedInner) :=
  normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω

private theorem corner_nonzero {D : Diagram} (hD : IsSkew D) : corner D ≠ 0 := by
  change cellSchur (CornerGluing.diagramInterior D) ≠ 0
  rw [skewCellSchur_eq_corner (CornerGluing.IsSkew.interior hD)]
  exact CornerGluing.cellSchur_ne_zero _ _

private theorem span_compose_int {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) : (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.width :=
  MarkedInner.span_compose hD hω

private theorem weighted_chart {ω : MarkedInner} (hω : ω.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 1 ≤ s) :
    fullNormalizer ω D * wDeriv (s * ω.period.toNat) (cellSchur (ω.compose D)) =
      χ ^ s * compositionMap ω (mixedOp (ω.period : ℚ) ρ s (cellSchur D)) := by
  have h := hCov.2 s hs (cellSchur D)
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, vKilled_fullNormalizer hω D s hs] at h
  simpa only [smul_eq_mul, mul_zero, add_zero] using h

private theorem coefficient_positive {n : ℕ} (P : Profile n) {p ρ : ℚ} (hp : |ρ| < p) :
    0 < p + (1 - (SeamHigh.endCount P : ℚ)) * ρ := by
  have hρ := abs_lt.mp hp
  unfold SeamHigh.endCount
  split_ifs <;> norm_num <;> linarith

/-- The original long source ray, retaining the signs and the two singleton endpoint
corrections. The phase can be negative. -/
theorem source_long_ray {n t : ℕ} {D : Diagram} (P : Profile (n + 1)) (v : ℤ × ℤ)
    (hDP : D = translate v P.cells) (hg : ∀ j, P.g j ≤ 1)
    (hS : SeamHigh.SectionsAtLeastThree P) (ht : (∑ j, P.g j) = t)
    (hM : 2 ≤ span D) (p ρ : ℚ) :
    mixedOp p ρ (span D - 1) (cellSchur D) =
      (-1 : Lambda) ^ (n + 1) * C (p + (1 - (SeamHigh.endCount P : ℚ)) * ρ) * X 1 ^ (t + 1) := by
  let M := span D
  have hspan : (M : ℤ) = P.xi 0 - P.zeta (Fin.last (n + 1)) := by
    change (span D : ℤ) = _
    rw [hDP, span_translate, P.zeta_last, sub_zero]
    let Q := toCornerProfile P
    change (CornerGluing.span Q.cells : ℤ) = Q.xi 0
    rw [Q.span_cells_eq_topVar, Q.topVar_coe]
  have hW := SeamHigh.weightDer_discrete_long P hg (SeamHigh.thick_of_sections P hg hS) hM hspan
  have hH := SeamHigh.hallDer_discrete_long P hg hS hM hspan
  have hs : 0 < M - 1 := by dsimp only [M]; omega
  change mixedOp p ρ (M - 1) (cellSchur D) = _
  rw [hDP, cellSchur_translate, cellSchur_cells, mixedOp,
    Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply,
    wDeriv_eq_weightDer hs, pDeriv_eq_hallDer (M - 1), hW, hH, ht]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_add, map_sub, map_one, map_natCast]
  ring

private theorem sign_to_rat {e : Lambda} (he : IsSign e) :
    ∃ r : ℚ, (r = 1 ∨ r = -1) ∧ e = C r := by
  rcases he with rfl | rfl
  · exact ⟨1, Or.inl rfl, (map_one _).symm⟩
  · exact ⟨-1, Or.inr rfl, by simp⟩

private theorem signed_coefficient {a c : ℚ} (ha : a = 1 ∨ a = -1) (hc : c ≠ 0) :
    a * c ≠ 0 := by
  rcases ha with rfl | rfl <;> simp [hc]

private theorem corner_chart {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) :
    ∃ e : Lambda, IsSign e ∧ fullNormalizer ω D * corner (ω.compose D) =
      e * (corner ω.E * normProduct ω ^ (span D - 1) * compositionMap ω (corner D)) := by
  let M : ℕ+ := ⟨span D, card_pos.mpr (hD.2.1.image _)⟩
  let F := ω.compose D
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  let L : ℕ+ := ⟨span F, card_pos.mpr (hF.2.1.image _)⟩
  have hspan : (L : ℤ) = (M : ℤ) * ω.period + ω.width := span_compose_int hω hD
  obtain ⟨e, he, h⟩ := pderiv_top_image hω hD M L rfl hspan
  have hN := fullNormalizer_mem_supported hω D
  have hLp : ω.period.toNat ≤ (L : ℕ) := by
    have hm : 1 ≤ (M : ℤ) := by exact_mod_cast M.pos
    have hp := hω.period_pos
    have hw : (0 : ℤ) ≤ ω.width := Int.natCast_nonneg _
    have hh := mul_le_mul_of_nonneg_right hm hp.le
    have hpN : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hp.le
    omega
  have hN0 : pderiv L (fullNormalizer ω D) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' hN
    exact not_lt.mpr hLp
  have hFtop := CornerGluing.pderiv_cellSchur_corner hF L (by rfl : (L : ℕ) = span F)
  rw [← cellSchur_eq_corner hF, cornerCellSchur_eq] at hFtop
  change pderiv L (cellSchur F) = (-1 : Lambda) ^ ((F.image Prod.fst).card - 1) * corner F at hFtop
  rw [compositionMap_cellSchur hω hD, Derivation.leibniz, hN0] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  change fullNormalizer ω D * pderiv L (cellSchur F) = _ at h
  rw [hFtop] at h
  let f : Lambda := (-1) ^ ((F.image Prod.fst).card - 1)
  have hf : IsSign f := IsSign.neg_one.pow _
  refine ⟨f * e, hf.mul he, ?_⟩
  calc
    _ = f * (fullNormalizer ω D * (f * corner F)) := by
      rw [← mul_left_comm (fullNormalizer ω D), ← mul_assoc f f, hf.mul_self, one_mul]
    _ = _ := by
      change fullNormalizer ω D * (f * corner F) =
        e * corner ω.E * normProduct ω ^ (span D - 1) * compositionMap ω (corner D) at h
      rw [h]
      ring

private theorem corner_chart_cov {ω : MarkedInner} (hω : ω.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ)
    {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ e : Lambda, IsSign e ∧ fullNormalizer ω D * corner (ω.compose D) =
      e * (corner ω.E * χ ^ (span D - 1) * compositionMap ω (corner D)) := by
  obtain ⟨e, he, h⟩ := corner_chart hω hD
  obtain ⟨z, hz, hχ⟩ := hCov.1
  have hZ : normProduct ω = z * χ := by rw [hχ, ← mul_assoc, hz.mul_self, one_mul]
  rw [hZ, mul_pow] at h
  exact ⟨e * z ^ (span D - 1), he.mul (hz.pow _), h.trans (by ring)⟩

/-- The first display of `lem:long-high-identity`, derived from the two actual source
seam identities and its complete signed composition law. -/
theorem source_parent_long_identity {ω : MarkedInner} (hω : ω.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov ω χ ρ)
    {n t : ℕ} {D : Diagram} (hD : IsConnectedSkew D)
    (P : Profile (n + 1)) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hg : ∀ j, P.g j ≤ 1) (hS : SeamHigh.SectionsAtLeastThree P)
    (ht : (∑ j, P.g j) = t) (htD : (CornerGluing.diagramInterior D).card = t)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht₀ : 1 ≤ t) (hM : 2 ≤ span D) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      corner ω.E * wDeriv (span (ω.compose D) - span ω.E) (cellSchur (ω.compose D)) =
        C (ε * ((ω.period : ℚ) + (1 - (SeamHigh.endCount P : ℚ)) * ρ)) *
          cellSchur ω.E * corner (ω.compose D) := by
  let s := span D - 1
  let W := wDeriv (span (ω.compose D) - span ω.E) (cellSchur (ω.compose D))
  let δ : ℚ := (ω.period : ℚ) + (1 - (SeamHigh.endCount P : ℚ)) * ρ
  let f := cellSchur ω.E
  let u : Lambda := (-1) ^ (n + 1)
  let N := fullNormalizer ω D
  let F := corner (ω.compose D)
  have hu : IsSign u := IsSign.neg_one.pow _
  have hs : 1 ≤ s := by dsimp only [s]; omega
  have hshift : span (ω.compose D) - span ω.E = s * ω.period.toNat := by
    have hp := hω.period_pos
    have hpN : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hp.le
    have hF := span_compose_int hω hD
    have hE := hω.1.span_eq
    have hsZ : (s : ℤ) = (span D : ℤ) - 1 := by dsimp only [s]; omega
    have h : ((s * ω.period.toNat : ℕ) : ℤ) =
        (span (ω.compose D) : ℤ) - span ω.E := by
      rw [Nat.cast_mul, hpN, hsZ, hF, hE]
      ring
    omega
  have hray := source_long_ray P v hDP hg hS ht hM (ω.period : ℚ) ρ
  change mixedOp (ω.period : ℚ) ρ s (cellSchur D) = u * C δ * X 1 ^ (t + 1) at hray
  have hw := weighted_chart hω hCov hD hs
  rw [← hshift, hray] at hw
  have humap : compositionMap ω u = u := by simp [u]
  have hPow : compositionMap ω (X (1 : ℕ+) ^ (t + 1)) = f ^ (t + 1) :=
    (map_pow (compositionMap ω) _ _).trans (congrArg (· ^ (t + 1)) (compositionMap_X_one ω))
  rw [map_mul, map_mul, humap, compositionMap_C, hPow] at hw
  change N * W = χ ^ s * (u * C δ * f ^ (t + 1)) at hw
  obtain ⟨e, he, hF⟩ := source_corner_identity hω hD hdis htD ht₀
  obtain ⟨z, hz, hχ⟩ := hCov.1
  have hzχ : normProduct ω = z * χ := by rw [hχ, ← mul_assoc, hz.mul_self, one_mul]
  change N * F = e * corner ω.E * normProduct ω ^ s * f ^ t at hF
  rw [hzχ, mul_pow] at hF
  let v₀ := e * z ^ s
  have hv₀ : IsSign v₀ := he.mul (hz.pow _)
  have hNF : N * F = v₀ * (corner ω.E * χ ^ s * f ^ t) := hF.trans (by dsimp only [v₀]; ring)
  obtain ⟨ε, hε, he'⟩ := sign_to_rat (hu.mul hv₀)
  refine ⟨ε, hε, ?_⟩
  change corner ω.E * W = C (ε * δ) * f * F
  rw [C_mul, ← he']
  apply mul_left_cancel₀ (show N ≠ 0 from SkewRibbonPeriod.fullNormalizer_ne_zero hω D)
  calc
    _ = corner ω.E * (N * W) := by ring
    _ = u * C δ * f * (corner ω.E * χ ^ s * f ^ t) := by rw [hw, pow_succ]; ring
    _ = u * C δ * f * (v₀ * (N * F)) := by
      rw [hNF, ← mul_assoc v₀ v₀, hv₀.mul_self, one_mul]
    _ = _ := by ring

private theorem corner_of_equal {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    (h : cellSchur D = cellSchur E) : corner D = corner E := by
  have he := SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hD hE h
  rw [cornerCellSchur_eq, cornerCellSchur_eq] at he
  exact he

private theorem long_clock {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hM : 2 ≤ span D) :
    0 < span Y - span V ∧
      span (ω.compose D) - span ω.E = (span Y - span V) * η.period.toNat := by
  have hP := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hY) hPar
  have hE := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner
  have hD' := span_compose_int hω hD
  have hY' := span_compose_int hη hY
  have hV' := span_compose_int hη hV
  have hωE := hω.1.span_eq
  have hp := hω.period_pos
  have hq := hη.period_pos
  have hqN : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hq.le
  have ht : (span (ω.compose D) : ℤ) - span ω.E =
      ((span D : ℤ) - 1) * ω.period := by rw [hD', hωE]; ring
  have he : (span (ω.compose D) : ℤ) - span ω.E =
      ((span Y : ℤ) - span V) * η.period := by rw [hP, ← hE, hY', hV']; ring
  have hpos : 0 < ((span D : ℤ) - 1) * ω.period := mul_pos (by omega) hp
  have hYV : span V < span Y := by
    by_contra! h
    have hnon : ((span Y : ℤ) - span V) * η.period ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hq.le
    omega
  refine ⟨by omega, ?_⟩
  have hF : span ω.E ≤ span (ω.compose D) := by omega
  apply Int.ofNat_inj.mp
  rw [Nat.cast_sub hF, Nat.cast_mul, Nat.cast_sub hYV.le, hqN]
  exact he

private theorem signed_cancel_algebra {R : Type*} [CommRing R] [IsDomain R]
    {A B L K X F G g Γ H J φ : R}
    (hH : H ≠ 0) (hJ : J ≠ 0)
    {u v : R} (hu : IsSign u)
    (hw : A * L = J * φ) (hf : B * F = g)
    (hΓ : B * G = u * (H * Γ))
    (hK : A * K = v * (H * J * X))
    (hParent : G * L = F * K) :
    Γ * φ = (u * v) * g * X := by
  apply mul_left_cancel₀ (mul_ne_zero hH hJ)
  have he : u * (H * J * (Γ * φ)) = v * (H * J * (g * X)) := by
    calc
      _ = (u * (H * Γ)) * (J * φ) := by ac_rfl
      _ = (B * G) * (A * L) := by rw [hΓ, hw]
      _ = (A * B) * (G * L) := by ac_rfl
      _ = (A * B) * (F * K) := by rw [hParent]
      _ = (B * F) * (A * K) := by ac_rfl
      _ = _ := by rw [hf, hK]; ac_rfl
  calc
    _ = u * (u * (H * J * (Γ * φ))) := by
      rw [← mul_assoc u u, hu.mul_self, one_mul]
    _ = u * (v * (H * J * (g * X))) := by rw [he]
    _ = _ := by ac_rfl

/-- Pullback of the long parent identity to the actual candidate, without any
assumption on its interior inventory. The inherited outer need not be a ribbon. -/
theorem candidate_long_pullback {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χ : Lambda} {ρ : ℚ} (hCov : WeightedCov η χ ρ)
    {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y) (hV : IsConnectedSkew V)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E) (hM : 2 ≤ span D) {c : ℚ}
    (hParent : corner ω.E * wDeriv (span (ω.compose D) - span ω.E) (cellSchur (ω.compose D)) =
      C c * cellSchur ω.E * corner (ω.compose D)) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ corner V *
      mixedOp (η.period : ℚ) ρ (span Y - span V) (cellSchur Y) =
        C (ε * c) * cellSchur V * corner Y := by
  let k := span Y - span V
  let L := wDeriv (k * η.period.toNat) (cellSchur (η.compose Y))
  let T := mixedOp (η.period : ℚ) ρ k (cellSchur Y)
  let H := corner η.E * χ ^ (span V - 1)
  let J := χ ^ k
  let f := cellSchur ω.E
  let g := cellSchur V
  let Γ := corner V
  let K := corner (η.compose Y)
  have hYc := hη.isConnectedSkew_compose hY
  have hVc := hη.isConnectedSkew_compose hV
  have hωD := hω.isConnectedSkew_compose hD
  obtain ⟨hk, hclock⟩ := long_clock hω hη hD hY hV hPar hinner hM
  have hk' : 1 ≤ k := hk
  have hF := corner_of_equal hωD hYc hPar
  rw [hclock, hPar, hF] at hParent
  change corner ω.E * L = C c * f * K at hParent
  have hVκ := corner_of_equal hVc hω.1.1 hinner
  obtain ⟨u, hu, hVtop⟩ := corner_chart_cov hη hCov hV
  rw [hVκ] at hVtop
  change fullNormalizer η V * corner ω.E = u * (H * compositionMap η Γ) at hVtop
  obtain ⟨v, hv, hYtop⟩ := corner_chart_cov hη hCov hY
  have hVpos : 1 ≤ span V := card_pos.mpr (hV.2.1.image _)
  have hpow : span Y - 1 = (span V - 1) + k := by dsimp only [k]; omega
  rw [hpow, pow_add] at hYtop
  have hYtop' : fullNormalizer η Y * (C c * K) =
      (v * C c) * (H * J * compositionMap η (corner Y)) := by
    calc
      _ = C c * (fullNormalizer η Y * K) := by ac_rfl
      _ = _ := by rw [hYtop]; dsimp only [H, J]; ring
  have hGmap : fullNormalizer η V * f = compositionMap η g := by
    change _ = compositionMap η (cellSchur V)
    rw [compositionMap_cellSchur hη hV, hinner]
  have hw : fullNormalizer η Y * L = J * compositionMap η T := weighted_chart hη hCov hY hk'
  have hH0 : H ≠ 0 := mul_ne_zero (corner_nonzero hη.1.1.1) (pow_ne_zero _ (hCov.ne_zero hη))
  have hJ0 : J ≠ 0 := pow_ne_zero _ (hCov.ne_zero hη)
  have hp : corner ω.E * L = f * (C c * K) := hParent.trans (by ac_rfl)
  have hCancel := signed_cancel_algebra hH0 hJ0 hu hw hGmap hVtop hYtop' hp
  obtain ⟨ε, hε, hSign⟩ := sign_to_rat (hu.mul hv)
  refine ⟨ε, hε, compositionMap_injective hη ?_⟩
  change compositionMap η (Γ * T) = compositionMap η (C (ε * c) * g * corner Y)
  rw [map_mul, map_mul, map_mul, compositionMap_C, C_mul, ← hSign]
  exact hCancel.trans (by ring)

/-- Both printed identities on the supplied charts. The common shift is derived from
the two Schur equalities and legality. The scalar in each display is nonzero for
the effective source phase bound of `lem:long-high-identity`. -/
theorem long_high_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω) (hηCov : WeightedCov η χη ρη)
    (hphase : |ρω| < (ω.period : ℚ))
    {n t : ℕ} {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hV : IsConnectedSkew V) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (P : Profile (n + 1)) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hg : ∀ j, P.g j ≤ 1) (hS : SeamHigh.SectionsAtLeastThree P)
    (ht : (∑ j, P.g j) = t) (htD : (CornerGluing.diagramInterior D).card = t)
    (hdis : CornerGluing.HasDiscreteInterior D) (ht₀ : 1 ≤ t) (hM : 2 ≤ span D) :
    let c := (ω.period : ℚ) + (1 - (SeamHigh.endCount P : ℚ)) * ρω
    let k := span Y - span V
    0 < c ∧ 0 < k ∧
      span (ω.compose D) - span ω.E = k * η.period.toNat ∧
      ∃ ε ε' : ℚ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧
        (ε * c) ≠ 0 ∧ (ε' * c) ≠ 0 ∧
        corner ω.E * wDeriv (span (ω.compose D) - span ω.E) (cellSchur (ω.compose D)) =
          C (ε * c) * cellSchur ω.E * corner (ω.compose D) ∧
        corner V * mixedOp (η.period : ℚ) ρη k (cellSchur Y) =
          C (ε' * c) * cellSchur V * corner Y := by
  have hc := coefficient_positive P hphase
  obtain ⟨hk, hclock⟩ := long_clock hω hη hD hY hV hPar hinner hM
  obtain ⟨ε, hε, hP⟩ := source_parent_long_identity hω hωCov hD P v hDP hg hS ht htD hdis ht₀ hM
  obtain ⟨δ, hδ, hY⟩ := candidate_long_pullback hω hη hηCov hD hY hV hPar hinner hM hP
  refine ⟨hc, hk, hclock, ε, δ * ε, hε, ?_, signed_coefficient hε hc.ne', ?_, hP, ?_⟩
  · rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  · rw [mul_assoc]
    exact signed_coefficient hδ (signed_coefficient hε hc.ne')
  · simpa only [mul_assoc] using hY

/-- Actual-chart form, taking the source's occupied row profile and the paper's
section-length condition. Discreteness supplies the gap bounds and the seam count. -/
theorem long_high_identity_of_actual_source {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hωCov : WeightedCov ω χω ρω) (hηCov : WeightedCov η χη ρη)
    (hphase : |ρω| < (ω.period : ℚ))
    {n : ℕ} {D Y V : Diagram} (hD : IsConnectedSkew D) (hY : IsConnectedSkew Y)
    (hV : IsConnectedSkew V) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (P : Profile (n + 1)) (v : ℤ × ℤ) (hDP : D = translate v P.cells)
    (hS : SeamHigh.SectionsAtLeastThree P) (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : (CornerGluing.diagramInterior D).Nonempty) :
    let c := (ω.period : ℚ) + (1 - (SeamHigh.endCount P : ℚ)) * ρω
    let k := span Y - span V
    0 < c ∧ 0 < k ∧
      span (ω.compose D) - span ω.E = k * η.period.toNat ∧
      ∃ ε ε' : ℚ, (ε = 1 ∨ ε = -1) ∧ (ε' = 1 ∨ ε' = -1) ∧
        (ε * c) ≠ 0 ∧ (ε' * c) ≠ 0 ∧
        corner ω.E * wDeriv (span (ω.compose D) - span ω.E) (cellSchur (ω.compose D)) =
          C (ε * c) * cellSchur ω.E * corner (ω.compose D) ∧
        corner V * mixedOp (η.period : ℚ) ρη k (cellSchur Y) =
          C (ε' * c) * cellSchur V * corner Y := by
  let Q := toCornerProfile P
  have hDQ : D = CornerGluing.translate v Q.cells := hDP
  have hg := Q.gaps_le_one_of_discrete v hDQ hdis
  have hcount : (∑ j, P.g j) = (CornerGluing.diagramInterior D).card := by
    have hI := congrArg CornerGluing.diagramInterior hDQ
    rw [CornerGluing.interior_translate] at hI
    rw [hI]
    change (∑ j, Q.g j) = (GluingCore.translate v (CornerGluing.diagramInterior Q.cells)).card
    rw [GluingCore.card_translate, Q.interior_card_eq_sum_g]
  have hD₂ : 2 ≤ D.card := by
    have hcard := CornerGluing.card_eq_span_add_interior hD.1
    have hspan : 0 < CornerGluing.span D := card_pos.mpr (hD.2.1.image _)
    have hpos := card_pos.mpr ht
    omega
  exact long_high_identity hω hη hωCov hηCov hphase hD hY hV hPar hinner P v hDP
    hg hS hcount rfl hdis (card_pos.mpr ht) (SkewGluing.two_le_span_of_two_le_card hD hD₂)

/-- The original ordinary phase satisfies the phase bound used by the long identity. -/
theorem ordinary_long_phase_bound {ω : MarkedInner} (hω : ω.IsLegal) :
    |(ordTheta ω : ℚ)| < (ω.period : ℚ) := by
  obtain ⟨hl, hu⟩ := ordTheta_bound hω
  exact abs_lt.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

/-- The mixed phase satisfies the same bound in either supplied mixed attachment. -/
theorem mixed_long_phase_bound {ω : MarkedInner} (hω : ω.IsLegal) (hm : ω.case.IsMixed)
    {s t : ℤ} (hph : ω.dForm.IsPhases s t) :
    |((s - t : ℤ) : ℚ)| < (ω.period : ℚ) := by
  obtain ⟨hn, hu⟩ := (mixed_covariance_paper hω hm hph).1
  have hl : -ω.period < s - t := by have := hω.period_pos; omega
  exact abs_lt.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

end SkewPeriodComparison.MixedLongIdentity

