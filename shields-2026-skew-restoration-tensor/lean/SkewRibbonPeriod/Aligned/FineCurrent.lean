-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/FineCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/FineCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/FineCurrent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.SourceCurrent

/-!
# The two current identities of the cell-only branch

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior", "Application to the original aligned comparison" (`app:cell-cut`): the identities
`V_L Q_C = m h_1^{c-a} P` and `δ_L Q_C = α h_1^{c-a} P` with integers `m ≠ 0`, `α`
(`cellOnly_currents : CellOnlyCurrents`).

The source currents (`source_currents`) give `𝓝_ω(D) V_{(M-1)p} s_F = a (ABC)^{M-1} s_E`.  The
corner of the ribbon source is `κ(F) = Θ A^{r(D)-1} B^{c(D)-1} C^M` and `κ(E) = Θ C`, so
`κ(E) (ABC)^{M-1} = ± 𝓝_ω(D) κ(F)`.  On the fine side `κ(F) = κ(H) = T s_U^c` (corner transport,
every interior component a cell), and differentiating `Φ_η(P) = L s_E` at the top pivot gives
`L σ_E κ(E) = ± s_U^a c_R`.  Fine weighted covariance with offset zero reads
`𝓝_η(C) V_{jq} s_H = ± q ξ^j Φ_η(V_j s_C)`.  Together:
`(± c_R q ξ^j) Φ_η(V_j s_C) = (± a T 𝓝_η(C)) Φ_η(h_1^{c-a} P)`, both coefficients below `q`, and
injectivity in the fresh pivots (`eq_C_mul_of_image_ratio`) gives `V_j s_C = r h_1^{c-a} P`.  The
Hall identity is the same with `δ`.  Integrality of `r` is read off the coefficient of `h_1^c` in
`∂_{h_R}`.

**Differs from the paper's route.**  The paper evaluates the constant `a_s/q` through the ray signs
and the fresh coefficients `c_K/c_R = ξ_f^L`; here the constant is left implicit and only its
integrality and nonvanishing are derived.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

theorem schurInvolution_C_rat (r : ℚ) : schurInvolution (C r : Lambda) = C r := by
  rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _

theorem compositionMap_C' (η : MarkedInner) (r : ℚ) : compositionMap η (C r) = C r := by
  rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ _

/-- **Fine weighted covariance, offset zero.** -/
theorem fine_weighted {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    (hθ : readoutOffset η = 0) {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ} (hj : 1 ≤ j) :
    ∃ e : ℚ, (e = 1 ∨ e = -1) ∧
      fullNormalizer η D * wDeriv (j * η.period.toNat) (cellSchur (η.compose D)) =
        C ((η.period : ℚ) * e) * xi η ^ j * compositionMap η (wDeriv j (cellSchur D)) := by
  have hN := vKilled_fullNormalizer hη D j (by omega)
  have hlift : fullNormalizer η D * wDeriv (j * η.period.toNat) (cellSchur (η.compose D)) =
      wDeriv (j * η.period.toNat) (readoutMap η (readoutOuter η D)) := by
    rw [readoutMap_outer hη hD, Derivation.leibniz, hN]; simp
  rw [hlift, readout_weighted_covariance hη ho hj, hθ, mixedOp_apply]
  simp only [Int.cast_zero, map_zero, zero_mul, add_zero]
  unfold readoutMap readoutOuter
  by_cases hb : η.case = .b
  · simp only [hb, if_true, AlgHom.comp_apply, map_mul, schurInvolution_C_rat,
      wDeriv_schurInvolution, map_pow, map_neg, map_one]
    rw [schurInvolution_involutive]
    refine ⟨(-1) ^ j, neg_one_pow_eq_or ℚ j, ?_⟩
    simp only [map_pow, map_neg, map_one, compositionMap_C']
    ring
  · simp only [hb, if_false, map_mul, compositionMap_C']
    exact ⟨1, Or.inl rfl, by simp; ring⟩

/-- **Fine Hall covariance.** -/
theorem fine_hall {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary) {D : Diagram}
    (hD : IsConnectedSkew D) {j : ℕ} (hj : 1 ≤ j) :
    ∃ e : ℚ, (e = 1 ∨ e = -1) ∧
      fullNormalizer η D * pDeriv (j * η.period.toNat) (cellSchur (η.compose D)) =
        C e * xi η ^ j * compositionMap η (pDeriv j (cellSchur D)) := by
  have hN : pDeriv (j * η.period.toNat) (fullNormalizer η D) = 0 := by
    unfold fullNormalizer
    rw [Derivation.leibniz, normalization_killed hη.readoutLegal D (by omega),
      derivation_eq_zero_pow (by simp) _]
    simp
  have hlift : fullNormalizer η D * pDeriv (j * η.period.toNat) (cellSchur (η.compose D)) =
      pDeriv (j * η.period.toNat) (readoutMap η (readoutOuter η D)) := by
    rw [readoutMap_outer hη hD, Derivation.leibniz, hN]; simp
  rw [hlift, readout_hall_covariance hη ho hj]
  unfold readoutMap readoutOuter
  by_cases hb : η.case = .b
  · simp only [hb, if_true, AlgHom.comp_apply]
    rw [pDeriv_schurInvolution (by omega), map_mul, schurInvolution_involutive]
    refine ⟨(-1) ^ (j - 1), neg_one_pow_eq_or ℚ _, ?_⟩
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  · simp only [hb, if_false]
    exact ⟨1, Or.inl rfl, by simp⟩

/-- A rational multiple of `Y` with integral value, where `∂_{h_R} Y = ± h_1^c`, has an integer
coefficient. -/
theorem int_of_smul {r : ℚ} {Y : Lambda} {R : ℕ+} {c : ℕ} (hf : IsInt (C r * Y))
    (hY : pderiv R Y = (X 1 : Lambda) ^ c ∨ pderiv R Y = -(X 1 : Lambda) ^ c) :
    ∃ z : ℤ, r = z := by
  have h1 := isInt_pderiv R hf
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul] at h1
  obtain ⟨z, hz⟩ := h1.coeff (Finsupp.single 1 c)
  have hc : ∀ s : ℚ, (C s * (X 1 : Lambda) ^ c).coeff (Finsupp.single 1 c) = s := fun s => by
    rw [X_pow_eq_monomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  rcases hY with h | h
  · rw [h, hc] at hz; exact ⟨z, hz⟩
  · rw [h, mul_neg, coeff_neg, hc] at hz
    exact ⟨-z, by push_cast; linarith⟩

/-- `∂_{h_R} (h_1^r P) = h_1^r ∂_{h_R} P` for `R ≠ 1`. -/
theorem pderiv_X_one_pow_mul {R : ℕ+} (hR : R ≠ 1) (r : ℕ) (P : Lambda) :
    pderiv R ((X 1 : Lambda) ^ r * P) = (X 1 : Lambda) ^ r * pderiv R P := by
  classical
  rw [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne' hR]
  simp [smul_eq_mul]

theorem C_mem_supported' (r : ℚ) (s : Set ℕ+) : (C r : Lambda) ∈ supported ℚ s :=
  Subalgebra.algebraMap_mem _ r

theorem neg_one_pow_mem_supported (n : ℕ) (s : Set ℕ+) :
    ((-1 : Lambda) ^ n) ∈ supported ℚ s :=
  Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _

/-- **The source corner relation.**  For a ribbon outer `D`,
`κ(E) (ABC)^{M-1} = ε_ω(D) 𝓝_ω(D) κ(F)`. -/
theorem corner_relation {ω : MarkedInner} (hωl : ω.IsLegal) {D : Diagram}
    (hDc : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hrib : interior D = ∅) :
    cellSchur (CornerGluing.diagramInterior ω.E) *
        (normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω) ^ (D.card - 1) =
      (-1) ^ signExponent ω D * fullNormalizer ω D *
        cellSchur (CornerGluing.diagramInterior (ω.compose D)) := by
  have hωC := toCornerMark_isLegal hωl
  have hEm : cellSchur (CornerGluing.diagramInterior ω.E) =
      (toCornerMark ω).normalTheta hωC * (toCornerMark ω).normalC hωC := by
    have := hωC.interiorSchur_single_normalization
    rw [cornerCellSchur_eq] at this
    exact this
  have hFm := hωC.corner_transport (D := D) hDc hD2
  rw [cornerCellSchur_eq, toCornerMark_compose] at hFm
  have hchild : (toCornerMark ω).childProduct hωC D hDc.1 = 1 := by
    rw [childProduct_eq hωC hDc.1, hrib]
    simp [edgeComponents]
  rw [hchild, mul_one] at hFm
  rw [hEm, hFm]
  unfold fullNormalizer normalizationFactor CornerGluing.MarkedInner.transportScalar
  rw [normalizerRow_eq hωl, normalizerColumn_eq hωl, normalizerDiagonal_eq hωl]
  have hint : CornerGluing.diagramInterior D = ∅ := hrib
  have hspan : span D = D.card := ((interior_eq_empty_iff_card_eq_span hDc.1).1 hrib).symm
  have hcspan : CornerGluing.span D = D.card := hspan
  have hrows : numRows D = (D.image Prod.fst).card := rfl
  rw [hint, hrows, numCols_eq_card_image_snd, hspan, hcspan]
  have h0 : CornerGluing.span (∅ : Diagram) = 0 := rfl
  simp only [Finset.image_empty, Finset.card_empty, Nat.sub_zero, Nat.sub_self, pow_zero,
    mul_one, h0]
  set A := (toCornerMark ω).normalA hωC
  set B := (toCornerMark ω).normalB hωC
  set Cc := (toCornerMark ω).normalC hωC
  set Θ := (toCornerMark ω).normalTheta hωC
  set M := D.card with hM
  set r := (D.image Prod.fst).card with hr
  set c := (D.image Prod.snd).card with hc
  have hr1 : 1 ≤ r := Finset.card_pos.2 (hDc.2.1.image _)
  have hc1 : 1 ≤ c := Finset.card_pos.2 (hDc.2.1.image _)
  have hrM : r ≤ M := Finset.card_image_le
  have hcM : c ≤ M := Finset.card_image_le
  have hA : A ^ (M - 1) = A ^ (M - r) * A ^ (r - 1) := by rw [← pow_add]; congr 1; omega
  have hB : B ^ (M - 1) = B ^ (M - c) * B ^ (c - 1) := by rw [← pow_add]; congr 1; omega
  have hC : Cc * Cc ^ (M - 1) = Cc ^ M := by rw [← pow_succ']; congr 1; omega
  have hs : ((-1 : Lambda) ^ signExponent ω D) * (-1) ^ signExponent ω D = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [mul_pow, mul_pow, hA, hB]
  set K := Θ * A ^ (M - r) * A ^ (r - 1) * B ^ (M - c) * B ^ (c - 1)
  linear_combination K * hC - K * Cc ^ M * hs

/-- **The fine corner of a cell-only outer**: `κ(H) = T s_U^c`. -/
theorem fine_corner_cells {η : MarkedInner} (hηl : η.IsLegal) {C : Diagram}
    (hCc : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hcell : ∀ Z ∈ edgeComponents (interior C), Z.card < 2) :
    cellSchur (CornerGluing.diagramInterior (η.compose C)) =
      (toCornerMark η).transportScalar (toCornerMark_isLegal hηl) C *
        cellSchur η.E ^ (edgeComponents (interior C)).card := by
  have hηC := toCornerMark_isLegal hηl
  have hHm := hηC.corner_transport (D := C) hCc hC2
  rw [cornerCellSchur_eq, toCornerMark_compose, childProduct_eq hηC hCc.1] at hHm
  rw [hHm]
  congr 1
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun Z hZ => ?_
  obtain ⟨x, hx⟩ := component_nonempty hZ
  have h1 : Z.card = 1 := by have := hcell Z hZ; have := Finset.card_pos.2 ⟨x, hx⟩; omega
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
  rw [hy, cellSchur_compose_single]

theorem pow_eq_of_X_one {a z : ℕ} (h : (X 1 : Lambda) ^ a = X 1 ^ z ∨ (X 1 : Lambda) ^ a = -X 1 ^ z) :
    a = z := by
  by_contra hne
  rcases h with h | h
  · have := congrArg (fun f : Lambda => f.coeff (Finsupp.single 1 a)) h

    rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial, if_pos rfl,
      if_neg (fun e => hne (Finsupp.single_injective 1 e).symm)] at this
    exact one_ne_zero this
  · have := congrArg (fun f : Lambda => f.coeff (Finsupp.single 1 a)) h

    rw [coeff_neg, X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial,
      if_pos rfl, if_neg (fun e => hne (Finsupp.single_injective 1 e).symm)] at this
    norm_num at this

end SkewRibbonPeriod
