-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TransposeProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TransposeProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TransposeProfile.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.Transpose
import SkewRibbonRecognition.Endpoints.SpliceEquality
import SkewRibbonRecognition.Endpoints.SplicePartA

/-!
# The antitransposed coframe and its normalization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:transpose`), the profile instantiation.

For beta diagrams `D`, `D†` of the same span `N` whose interior flags are complementary
(`colSet D† = (0, N) \ rowSet D`, `rowSet D† = (0, N) \ colSet D`), and letters `h` with `h_0 = 1`
and `𝓘(H) H = 1`, the coframe and numerator of `D†` are `G† = 𝓘(P)` and `P† ≡ 𝓘(G) (mod z^N)`.
On `Λ` this applies to `J` and `antitranspose J` (`transpose_coframes`), so in coordinates
`G†_a = (-1)^a ι(P_a)` and `P†_a = (-1)^a ι(G_a)`.

The normalization is scalar: with `g = G_t`, `R_0 = P_s / g`, `g† = G†_s` and `R_0† = P†_t / g†`,
one has `g† = (-1)^s ι(g R_0)`, `R_0† = (-1)^{t-s} ι(1/R_0)` and the normalized coordinates read
`G†'_a = (-1)^{a-s} ι(P'_a / R_0)`, `P†'_a = (-1)^{a-s} ι(G'_a / R_0)`.  Substituting in the
paired identities `G*'_{j+ε} = σ G'_j`, `P*'_{i+ε} = σ P'_i` with `s* - s = ε` and a common clock
cancels every parity and clock factor (`transpose_pair_sign`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity
  SkewCofactorIndependence
  SkewCoframeRigidity.Coframe

section Generic

variable {K : Type*} [Field K] {n n' : ℕ}

theorem coe_coframeOf_eq_denomWith (h : ℕ → K) (D : BetaDiagram (n + 1)) :
    ((coframeOf h D : Polynomial K) : PowerSeries K) =
      denomWith 1 (colPos D) (coframeVecOf h D) := by
  rw [coframeOf_eq_uniPoly]
  unfold uniPoly denomWith
  have hsum : ((∑ j, Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j :
      Polynomial K) : PowerSeries K) =
      ∑ j, ((Polynomial.C (coframeVecOf h D j) * Polynomial.X ^ colPos D j : Polynomial K) :
        PowerSeries K) :=
    map_sum (Polynomial.coeToPowerSeries.ringHom (R := K)) _ _
  rw [Polynomial.coe_add, Polynomial.coe_one, hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

theorem fixedMatrix_eq_properMatrixOf (h : ℕ → K) (D : BetaDiagram (n + 1)) :
    fixedMatrix (seriesOf h) (rowPos D) (colPos D) = properMatrixOf h D := by
  ext a b
  have e : D.row a.succ - D.col b.castSucc = (rowPos D a : ℤ) - colPos D b := by
    rw [rowPos_cast, colPos_cast]; ring
  simp only [fixedMatrix, properMatrixOf, Matrix.of_apply, e, seriesOf, coeff_mk]
  split_ifs with hle
  · rw [letterOf_of_nonneg h (by omega)]
    congr 1; omega
  · rw [letterOf_of_neg h (by omega)]

theorem coeff_numeratorOf_lt (h : ℕ → K) (D : BetaDiagram (n + 1)) {m : ℕ} (hm : m < span D) :
    coeff m (numeratorOf h D : PowerSeries K) =
      coeff m (seriesOf h * (coframeOf h D : PowerSeries K)) := by
  rw [Polynomial.coeff_coe, numeratorOf_coeff, ite_eq_left hm]

/-- **`ph:transpose` for beta diagrams with complementary flags.** -/
theorem transpose_betaDiagram (ι : K →+* K) (h : ℕ → K) (h0 : h 0 = 1)
    (hIH : invol ι (seriesOf h) * seriesOf h = 1)
    (D : BetaDiagram (n + 1)) (D' : BetaDiagram (n' + 1)) (hspan : span D' = span D)
    (hcol : ∀ x, 0 < x → x < span D → (x ∈ colSet D' ↔ x ∉ rowSet D))
    (hrow : ∀ y, 0 < y → y < span D → (y ∈ rowSet D' ↔ y ∉ colSet D))
    (hT : (properMatrixOf h D).det ≠ 0) (hT' : IsUnit (properMatrixOf h D').det) :
    (coframeOf h D' : PowerSeries K) = invol ι (numeratorOf h D) ∧
      ∀ m < span D, coeff m (numeratorOf h D' : PowerSeries K) =
        coeff m (invol ι (coframeOf h D)) := by
  set H := seriesOf h
  set N := span D
  have hP : ∀ m < N, coeff m (numeratorOf h D : PowerSeries K) =
      coeff m (H * (coframeOf h D : PowerSeries K)) := fun m hm => coeff_numeratorOf_lt h D hm
  -- `𝓘(P)` has the seed `1` and the columns of `D'`
  have hIP : invol ι (numeratorOf h D : PowerSeries K) =
      denomWith 1 (colPos D') (fun b => (-1) ^ colPos D' b *
        ι ((numeratorOf h D).coeff (colPos D' b))) := by
    ext m
    rw [coeff_invol, Polynomial.coeff_coe]
    unfold denomWith
    rw [map_add, coeff_one, map_sum]
    have hterm : ∀ b, coeff m (PowerSeries.C ((-1) ^ colPos D' b *
        ι ((numeratorOf h D).coeff (colPos D' b))) * PowerSeries.X ^ colPos D' b) =
        if colPos D' b = m then (-1) ^ m * ι ((numeratorOf h D).coeff m) else 0 := by
      intro b
      rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · subst h1; rfl
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rfl
    simp only [hterm]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [numeratorOf_coeff_zero, h0, map_one, pow_zero, one_mul, ite_eq_left rfl]
      rw [Finset.sum_eq_zero fun b _ => ite_eq_right (colPos_pos D' b).ne', add_zero]
    rw [ite_eq_right hm0.ne', zero_add]
    by_cases hmN : m < N
    · by_cases hc : m ∈ colSet D'
      · obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hc
        rw [Finset.sum_eq_single b (fun b' _ hb' => ite_eq_right fun e =>
          hb' (colPos_injective D' (e.trans hb.symm))) (by simp), ite_eq_left hb]
      · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun e => hc
          (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, e⟩)]
        have hr : m ∈ rowSet D := by
          by_contra hr; exact hc ((hcol m hm0 hmN).mpr hr)
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hr
        rw [← hi, numeratorOf_coeff_rowPos h D hT i, map_zero, mul_zero]
    · rw [Finset.sum_eq_zero fun b _ => ite_eq_right fun e => by
          have := colPos_lt_span D' b; omega]
      rw [numeratorOf_coeff, ite_eq_right hmN, map_zero, mul_zero]
  -- `𝓘(G)` vanishes at the rows of `D'`
  have hIG : ∀ a, coeff (rowPos D' a) (invol ι (coframeOf h D : PowerSeries K)) = 0 := by
    intro a
    rw [coeff_invol, Polynomial.coeff_coe, coframeOf_eq_uniPoly]
    have h1 := rowPos_pos D' a
    have h2 := rowPos_lt_span D' a
    have hnc : rowPos D' a ∉ colSet D :=
      (hrow _ h1 (by omega)).mp (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    rw [uniPoly_coeff_of_ne _ _ _ h1 fun j e => hnc
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e⟩), map_zero, mul_zero]
  -- the actual coframe of `D'` meets its null conditions
  have hnull' : ∀ a, coeff (rowPos D' a)
      (denomWith 1 (colPos D') (coframeVecOf h D') * H) = 0 := by
    intro a
    rw [← coe_coframeOf_eq_denomWith, mul_comm, ← coeff_numeratorOf_lt h D' (rowPos_lt_span D' a),
      Polynomial.coeff_coe, numeratorOf_coeff_rowPos h D' (isUnit_iff_ne_zero.mp hT') a]
  have hx : ∀ a, rowPos D' a < N := fun a => hspan ▸ rowPos_lt_span D' a
  have hdet : IsUnit (fixedMatrix H (rowPos D') (colPos D')).det := by
    rw [fixedMatrix_eq_properMatrixOf]; exact hT'
  obtain ⟨heq, hrel⟩ := transpose_coframe ι hIH hP 1 (rowPos D') (colPos D') hx hdet _ _ hIP hIG
    hnull'
  rw [← coe_coframeOf_eq_denomWith] at heq hrel
  refine ⟨heq, fun m hm => ?_⟩
  rw [coeff_numeratorOf_lt h D' (by omega), hrel m hm]

end Generic

/-! ### The profiles of `J` and `antitranspose J` -/

section Lambda

open Endpoints

/-- The letter series of `Λ` is the series of `fracLetters`. -/
theorem lambdaSeries_eq : lambdaSeries = seriesOf fracLetters := by
  ext k; simp [lambdaSeries, seriesOf, fracLetters, lambdaLetters]

theorem fracLetters_zero : fracLetters 0 = 1 := by
  simp [fracLetters, lambdaLetters, hPos]

theorem mem_colSet_betaDiagramOf {n : ℕ} (P : Profile n) {x : ℕ} (hx : 0 < x) :
    x ∈ colSet (betaDiagramOf P) ↔ (x : ℤ) ∈ Finset.univ.image P.zeta := by
  constructor
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, by
      rw [← colPos_betaDiagramOf, hj]⟩
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    refine Fin.lastCases (motive := fun j => P.zeta j = x → x ∈ colSet (betaDiagramOf P))
      (fun e => by rw [P.zeta_last] at e; omega) (fun j e => ?_) j hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
      have := colPos_betaDiagramOf P j; omega⟩

theorem mem_rowSet_betaDiagramOf {n : ℕ} (P : Profile n) {x : ℕ}
    (hx : (x : ℤ) < P.xi 0) :
    x ∈ rowSet (betaDiagramOf P) ↔ (x : ℤ) ∈ Finset.univ.image P.xi := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, by
      rw [← rowPos_betaDiagramOf, hi]⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    refine Fin.cases (motive := fun i => P.xi i = x → x ∈ rowSet (betaDiagramOf P))
      (fun e => by omega) (fun i e => ?_) i hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      have := rowPos_betaDiagramOf P i; omega⟩

theorem span_betaDiagramOf_cellProfile {D : Diagram} (hD : IsConnectedSkew D) :
    (span (betaDiagramOf (cellProfile D).2) : ℤ) = (SkewGluing.span D : ℤ) := by
  rw [span_betaDiagramOf, span_eq_xi_zero hD]

/-- **`ph:transpose`, the coframes of `J` and `J† = antitranspose J`.**  Over the fraction field
of `Λ`, with `𝓘(f)(z) = ι(f(-z))`, the right coframe of `J†` is `𝓘(P)` and the numerator of `J†`
agrees with `𝓘(G)` below `N`. -/
theorem transpose_coframes {J : Diagram} (hJ : IsConnectedSkew J) :
    (rightCoframe fracLetters (cellProfile (antitranspose J)).2 : PowerSeries _) =
        invol lambdaInvol (numeratorOfProfile fracLetters (cellProfile J).2) ∧
      ∀ m < SkewGluing.span J,
        coeff m (numeratorOfProfile fracLetters (cellProfile (antitranspose J)).2 :
            PowerSeries _) =
          coeff m (invol lambdaInvol (rightCoframe fracLetters (cellProfile J).2)) := by
  have hJ' := isConnectedSkew_antitranspose hJ
  set D := betaDiagramOf (cellProfile J).2
  set D' := betaDiagramOf (cellProfile (antitranspose J)).2
  have hsD : (span D : ℤ) = SkewGluing.span J := span_betaDiagramOf_cellProfile hJ
  have hsD' : (span D' : ℤ) = SkewGluing.span J := by
    rw [span_betaDiagramOf_cellProfile hJ', span_antitranspose]
  have hspan : span D' = span D := by omega
  have hIH : invol lambdaInvol (seriesOf fracLetters) * seriesOf fracLetters = 1 := by
    rw [← lambdaSeries_eq]; exact invol_lambdaSeries_mul
  have hcol : ∀ x, 0 < x → x < span D → (x ∈ colSet D' ↔ x ∉ rowSet D) := by
    intro x hx0 hxN
    have hxN' : (x : ℤ) < (cellProfile J).2.xi 0 := by
      rw [← span_eq_xi_zero hJ]; omega
    rw [mem_colSet_betaDiagramOf _ hx0, mem_rowSet_betaDiagramOf _ hxN']
    change (x : ℤ) ∈ betaY (antitranspose J) ↔ (x : ℤ) ∉ betaX J
    exact betaY_antitranspose_iff hJ (by omega) (by omega)
  have hrow : ∀ y, 0 < y → y < span D → (y ∈ rowSet D' ↔ y ∉ colSet D) := by
    intro y hy0 hyN
    have hyN' : (y : ℤ) < (cellProfile (antitranspose J)).2.xi 0 := by
      rw [← span_eq_xi_zero hJ', span_antitranspose]; omega
    rw [mem_rowSet_betaDiagramOf _ hyN', mem_colSet_betaDiagramOf _ hy0]
    change (y : ℤ) ∈ betaX (antitranspose J) ↔ (y : ℤ) ∉ betaY J
    exact betaX_antitranspose_iff hJ (by omega) (by omega)
  have hT : (properMatrixOf fracLetters D).det ≠ 0 :=
    isUnit_iff_ne_zero.mp (properDet_frac_isUnit (betaDiagramOf_connected _))
  obtain ⟨h1, h2⟩ := transpose_betaDiagram lambdaInvol fracLetters fracLetters_zero hIH D D'
    hspan hcol hrow hT (properDet_frac_isUnit (betaDiagramOf_connected _))
  exact ⟨h1, fun m hm => h2 m (by omega)⟩

end Lambda

/-! ### The returned normalization and the clock -/

section Normalization

variable {K : Type*} [Field K]

/-- **`ph:transpose`, the returned normalization and clock.**  Let `G†_a = (-1)^a ι(P_a)` and
`P†_a = (-1)^a ι(G_a)`.  With the normalizer `g = G_t ≠ 0`, the clock `R_0 = P_s / g ≠ 0`, the
transposed normalizer `g† = G†_s` and clock `R_0† = P†_t / g†`:
`g† = (-1)^s ι(g R_0)`, `R_0† = (-1)^{t-s} ι(1/R_0)`, and the normalized coordinates are
`G†_a / g† = (-1)^{a-s} ι((P_a/g)/R_0)`, `P†_a / g† = (-1)^{a-s} ι((G_a/g)/R_0)`. -/
theorem transpose_normalization (ι : K →+* K) (P G P' G' : ℕ → K)
    (hG' : ∀ a, G' a = (-1) ^ a * ι (P a)) (hP' : ∀ a, P' a = (-1) ^ a * ι (G a))
    (s t : ℕ) (hg : G t ≠ 0) (hR : P s / G t ≠ 0) :
    G' s = (-1) ^ s * ι (G t * (P s / G t)) ∧
      P' t / G' s = (-1) ^ (t + s) * ι (1 / (P s / G t)) ∧
      (∀ a, G' a / G' s = (-1) ^ (a + s) * ι ((P a / G t) / (P s / G t))) ∧
      ∀ a, P' a / G' s = (-1) ^ (a + s) * ι ((G a / G t) / (P s / G t)) := by
  have hPs : P s ≠ 0 := fun e => hR (by rw [e, zero_div])
  have hsgn : ∀ a : ℕ, ((-1 : K) ^ a / (-1) ^ s) = (-1) ^ (a + s) := by
    intro a
    rw [div_eq_mul_inv, ← inv_pow, inv_neg, inv_one, pow_add]
  refine ⟨by rw [hG', mul_div_cancel₀ _ hg], ?_, fun a => ?_, fun a => ?_⟩
  · rw [hP', hG', mul_div_mul_comm, ← map_div₀, hsgn]
    congr 2; field_simp
  · rw [hG', hG', mul_div_mul_comm, ← map_div₀, hsgn]
    congr 2; field_simp
  · rw [hP', hG', mul_div_mul_comm, ← map_div₀, hsgn]
    congr 2; field_simp

/-- **`ph:transpose`, the sign of the antitransposed pair.**  If the normalized coordinates of two
fields are transported by one clock, `G†'_a = (-1)^{a-s} ι(P'_a / R_0)` and
`G†*'_a = (-1)^{a-s*} ι(P*'_a / R_0)`, then `P*'_{i+ε} = σ P'_i` with `s* = s + ε` gives
`G†*'_{i+ε} = σ G†'_i`: every parity and clock factor cancels. -/
theorem transpose_pair_sign (ι : K →+* K) (P' Ps' Gd Gds : ℕ → K) (R : K) (s ε : ℕ)
    (hGd : ∀ a, Gd a = (-1) ^ (a + s) * ι (P' a / R))
    (hGds : ∀ a, Gds a = (-1) ^ (a + (s + ε)) * ι (Ps' a / R))
    (σ : K) (hσ : σ = 1 ∨ σ = -1) (i : ℕ) (hpair : Ps' (i + ε) = σ * P' i) :
    Gds (i + ε) = σ * Gd i := by
  rw [hGds, hGd, hpair, mul_div_assoc, map_mul]
  have hισ : ι σ = σ := by rcases hσ with rfl | rfl <;> simp
  rw [hισ, show i + ε + (s + ε) = (i + s) + 2 * ε by ring, pow_add, pow_mul]
  simp only [neg_one_sq, one_pow, mul_one]
  ring

end Normalization

/-! ### The `(b)`-orientation transport -/

section Orientation

open Endpoints

/-- **`ph:transpose` in coordinates.**  `G†_a = (-1)^a ι(P_a)` for every `a`, and
`P†_a = (-1)^a ι(G_a)` below `N`. -/
theorem transpose_coeff {J : Diagram} (hJ : IsConnectedSkew J) :
    (∀ a, (rightCoframe fracLetters (cellProfile (antitranspose J)).2).coeff a =
        (-1) ^ a * lambdaInvol ((numeratorOfProfile fracLetters (cellProfile J).2).coeff a)) ∧
      ∀ a < SkewGluing.span J,
        (numeratorOfProfile fracLetters (cellProfile (antitranspose J)).2).coeff a =
          (-1) ^ a * lambdaInvol ((rightCoframe fracLetters (cellProfile J).2).coeff a) := by
  obtain ⟨h1, h2⟩ := transpose_coframes hJ
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · have := congrArg (coeff a) h1
    rwa [Polynomial.coeff_coe, coeff_invol, Polynomial.coeff_coe] at this
  · have := h2 a ha
    rwa [Polynomial.coeff_coe, coeff_invol, Polynomial.coeff_coe] at this

/-- **A `P`-pair becomes a `G`-pair on the antitransposed fields.**  For the two own fields `J`,
`J'`, a numerator identity `P'_{i+ε} = σ P_i` with `σ = ±1` becomes the coframe identity
`G'†_{i+ε} = (-1)^ε σ G†_i` on `antitranspose J`, `antitranspose J'`; with the normalizations of
`transpose_normalization` the parity `(-1)^ε` is absorbed by `s* - s = ε`
(`transpose_pair_sign`).  The transported children keep connectedness, area and the whole Schur
equality under `ι`. -/
theorem transpose_P_pair {J J' : Diagram} (hJ : IsConnectedSkew J) (hJ' : IsConnectedSkew J')
    (i ε : ℕ) (σ : FractionRing Lambda) (hσ : σ = 1 ∨ σ = -1)
    (hpair : (numeratorOfProfile fracLetters (cellProfile J').2).coeff (i + ε) =
      σ * (numeratorOfProfile fracLetters (cellProfile J).2).coeff i) :
    (rightCoframe fracLetters (cellProfile (antitranspose J')).2).coeff (i + ε) =
        (-1) ^ ε * σ * (rightCoframe fracLetters (cellProfile (antitranspose J)).2).coeff i ∧
      IsConnectedSkew (antitranspose J) ∧ IsConnectedSkew (antitranspose J') ∧
      (antitranspose J).card = J.card ∧ (antitranspose J').card = J'.card ∧
      (cellSchur J = cellSchur J' →
        cellSchur (antitranspose J) = cellSchur (antitranspose J')) := by
  have hισ : lambdaInvol σ = σ := by rcases hσ with rfl | rfl <;> simp
  refine ⟨?_, isConnectedSkew_antitranspose hJ, isConnectedSkew_antitranspose hJ',
    card_antitranspose J, card_antitranspose J', fun h => by
      rw [cellSchur_antitranspose, cellSchur_antitranspose, h]⟩
  rw [(transpose_coeff hJ').1, (transpose_coeff hJ).1, hpair, map_mul, hισ, pow_add]
  ring

end Orientation

end SkewRibbonRecognition
