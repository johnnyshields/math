-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BaseSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BaseSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BaseSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupport

/-!
# The one-period response of the wave-free chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-native`): the hypothesis
`hsupp` of `native_closures_of_row_reader` on the wave-free alphabet `landingBaseAlphabet`, from
which the first responses `landingF₁` are read.

With the outside waves at `0` the fixed-word system of the chart below `2r` is overdetermined, so
the chart has no point with the letters of `Λ` below `2r`.  The response does not need one: it is
the same element of the coordinate field for the two alphabets.

* `coeff_mul_inv_congr`: a quotient of power series, below `m`, depends only on the coefficients of
  numerator and denominator below `m`.  The waves have exponents above `N_J = r + v`, so the two
  alphabets agree up to `N_J` (`landingAlphabet_eq_base_low`).
* `inv_entry_eq_zero_of_block`: an invertible matrix that is block lower triangular with square
  diagonal blocks has a block lower triangular inverse.  The native block `JT(B, C)` is such a
  matrix for the split into `X_W`, `B₋` and the columns at most `v`, `C₋`, since `h_n = 0` for
  `n < 0` and `#B₋ = #C₋`; so the row `σ` of `JT(B, C)⁻¹` at the contact column vanishes on the
  private rows `B₋`.
* `ellResp_congr`: the response reads the linear block `JT(r + B, C)` only through that row, hence
  only at letters `h_{r + b - c}` with `b ≤ v`, all at most `N_J`.
* `landing_base_hsupp`, `landing_base_hsupp_lists`: `hsupp` for the wave-free alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

/-! ### Truncated quotients -/

section Trunc

variable {K : Type*} [Field K]

/-- The coefficients of `G⁻¹` below `m` depend only on those of `G`. -/
theorem coeff_inv_congr {G₁ G₂ : PowerSeries K} {m : ℕ}
    (hG : ∀ e < m, PowerSeries.coeff e G₁ = PowerSeries.coeff e G₂) :
    ∀ n < m, PowerSeries.coeff n G₁⁻¹ = PowerSeries.coeff n G₂⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h0 : PowerSeries.constantCoeff G₁ = PowerSeries.constantCoeff G₂ := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hG 0 (by omega)
    rw [PowerSeries.coeff_inv, PowerSeries.coeff_inv, h0]
    split_ifs with hn0
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      split_ifs with hx2
      · rw [hG x.1 (by omega), ih x.2 hx2 (by omega)]
      · rfl

/-- **A quotient below `m` depends only on the data below `m`.** -/
theorem coeff_mul_inv_congr {P₁ P₂ G₁ G₂ : PowerSeries K} {m : ℕ}
    (hP : ∀ e < m, PowerSeries.coeff e P₁ = PowerSeries.coeff e P₂)
    (hG : ∀ e < m, PowerSeries.coeff e G₁ = PowerSeries.coeff e G₂) :
    ∀ n < m, PowerSeries.coeff n (P₁ * G₁⁻¹) = PowerSeries.coeff n (P₂ * G₂⁻¹) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hP x.1 (by omega), coeff_inv_congr hG x.2 (by omega)]

end Trunc

/-! ### Block triangular inverses -/

/-- **A block lower triangular inverse.**  Let `D` be invertible, with `D_{β j} = 0` whenever `β`
is outside `p` and `j` is inside `q`, and with `p`, `q` of equal size.  Then `(D⁻¹)_{σ β} = 0` for
`σ` outside `q` and `β` inside `p`. -/
theorem inv_entry_eq_zero_of_block {K : Type*} [Field K] {k : ℕ} (D : Matrix (Fin k) (Fin k) K)
    (hD : D.det ≠ 0) (p q : Fin k → Prop) [DecidablePred p] [DecidablePred q]
    (hcard : Fintype.card {β // p β} = Fintype.card {j // q j})
    (hz : ∀ β j, ¬ p β → q j → D β j = 0) {σ : Fin k} (hσ : ¬ q σ) {β : Fin k} (hβ : p β) :
    D⁻¹ σ β = 0 := by
  classical
  set e : {j // q j} ≃ {b // p b} := Fintype.equivOfCardEq hcard.symm
  -- the square `p × q` block, its columns reindexed by `e`
  set A : Matrix {b // p b} {b // p b} K := fun b b' => D b (e.symm b')
  have hsplit : ∀ (f : Fin k → K), ∑ i, f i = ∑ i : {i // p i}, f i + ∑ i : {i // ¬ p i}, f i :=
    fun f => (Fintype.sum_subtype_add_sum_subtype p f).symm
  have hsplitq : ∀ (f : Fin k → K), ∑ i, f i = ∑ i : {i // q i}, f i + ∑ i : {i // ¬ q i}, f i :=
    fun f => (Fintype.sum_subtype_add_sum_subtype q f).symm
  -- `A` is injective: its kernel extends by zero to the kernel of `D`
  have hA : IsUnit A := by
    rw [← mulVec_injective_iff_isUnit]
    intro z₁ z₂ hz12
    set z := z₁ - z₂
    have hz0 : A *ᵥ z = 0 := by rw [mulVec_sub, hz12, sub_self]
    set Z : Fin k → K := fun j => if h : q j then z (e ⟨j, h⟩) else 0
    have hDZ : D *ᵥ Z = 0 := by
      funext b
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [hsplitq]
      have h2 : ∑ i : {i // ¬ q i}, D b i * Z i = 0 :=
        Finset.sum_eq_zero fun i _ => by simp only [Z, i.2, ↓reduceDIte, mul_zero]
      rw [h2, add_zero]
      have h1 : ∑ i : {i // q i}, D b i * Z i = ∑ i : {i // q i}, D b i * z (e i) :=
        Finset.sum_congr rfl fun i _ => by simp only [Z, i.2, ↓reduceDIte]
      rw [h1]
      by_cases hb : p b
      · have := congrFun hz0 ⟨b, hb⟩
        simp only [mulVec, dotProduct, Pi.zero_apply, A] at this
        rw [← this, ← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      · exact Finset.sum_eq_zero fun i _ => by rw [hz b i hb i.2, zero_mul]
    have hZ := eq_zero_of_mulVec_eq_zero hD hDZ
    have : z = 0 := by
      funext b
      have h := congrFun hZ (e.symm b)
      simp only [Z, (e.symm b).2, ↓reduceDIte, Pi.zero_apply] at h
      simpa using h
    exact sub_eq_zero.mp this
  -- the row `σ` of `D⁻¹`, restricted to `p`, is killed by `A`
  set u : {b // p b} → K := fun b => D⁻¹ σ b
  have huA : u ᵥ* A = 0 := by
    funext b'
    have hj := (e.symm b').2
    have h1 : (D⁻¹ * D) σ (e.symm b') = 0 := by
      rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD), one_apply_ne]
      intro h; exact hσ (h ▸ hj)
    rw [mul_apply, hsplit] at h1
    have h2 : ∑ i : {i // ¬ p i}, D⁻¹ σ i * D i (e.symm b') = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hz i _ i.2 hj, mul_zero]
    rw [h2, add_zero] at h1
    simpa only [vecMul, dotProduct, A, u, Pi.zero_apply] using h1
  have hu : u = 0 := (vecMul_injective_iff_isUnit.mpr hA) (huA.trans (zero_vecMul A).symm)
  exact congrFun hu ⟨β, hβ⟩

/-! ### The response reads the letters up to `r + v` -/

section Resp

variable {K : Type*} [Field K]

/-- The row record vanishes when the constant block is singular. -/
theorem mixedEll_of_det_eq_zero (h : ℤ → K) (r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k)
    (h0 : (jtG h B₀ C₀).det = 0) : mixedEll h r B₀ C₀ σ = 0 := by
  funext b
  unfold mixedEll
  have hnu : ¬ IsUnit (fixedBlock h r B₀ C₀).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have e : (PowerSeries.constantCoeff (R := K)).mapMatrix (fixedBlock h r B₀ C₀) =
        coeffMat 0 (fixedBlock h r B₀ C₀) := by
      ext i j
      simp [coeffMat]
    rw [e, coeffMat_zero_fixedBlock, h0]
    exact not_isUnit_zero
  rw [inv_def, Ring.inverse_non_unit _ hnu, zero_smul]
  rfl

/-- **The response depends on the letters up to `r + v` only**, when the row `σ` of the inverse
constant block vanishes at every row above `v`. -/
theorem ellResp_congr (h₁ h₂ : ℤ → K) (r v : ℕ) {k : ℕ} (ρ κ : Fin k → ℤ) (σ : Fin k)
    (hlet : ∀ n : ℤ, n ≤ (r : ℤ) + v → h₁ n = h₂ n) (hρ : ∀ i, ρ i < r) (hκ : ∀ j, 0 ≤ κ j)
    (hz : (jtG h₁ ρ κ).det ≠ 0 → ∀ β, (v : ℤ) < ρ β → (jtG h₁ ρ κ)⁻¹ σ β = 0) (x : ℤ) :
    ellResp h₁ r ρ κ σ x = ellResp h₂ r ρ κ σ x := by
  have e0 : jtG h₁ ρ κ = jtG h₂ ρ κ := by
    ext i j
    simp only [jtG, of_apply]
    exact hlet _ (by have := hρ i; have := hκ j; omega)
  by_cases hdet : (jtG h₁ ρ κ).det = 0
  · have hdet₂ : (jtG h₂ ρ κ).det = 0 := e0 ▸ hdet
    unfold ellResp
    rw [mixedEll_of_det_eq_zero h₁ r ρ κ σ hdet, mixedEll_of_det_eq_zero h₂ r ρ κ σ hdet₂]
  have hdet₂ : (jtG h₂ ρ κ).det ≠ 0 := e0 ▸ hdet
  have hzz := hz hdet
  have hmid : ∀ b, ((jtG h₁ ρ κ)⁻¹ * jtG h₁ (fun i => (r : ℤ) + ρ i) κ * (jtG h₁ ρ κ)⁻¹) σ b =
      ((jtG h₂ ρ κ)⁻¹ * jtG h₂ (fun i => (r : ℤ) + ρ i) κ * (jtG h₂ ρ κ)⁻¹) σ b := by
    intro b
    rw [← e0]
    simp only [mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : (v : ℤ) < ρ β
    · rw [hzz β hβ, zero_mul, zero_mul]
    · simp only [jtG, of_apply]
      rw [hlet _ (by have := hκ c; omega)]
  unfold ellResp
  split_ifs with hx hb
  · rw [mixedEll_coeff_one _ _ _ _ _ _ hdet, mixedEll_coeff_one _ _ _ _ _ _ hdet₂, hmid]
  · rw [mixedEll_coeff_zero _ _ _ _ _ _ hdet, mixedEll_coeff_zero _ _ _ _ _ _ hdet₂, e0]
  · rfl

end Resp

/-! ### The landing chart -/

section Landing

variable (L : LandingData)

/-- The outside waves have exponents above `r + v`. -/
theorem coeff_landingWaves_low {ιO : Type} [Fintype ιO] (pos : ιO → ℤ)
    (emb : ιO → OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width)
    (hpos : ∀ o, (L.μ.width : ℤ) < pos o) {e : ℕ} (he : e ≤ L.μ.period.toNat + L.μ.width) :
    (landingWaves L pos emb).coeff e = 0 := by
  unfold landingWaves
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [finsetSum_coeff]
  refine Finset.sum_eq_zero fun o _ => ?_
  split_ifs with ha
  · refine (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right fun h => ?_)
    have hM := a.isLt
    have h1 : L.μ.period.toNat ≤ (L.M - a.val) * L.μ.period.toNat :=
      Nat.le_mul_of_pos_left _ (by omega)
    have := hpos o
    omega
  · rfl

theorem outsidePosP_gt (p : OutsideP L.μ.E L.μ.width) :
    (L.μ.width : ℤ) < outsidePosP L.μ.E L.μ.width p :=
  (Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1).1

theorem outsidePosG_gt (g : OutsideG L.μ.E L.μ.width) :
    (L.μ.width : ℤ) < outsidePosG L.μ.E L.μ.width g :=
  (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1

/-- **The two alphabets agree up to `r + v`.** -/
theorem landingAlphabet_eq_base_low (s t : ℕ) (n : ℤ)
    (hn : n ≤ (L.μ.period.toNat : ℤ) + L.μ.width) :
    landingAlphabet L s t n = landingBaseAlphabet L s t n := by
  unfold landingAlphabet landingBaseAlphabet chartAlphabet
  split_ifs with h0
  · rfl
  · refine coeff_mul_inv_congr (m := L.μ.period.toNat + L.μ.width + 1) (fun e he => ?_)
      (fun e he => ?_) _ (by omega)
    · rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
      change (landingBaseP L s + _).coeff e = _
      rw [coeff_add, coeff_landingWaves_low L _ _ (outsidePosP_gt L) (by omega), add_zero]
    · rw [Polynomial.coeff_coe, Polynomial.coeff_coe]
      change (landingBaseG L s t + _).coeff e = _
      rw [coeff_add, coeff_landingWaves_low L _ _ (outsidePosG_gt L) (by omega), add_zero]

/-- A finite set listed injectively: the number of indices whose value satisfies `P`. -/
theorem card_subtype_of_list {k : ℕ} {ρ : Fin k → ℤ} (hρi : Function.Injective ρ) {S : Finset ℤ}
    (hS : ∀ y, y ∈ S ↔ ∃ i, ρ i = y) (P : ℤ → Prop) [DecidablePred P] :
    Fintype.card {β // P (ρ β)} = (S.filter P).card := by
  rw [Fintype.card_subtype, ← Finset.card_image_of_injective _ hρi]
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hS]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩

variable {L} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

/-- The private rows and columns of `J` are equally many. -/
theorem priv_card_eq : (privX L.μ).card = (privY L.μ).card := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  have hX := mem_betaX_iff_Xw hJ
  have hY := mem_betaY_iff_Yw hJ
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hmid := legal_mid_card hl
  have eX : (privX L.μ).card = ((Finset.Ioo (L.μ.width : ℤ) L.μ.period).filter
      fun i => Xw L.μ.E i = 1).card := by
    congr 1; ext x
    simp only [privX, Finset.mem_filter, Finset.mem_Ioo, hX]
    constructor
    · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
  have eY : (privY L.μ).card = ((Finset.Ioo (L.μ.width : ℤ) L.μ.period).filter
      fun i => Yw L.μ.E i = 1).card := by
    congr 1; ext x
    simp only [privY, Finset.mem_filter, Finset.mem_Ioo, hY]
    constructor
    · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
  rw [eX, eY]
  exact_mod_cast hmid.symm

/-- **`hsupp` on the wave-free chart.**  For any listings `ρ` of the native rows and `κ` of the
native columns with `κ σ = s`, the one-period response of the wave-free chart,
`ellResp (landingBaseAlphabet L s t) r ρ κ σ`, is nonzero at every actual row `x < N_J`. -/
theorem landing_base_hsupp {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y) {σ : Fin k} (hσ : κ σ = s) :
    ∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) →
      ellResp (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat ρ κ σ x ≠ 0 := by
  classical
  intro x hx hxN
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hρr : ∀ i, ρ i < ((L.μ.period.toNat : ℕ) : ℤ) := fun i => by
    have := (hρ (ρ i)).mpr ⟨i, rfl⟩
    rw [hrz]
    exact (Finset.mem_filter.mp this).2
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => by
    have := Finset.mem_of_mem_erase ((hκ (κ j)).mpr ⟨j, rfl⟩)
    exact ((mem_betaY_iff_Yw hJ _).mp (Finset.mem_filter.mp this).1).1
  have hcard : Fintype.card {β // (L.μ.width : ℤ) < ρ β} =
      Fintype.card {j // (L.μ.width : ℤ) < κ j} := by
    rw [card_subtype_of_list hρi hρ, card_subtype_of_list hκi hκ]
    have e1 : (nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) < y) = privX L.μ := by
      ext y
      simp only [nativeRows, privX, Finset.mem_filter]
      tauto
    have e2 : (nativeCols L.μ t).filter (fun y => (L.μ.width : ℤ) < y) = privY L.μ := by
      ext y
      simp only [nativeCols, privY, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨by omega, h1, h2⟩, h3⟩
    rw [e1, e2]
    exact priv_card_eq hc hph
  rw [← ellResp_congr (landingAlphabet L s.toNat t.toNat) _ _ L.μ.width ρ κ σ
    (fun n hn => landingAlphabet_eq_base_low L _ _ n hn) hρr hκ0 ?_ x]
  · exact landing_hsupp hc hph ρ κ hρi hκi hρ hκ hσ x hx hxN
  · intro hdet β hβ
    refine inv_entry_eq_zero_of_block _ hdet (fun β => (L.μ.width : ℤ) < ρ β)
      (fun j => (L.μ.width : ℤ) < κ j) hcard (fun β j hβ hj => ?_) (by rw [hσ]; omega) hβ
    simp only [jtG, of_apply, landingAlphabet, chartAlphabet]
    rw [ite_eq_left (by omega)]

/-- **`hsupp` on the wave-free chart, on the chart's own listings.** -/
theorem landing_base_hsupp_lists {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s) :
    ∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) →
      ellResp (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x ≠ 0 := by
  intro x hx hxN
  have hcard : (landingColsMix L s.toNat t.toNat).card = (landingRows L).card := by
    rw [landingColsMix_eq hc hph, landingRows_eq L]
    exact (native_counts L.legal hc hph).1
  have lρ : listOf (landingRows L) (landingRows L).card =
      fun i => (landingRows L).orderEmbOfFin rfl i := by
    unfold listOf; rw [dite_eq_left rfl]
  have lκ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card =
      fun i => (landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard i := by
    unfold listOf; rw [dite_eq_left hcard]
  rw [lκ] at hσ
  rw [lρ, lκ]
  refine landing_base_hsupp hc hph _ _ (Finset.orderEmbOfFin _ _).injective
    (Finset.orderEmbOfFin _ _).injective (fun y => ?_) (fun y => ?_) hσ x hx hxN
  · rw [← landingRows_eq L]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingRows L).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  · rw [← landingColsMix_eq hc hph]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i

end Landing

end SkewRibbonRecognition
