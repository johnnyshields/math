-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartSpecialization
import SkewRibbonRecognition.Cofaces.FixedSystem
import SkewRibbonRecognition.Comparison.SourceChart
import SkewRibbonRecognition.Cofaces.NativeFold

/-!
# The one-period response of the actual mixed chart is nonzero at every actual row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-native`): the hypothesis
`hsupp` of `native_closures_of_row_reader`, on the rational coordinate field of the actual chart
of a landing at a mixed case-(d) finer.

The chart is normalized at the returned column, `G'_t = 1`, so its constant term `u` is a
coordinate when `t > 0`; its letters lie in the coordinate ring with `u` inverted (`polyLetter`).
The chart has a point over the fraction field of `Λ` at which `u ≠ 0` and its letters below `2r`
are the letters `h_n` (`lambda_point`): solve the fixed-word system of `ph:source-chart` on the rows
`X_J ∪ (r + B₋)` and the unknown columns `(Y_J \ {t}) ∪ {r + s} ∪ (r + C₋)`, which is square and
interlaced (`fixed_counts`), so its Jacobi–Trudi determinant is a nonzero skew Schur function; the
constant term of the solution is nonzero because the system normalized at `0` is invertible too
(`fixed_solution`); then put the numerator coordinates at the coefficients of `G · H`.  Below
`2r` every chart coefficient is a single coordinate (`coeff_chartP_specC`,
`coeff_chartG_specC`).  Specializing at that point (`ellResp_ne_zero_of_spec`) carries
`native_response_ne_zero` from `Λ` to the chart.

* `landing_hsupp`: for any listings `ρ` of the native rows and `κ` of the native columns with
  `κ σ = s`, the response `ellResp (landingAlphabet L s t) r ρ κ σ` is nonzero at every actual
  row `x < N_J` of `J`; `landing_hsupp_lists` is the same on the chart's own listings.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison
open scoped Matrix

/-- The `Λ` letter series `H = ∑ h_n z^n`. -/
noncomputable def lambdaH : PowerSeries (FractionRing Lambda) :=
  PowerSeries.mk fun n => algebraMap Lambda (FractionRing Lambda) (hh n)

theorem coeff_lambdaH (n : ℕ) :
    PowerSeries.coeff n lambdaH = algebraMap Lambda (FractionRing Lambda) (hh n) := by
  simp [lambdaH]

/-- The letters of `Λ` in its fraction field. -/
noncomputable def hΛ (m : ℤ) : FractionRing Lambda := algebraMap Lambda (FractionRing Lambda) (hh m)

theorem hΛ_of_neg {m : ℤ} (hm : m < 0) : hΛ m = 0 := by
  rw [hΛ, hh_of_neg hm, map_zero]

theorem coeff_X_pow_mul_lambdaH (m x : ℕ) :
    PowerSeries.coeff x (PowerSeries.X ^ m * lambdaH) = hΛ ((x : ℤ) - m) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_lambdaH, hΛ]; congr 2; omega
  · rw [hΛ_of_neg (by omega)]

theorem coeff_X_pow_add_sum {K : Type*} [Field K] (m : ℕ) (S : Finset ℕ) (a : ℕ → K) (e : ℕ) :
    PowerSeries.coeff e (PowerSeries.X ^ m + ∑ e' ∈ S, PowerSeries.C (a e') * PowerSeries.X ^ e') =
      (if e = m then 1 else 0) + if e ∈ S then a e else 0 := by
  classical
  rw [map_add, PowerSeries.coeff_X_pow, map_sum]
  congr 1
  simp only [PowerSeries.coeff_C_mul_X_pow]
  exact Finset.sum_ite_eq S e a

/-- A sum over a finite set of integers is the sum over its decreasing enumeration. -/
theorem sum_decEnum {M : Type*} [AddCommMonoid M] (S : Finset ℤ) {k : ℕ} (hS : S.card = k)
    (f : ℤ → M) : ∑ j, f (decEnum S hS j) = ∑ y ∈ S, f y := by
  have himg : Finset.univ.image (decEnum S hS) = S := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ decEnum_mem S hS j, fun h => exists_decEnum S hS h⟩
  rw [← Finset.sum_image (f := f) fun i _ j _ h => (decEnum_strictAnti S hS).injective h, himg]

theorem fixedCols_nonneg {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t n : ℤ}
    (hph : μ.HasPhases s t) : ∀ y ∈ fixedCols μ s n, 0 ≤ y := fun y hy => by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, -⟩ := period_span hl
  unfold fixedCols at hy
  rcases Finset.mem_union.mp hy with h | h
  · rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact ((mem_betaY_iff_Yw hJ y).mp (Finset.mem_of_mem_erase h)).1
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    have := (Finset.mem_filter.mp hz).2; omega

/-- **The fixed-word solution over `Λ`**, normalized at a column `n` of `J`: values `g_y` on the
unknown columns with `h_{x - n} + ∑_y g_y h_{x - y} = 0` at every fixed row `x`.  When `n ≠ 0`,
the constant term `g_0` is nonzero: otherwise the same relation, read on the columns of the
system normalized at `0`, is a nonzero null vector of an invertible matrix. -/
theorem fixed_solution (μ : MarkedInner) (hl : μ.IsLegal) (hc : μ.case = .d) {s t n : ℤ}
    (hph : μ.HasPhases s t) (hn : n ∈ betaY μ.E) (hnv : n ≤ μ.width) :
    ∃ g : ℤ → FractionRing Lambda, (∀ y, y ∉ fixedCols μ s n → g y = 0) ∧
      (∀ x ∈ fixedRows μ, hΛ (x - n) + ∑ y ∈ fixedCols μ s n, g y * hΛ (x - y) = 0) ∧
      (n ≠ 0 → g 0 ≠ 0) := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hcard, hcount⟩ := fixed_counts hl hc hph hn
  set ξ := decEnum (fixedRows μ) rfl with hξdef
  set ζ := decEnum (fixedCols μ s n) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti (fixedRows μ) rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (fixedCols μ s n) hcard
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count rfl hcard hcount
  have hdet := det_jtF_ne_zero hξ hζ hle
  have hR : ∀ y, y ∈ fixedRows μ ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ fixedCols μ s n := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → FractionRing Lambda), ∑ j, F (ζ j) = ∑ y ∈ fixedCols μ s n, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → FractionRing Lambda := fun i => hΛ (ξ i - n)
  set w := -((jtF ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtF ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → FractionRing Lambda, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ fixedCols μ s n → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ fixedRows μ, hΛ (x - n) + ∑ y ∈ fixedCols μ s n, g y * hΛ (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hΛ (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtF, Matrix.map_apply, SkewGluing.jtMatrix,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hΛ (ξ i - n) + ∑ j, w j * hΛ (ξ i - ζ j) = 0
    simp only [hΛ] at e ⊢
    rw [show ∑ j, w j * algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ j)) =
        ∑ j, algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ j)) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  refine ⟨g, hg0, hrow, fun hn0 hgz => ?_⟩
  -- the system normalized at `0`
  have h0Y : (0 : ℤ) ∈ betaY μ.E := (mem_betaY_iff_Yw hJ 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩
  obtain ⟨hcard0, hcount0⟩ := fixed_counts hl hc hph h0Y
  have hle0 : ∀ i, decEnum (fixedCols μ s 0) hcard0 i ≤ ξ i := by
    rw [hξdef]; exact decEnum_le_of_count rfl hcard0 hcount0
  set ζ0 := decEnum (fixedCols μ s 0) hcard0
  have hζ0 : StrictAnti ζ0 := decEnum_strictAnti _ hcard0
  have hdet0 := det_jtF_ne_zero hξ hζ0 hle0
  have hsum0 : ∀ (F : ℤ → FractionRing Lambda), ∑ j, F (ζ0 j) = ∑ y ∈ fixedCols μ s 0, F y :=
    fun F => sum_decEnum _ hcard0 F
  obtain ⟨j₀, hj₀⟩ : ∃ j, ζ0 j = n := exists_decEnum _ hcard0 (show n ∈ fixedCols μ s 0 from
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn0, hn⟩)))
  clear_value ζ0
  have hnY' := (mem_betaY_iff_Yw hJ n).mp hn
  have hnC0 : n ∈ fixedCols μ s 0 := Finset.mem_union_left _ (Finset.mem_insert_of_mem
    (Finset.mem_erase.mpr ⟨hn0, hn⟩))
  have hcols : (fixedCols μ s 0).erase n = (fixedCols μ s n).erase 0 := by
    ext y
    simp only [fixedCols, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
      privY, Finset.mem_filter]
    constructor
    · rintro ⟨hyn, (h | ⟨hy0, hyY⟩) | ⟨z, hz, rfl⟩⟩
      · exact ⟨by omega, Or.inl (Or.inl h)⟩
      · exact ⟨hy0, Or.inl (Or.inr ⟨hyn, hyY⟩)⟩
      · exact ⟨by omega, Or.inr ⟨z, hz, rfl⟩⟩
    · rintro ⟨hy0, (h | ⟨hyn, hyY⟩) | ⟨z, hz, rfl⟩⟩
      · exact ⟨by omega, Or.inl (Or.inl h)⟩
      · exact ⟨hyn, Or.inl (Or.inr ⟨hy0, hyY⟩)⟩
      · exact ⟨by have := hz.2; omega, Or.inr ⟨z, hz, rfl⟩⟩
  have hnC : n ∉ fixedCols μ s n := by
    simp only [fixedCols, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_image,
      privY, Finset.mem_filter, not_or]
    refine ⟨⟨by omega, fun h => h.1 rfl⟩, ?_⟩
    rintro ⟨z, hz, hzn⟩; have := hz.2; omega
  obtain ⟨W, hWn, hWo⟩ : ∃ W : ℤ → FractionRing Lambda, W n = 1 ∧ ∀ y, y ≠ n → W y = g y :=
    ⟨fun y => if y = n then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtF ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtF, Matrix.map_apply, SkewGluing.jtMatrix,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, algebraMap Lambda (FractionRing Lambda) (hh (ξ i - ζ0 j)) * W (ζ0 j) = 0
    rw [hsum0 (fun y => algebraMap Lambda (FractionRing Lambda) (hh (ξ i - y)) * W y),
      ← Finset.add_sum_erase _ _ hnC0, hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    have h0C : (0 : ℤ) ∈ fixedCols μ s n ∨ (0 : ℤ) ∉ fixedCols μ s n := em _
    have hsum : ∑ y ∈ fixedCols μ s n, g y * hΛ (ξ i - y) =
        ∑ y ∈ (fixedCols μ s n).erase 0, g y * hΛ (ξ i - y) := by
      rcases h0C with h0 | h0
      · rw [← Finset.add_sum_erase _ _ h0, hgz, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsum] at hrw
    have hW : ∀ y ∈ (fixedCols μ s n).erase 0,
        algebraMap Lambda (FractionRing Lambda) (hh (ξ i - y)) * W y = g y * hΛ (ξ i - y) :=
      fun y hy => by
        have hyn : y ≠ n := fun h => by subst h; exact hnC (Finset.mem_of_mem_erase hy)
        rw [hWo y hyn, hΛ]; ring
    rw [Finset.sum_congr rfl hW, hWn, mul_one]
    exact hrw
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hnull
  have h1 : W (ζ0 j₀) = 0 := congrFun hz j₀
  rw [hj₀, hWn] at h1
  exact one_ne_zero h1

section Point

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

/-- **A point of the chart with the letters of `Λ` below `2r`**, at which the constant term of the
denominator is nonzero. -/
theorem lambda_point :
    ∃ c : LandingCoords L → FractionRing Lambda,
      (chartG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, n < 2 * L.μ.period.toNat →
      PowerSeries.coeff n ((chartP L c s.toNat : PowerSeries (FractionRing Lambda)) *
        (chartG L c s.toNat t.toNat : PowerSeries (FractionRing Lambda))⁻¹) =
        algebraMap Lambda (FractionRing Lambda) (hh n) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hsz : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have htz : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0
  have hX := mem_betaX_iff_Xw hJ
  have hY := mem_betaY_iff_Yw hJ
  obtain ⟨-, hYt, hYrs, -⟩ := mixed_slots hl hc hph
  have htY : t ∈ betaY L.μ.E := (hY t).mpr ⟨ht0, by omega, hYt⟩
  obtain ⟨g, hg0, hrow0, hgnz⟩ := fixed_solution L.μ hl hc hph htY (by omega)
  have hCnn := fixedCols_nonneg (n := t) hl hc hph
  obtain ⟨Gt, hGtg⟩ : ∃ Gt : ℕ → FractionRing Lambda, ∀ e : ℕ, Gt e = g e :=
    ⟨fun e => g e, fun _ => rfl⟩
  obtain ⟨Gp, hGpdef⟩ : ∃ Gp : PowerSeries (FractionRing Lambda), Gp =
      PowerSeries.X ^ t.toNat + ∑ e ∈ (fixedCols L.μ s t).image Int.toNat,
        PowerSeries.C (Gt e) * PowerSeries.X ^ e := ⟨_, rfl⟩
  have himg : ∀ (F : ℕ → FractionRing Lambda),
      ∑ e ∈ (fixedCols L.μ s t).image Int.toNat, F e =
        ∑ y ∈ fixedCols L.μ s t, F y.toNat := fun F =>
    Finset.sum_image fun y hy y' hy' h => by
      have := hCnn y hy; have := hCnn y' hy'; omega
  -- the rows of `G_p H`
  have hrow : ∀ x ∈ fixedRows L.μ, PowerSeries.coeff x.toNat (Gp * lambdaH) = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := by
      rcases Finset.mem_union.mp hx with h | h
      · have := (hX x).mp h; omega
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; have := (Finset.mem_filter.mp hz).2; omega
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaH, himg]
    have hc' : ∀ y ∈ fixedCols L.μ s t, PowerSeries.coeff x.toNat
        (PowerSeries.C (Gt y.toNat) * PowerSeries.X ^ y.toNat * lambdaH) = g y * hΛ (x - y) :=
      fun y hy => by
        have := hCnn y hy
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaH]
        rw [hGtg, Int.toNat_of_nonneg this, Int.toNat_of_nonneg hx0]
    rw [Finset.sum_congr rfl hc', Int.toNat_of_nonneg hx0, htz]
    exact hrow0 x hx
  set Pt : ℕ → FractionRing Lambda := fun e => PowerSeries.coeff e (Gp * lambdaH)
  set Rt : ℕ → FractionRing Lambda := fun m => if m = 1 then -Gt (s.toNat + L.μ.period.toNat)
    else 0
  have hrs : (((s.toNat + L.μ.period.toNat : ℕ)) : ℤ) ∈ fixedCols L.μ s t := by
    unfold fixedCols
    exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl (by push_cast; omega)))
  have hrsY : (((s.toNat + L.μ.period.toNat : ℕ)) : ℤ) ∉ betaY L.μ.E := fun h => by
    have := ((hY _).mp h).2.2; push_cast at this; rw [hsz, hrz, add_comm] at this; omega
  have mLG : ∀ e : ℕ, e ∈ lowGPositions L t.toNat ↔
      e < L.μ.width + 1 ∧ e ≠ t.toNat ∧ (e : ℤ) ∈ betaY L.μ.E :=
    fun e => by simp only [lowGPositions, Finset.mem_filter, Finset.mem_range]
  have mAC : ∀ y : ℤ, y ∈ availableCols L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∈ betaY L.μ.E :=
    fun y => by simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo]
  have mLP : ∀ e : ℕ, e ∈ lowPPositions L ↔ e < L.μ.width + 1 ∧ (e : ℤ) ∉ betaX L.μ.E :=
    fun e => by simp only [lowPPositions, Finset.mem_filter, Finset.mem_range]
  have mAR : ∀ y : ℤ, y ∈ availableRows L.μ.E L.μ.width ↔
      ((L.μ.width : ℤ) < y ∧ y < span L.μ.E) ∧ y ∉ betaX L.μ.E :=
    fun y => by simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo]
  -- the coefficients of `G_p`
  have hGp : ∀ e : ℕ, PowerSeries.coeff e Gp = (if e = t.toNat then 1 else 0) + Gt e := by
    intro e
    rw [hGpdef, coeff_X_pow_add_sum, add_right_inj]
    by_cases he : (e : ℤ) ∈ fixedCols L.μ s t
    · rw [ite_eq_left (Finset.mem_image.mpr ⟨_, he, by simp⟩)]
    · rw [hGtg, hg0 e he, ite_self]
  -- the denominator below `2r`
  have hG : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      (chartG L (specC L Pt Gt Rt) s.toNat t.toNat).coeff e = PowerSeries.coeff e Gp := by
    intro e he
    rw [coeff_chartG_specC hc Pt Gt Rt s.toNat t.toNat he, hGp]
    simp only [Rt, ite_true]
    have hRS : (e = s.toNat + L.μ.period.toNat) ↔ (e : ℤ) = L.μ.period + s := by
      constructor
      · intro h; rw [h]; push_cast; omega
      · intro h; omega
    by_cases hf : (e : ℤ) ∈ fixedCols L.μ s t
    · unfold fixedCols at hf
      rcases Finset.mem_union.mp hf with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · have he' : e = s.toNat + L.μ.period.toNat := hRS.mpr h
          have c0 : ¬ e = t.toNat := by omega
          have c1 : ¬ e ∈ lowGPositions L t.toNat := fun h' => by
            have := ((mLG _).mp h').1; omega
          have c2 : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h' =>
            hrsY (by rw [← he']; exact ((mAC _).mp h').2)
          have c3 : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
              availableCols L.μ.E L.μ.width) := fun h' => by
            have := ((mAC _).mp h'.2).1.1; push_cast [h'.1] at this; omega
          rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left he', ite_eq_right c3,
            ← he']
          ring
        · have hYm := Finset.mem_of_mem_erase h
          have hY' := (hY _).mp hYm
          have h0 := Finset.ne_of_mem_erase h
          have c0 : ¬ e = t.toNat := by omega
          have c4 : ¬ e = s.toNat + L.μ.period.toNat := fun h' =>
            hrsY (by rw [← h']; exact hYm)
          have c3 : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
              availableCols L.μ.E L.μ.width) := fun h' => by
            have := ((mAC _).mp h'.2).1.1; have := hY'.2.1; omega
          rw [ite_eq_right c0, ite_eq_right c4, ite_eq_right c3]
          by_cases hev : e < L.μ.width + 1
          · have c1 : e ∈ lowGPositions L t.toNat := (mLG e).mpr ⟨hev, by omega, hYm⟩
            have c2 : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h' => by
              have := ((mAC _).mp h').1.1; omega
            rw [ite_eq_left c1, ite_eq_right c2]
            ring
          · have c1 : ¬ e ∈ lowGPositions L t.toNat := fun h' => hev ((mLG e).mp h').1
            have c2 : (e : ℤ) ∈ availableCols L.μ.E L.μ.width :=
              (mAC _).mpr ⟨⟨by omega, hY'.2.1⟩, hYm⟩
            rw [ite_eq_right c1, ite_eq_left c2]
            ring
      · obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h
        obtain ⟨hyY, hyv, hyr⟩ := Finset.mem_filter.mp hy
        have c0 : ¬ e = t.toNat := by omega
        have c1 : ¬ e ∈ lowGPositions L t.toNat := fun h' => by have := ((mLG e).mp h').1; omega
        have c2 : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h' => by
          have := ((mAC _).mp h').1.2; omega
        have c4 : ¬ e = s.toNat + L.μ.period.toNat := fun h' => by
          have := hRS.mp h'; omega
        have hey : ((e - L.μ.period.toNat : ℕ) : ℤ) = y := by
          have : L.μ.period.toNat ≤ e := by omega
          push_cast [this]; omega
        have c3 : L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
            availableCols L.μ.E L.μ.width :=
          ⟨by omega, (mAC _).mpr ⟨⟨by omega, by omega⟩, by rw [hey]; exact hyY⟩⟩
        rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4, ite_eq_left c3]
        ring
    · have hGe : Gt e = 0 := by rw [hGtg]; exact hg0 e hf
      have hne : ¬ e = s.toNat + L.μ.period.toNat := fun h => hf (by
        unfold fixedCols
        exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl (hRS.mp h))))
      have hA : ¬ e ∈ lowGPositions L t.toNat := fun h => by
        obtain ⟨h1, h2, h3⟩ := (mLG e).mp h
        exact hf (Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by omega, h3⟩)))
      have hB : ¬ (e : ℤ) ∈ availableCols L.μ.E L.μ.width := fun h => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (mAC _).mp h
        exact hf (Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by omega, h3⟩)))
      have hC' : ¬ (L.μ.period.toNat ≤ e ∧ ((e - L.μ.period.toNat : ℕ) : ℤ) ∈
          availableCols L.μ.E L.μ.width) := fun h => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (mAC _).mp h.2
        have hle := h.1
        exact hf (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
          ⟨h3, h1, by push_cast [hle] at h2 ⊢; omega⟩, by push_cast [hle]; omega⟩))
      rw [hGe, ite_eq_right hne, ite_eq_right hA, ite_eq_right hB, ite_eq_right hC']
      ring
  have hGc : (chartG L (specC L Pt Gt Rt) s.toNat t.toNat).coeff 0 ≠ 0 := by
    rw [hG 0 (by omega), hGp]
    by_cases ht : t = 0
    · have h0 : (0 : ℤ) ∉ fixedCols L.μ s t := by
        simp only [fixedCols, Finset.mem_union, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_image, privY, Finset.mem_filter, not_or]
        refine ⟨⟨by omega, fun h => h.1 (by omega)⟩, ?_⟩
        rintro ⟨z, hz, hzn⟩; have := hz.2; omega
      rw [ite_eq_left (by omega)]
      rw [hGtg, Nat.cast_zero, hg0 0 h0, add_zero]
      exact one_ne_zero
    · rw [ite_eq_right (by omega), zero_add, hGtg]
      exact hgnz ht
  have hG0 : PowerSeries.constantCoeff
      (chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries (FractionRing Lambda)) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hGc
  -- the numerator below `2r`
  have hP : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      (chartP L (specC L Pt Gt Rt) s.toNat).coeff e = Pt e := by
    intro e he
    rw [coeff_chartP_specC hc Pt Gt Rt s.toNat he]
    by_cases hf : (e : ℤ) ∈ fixedRows L.μ
    · have hPt : Pt e = 0 := by
        have := hrow _ hf
        simp only [Int.toNat_natCast] at this
        exact this
      rw [hPt]; simp
    · have hX' : (e : ℤ) ∉ betaX L.μ.E := fun h => hf (Finset.mem_union_left _ h)
      have hpr : ∀ y, y ∈ privX L.μ → (e : ℤ) ≠ L.μ.period + y := fun y hy h =>
        hf (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, h.symm⟩))
      by_cases hev : e < L.μ.width + 1
      · rw [ite_eq_left ((mLP e).mpr ⟨hev, hX'⟩),
          ite_eq_right (fun h => by have := ((mAR _).mp h).1.1; omega),
          ite_eq_right (fun h => by have := h.1; omega)]
        ring
      · by_cases heN : (e : ℤ) < span L.μ.E
        · rw [ite_eq_right (fun h => hev ((mLP e).mp h).1),
            ite_eq_left ((mAR _).mpr ⟨⟨by omega, heN⟩, hX'⟩),
            ite_eq_right (fun h => by have := ((mAR _).mp h.2).1.1; omega)]
          ring
        · have heN' : (span L.μ.E : ℤ) < e := by
            rcases (show (e : ℤ) = span L.μ.E ∨ (span L.μ.E : ℤ) < e by omega) with h | h
            · exact absurd ((hX _).mpr ⟨by omega, by omega, by rw [h]; exact Xw_span (by omega)⟩)
                hX'
            · exact h
          have hmem : ((e - L.μ.period.toNat : ℕ) : ℤ) ∉ betaX L.μ.E := fun h =>
            hpr _ (Finset.mem_filter.mpr ⟨h, by omega, by omega⟩)
              (by omega)
          rw [ite_eq_right (fun h => hev ((mLP e).mp h).1),
            ite_eq_right (fun h => by have := ((mAR _).mp h).1.2; omega),
            ite_eq_left ⟨by omega, (mAR _).mpr ⟨⟨by omega, by omega⟩, hmem⟩⟩]
          ring
  -- the quotient
  have hconv : ∀ e : ℕ, e < 2 * L.μ.period.toNat →
      PowerSeries.coeff e ((chartP L (specC L Pt Gt Rt) s.toNat : PowerSeries _)) =
        PowerSeries.coeff e
          ((chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries _) * lambdaH) := by
    intro e he
    rw [Polynomial.coeff_coe, hP e he]
    simp only [Pt]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_coe, hG p.1 (by omega)]
  refine ⟨specC L Pt Gt Rt, hGc, fun n hn => ?_⟩
  rw [coeff_div_of_trunc hG0 hconv hn, coeff_lambdaH]

/-- **`hsupp` on the chart's field.**  For any listings `ρ` of the native rows `X_J ∩ (0, r)` and
`κ` of the native columns `(Y_J ∩ [0, r)) \ {t}` with `κ σ = s`, the one-period response of the
actual chart, `ellResp (landingAlphabet L s t) r ρ κ σ`, is nonzero at every actual row
`x < N_J`. -/
theorem landing_hsupp {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y) {σ : Fin k} (hσ : κ σ = s) :
    ∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) →
      ellResp (landingAlphabet L s.toNat t.toNat) L.μ.period.toNat ρ κ σ x ≠ 0 := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := lambda_point hc hph
  set P := MvPolynomial (LandingCoords L) ℚ
  set GX : P[X] := chartG L (fun i => MvPolynomial.X i) s.toNat t.toNat
  set PX : P[X] := chartP L (fun i => MvPolynomial.X i) s.toNat
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (chartG L c s.toNat t.toNat).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_chartG, hevX]
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hevu, h, map_zero])
  set R := Localization.Away u
  have hinjP : Function.Injective (algebraMap P R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have hiP : Function.Injective (algebraMap P (CoordField (LandingCoords L))) :=
    IsFractionRing.injective P _
  have huK : IsUnit (algebraMap P (CoordField (LandingCoords L)) u) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hu0)
  have huΛ : IsUnit (ev u) := isUnit_iff_ne_zero.mpr (by rw [hevu]; exact hc0)
  set f : R →+* CoordField (LandingCoords L) := IsLocalization.Away.lift u huK
  set φ : R →+* FractionRing Lambda := IsLocalization.Away.lift u huΛ
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ (hinjP h), fun h => congrArg _ (hiP h)⟩
  have hfP : ∀ a : P, f (algebraMap P R a) = algebraMap P _ a := IsLocalization.Away.lift_eq u huK
  have hφP : ∀ a : P, φ (algebraMap P R a) = ev a := IsLocalization.Away.lift_eq u huΛ
  set U : Rˣ := (IsLocalization.Away.algebraMap_isUnit (S := R) u).unit
  have hGR : (GX.map (algebraMap P R)).coeff 0 = (U : R) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → R := polyLetter (PX.map (algebraMap P R)) (GX.map (algebraMap P R)) U
  have hfR : (fun n => f (hR n)) = landingAlphabet L s.toNat t.toNat := by
    funext n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P R) = algebraMap P (CoordField (LandingCoords L)) :=
      RingHom.ext hfP
    rw [e1, map_chartP, map_chartG]
    rfl
  have hφ : ∀ n : ℤ, n < 2 * L.μ.period →
      φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n) := by
    intro n hn
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : φ.comp (algebraMap P R) = ev := RingHom.ext hφP
    rw [e1, map_chartP, map_chartG, hevX]
    split_ifs with h
    · rw [hh_of_neg h, map_zero]
    · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]
  have hph' := hph
  have := ellResp_ne_zero_of_spec L.legal hc hph' f hf φ hR hφ ρ κ hρi hκi hρ hκ hσ
  rwa [hfR] at this

end Point


/-! ### The chart's own listings -/

section Lists

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
include hc hph

omit hc hph in
theorem landingRows_eq (L : LandingData) : landingRows L = nativeRows L.μ := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  ext y
  simp only [landingRows, nativeRows, SkewGluing.FoldSupplied.mixRowSet, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hk1, hB⟩, rfl⟩
    refine ⟨(mem_betaX_iff_wordB hJ (by omega) (by omega)).mpr hB, by omega⟩
  · rintro ⟨hy, hyr⟩
    have hy1 := ((mem_betaX_iff_Xw hJ y).mp hy).1
    refine ⟨y.toNat, ⟨by omega, by omega, ?_⟩, by omega⟩
    have := (mem_betaX_iff_wordB hJ (k := y) hy1 (by omega)).mp hy
    rwa [Int.toNat_of_nonneg (by omega)]

theorem landingColsMix_eq : landingColsMix L s.toNat t.toNat = nativeCols L.μ t := by
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  obtain ⟨hr1, hspan⟩ := period_span L.legal
  obtain ⟨hYs, -, -, -⟩ := mixed_slots L.legal hc hph
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hY := mem_betaY_iff_Yw hJ
  ext y
  simp only [landingColsMix, landingColsOrd, nativeCols, SkewGluing.FoldSupplied.mixColSet,
    SkewGluing.FoldSupplied.nativeColSet,
    Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨k, ⟨hkt, rfl | ⟨hk, hk1, hA⟩⟩, rfl⟩)
    · refine ⟨by omega, (hY _).mpr ⟨by omega, by omega, ?_⟩, by omega⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact hYs
    · refine ⟨by omega, (hY 0).mpr ⟨le_rfl, by omega, Yw_zero _⟩, by omega⟩
    · refine ⟨by omega, (mem_betaY_iff_wordA hJ (by omega) (by omega)).mpr hA, by omega⟩
  · rintro ⟨hyt, hy, hyr⟩
    have hy0 := ((hY y).mp hy).1
    by_cases hys : y = s
    · exact Or.inl (by omega)
    right
    refine ⟨y.toNat, ⟨by omega, ?_⟩, by omega⟩
    rcases hy0.lt_or_eq with h | h
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      have := (mem_betaY_iff_wordA hJ (k := y) (by omega) (by omega)).mp hy
      rwa [Int.toNat_of_nonneg (by omega)]
    · exact Or.inl (by omega)

/-- **`hsupp` on the chart's own listings.**  With the increasing listings `listOf` of the chart
(`landingF₁`) and the column `σ` of the contact `s`, the one-period response is nonzero at every
actual row `x < N_J`. -/
theorem landing_hsupp_lists {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s) :
    ∀ x ∈ betaX L.μ.E, x < (span L.μ.E : ℤ) →
      ellResp (landingAlphabet L s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x ≠ 0 := by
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
  refine landing_hsupp hc hph _ _ (Finset.orderEmbOfFin _ _).injective
    (Finset.orderEmbOfFin _ _).injective (fun y => ?_) (fun y => ?_) hσ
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

end Lists

end SkewRibbonRecognition
