-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingSupportGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingSupportGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingSupportGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LandingSupport

/-!
# The chart point and the fixed-word solution over an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-native`, `ph:zero-matrix`): the
fixed-word solve and the chart point of `LandingSupport`, over any field `K` with a letter sequence
`hk : ℤ → K`, `hk m = 0` for `m < 0`, whose weakly feasible Jacobi-Trudi determinants are nonzero.

* `fixed_solution_gen`: the fixed-word solution normalized at a column `n` of `J`.
* `lambda_point_gen`: a point of the mixed chart whose letters below `2r` are `hk`.

At `K = Frac Λ` and `hk = hΛ` these are `fixed_solution` and `lambda_point`; at the coherent letters
`cohH` they put the chart over `CohField`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison
open scoped Matrix

/-- The Jacobi-Trudi matrix of a letter sequence. -/
def jtK {K : Type*} (hk : ℤ → K) {k : ℕ} (ξ ζ : Fin k → ℤ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun i j => hk (ξ i - ζ j)

/-- The letter series `∑ hk n z^n`. -/
def lambdaK {K : Type*} [Field K] (hk : ℤ → K) : PowerSeries K :=
  PowerSeries.mk fun n => hk n

theorem coeff_lambdaK {K : Type*} [Field K] (hk : ℤ → K) (n : ℕ) :
    PowerSeries.coeff n (lambdaK hk) = hk n := by simp [lambdaK]

theorem coeff_X_pow_mul_lambdaK {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
    (m x : ℕ) : PowerSeries.coeff x (PowerSeries.X ^ m * lambdaK hk) = hk ((x : ℤ) - m) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_lambdaK]; congr 1; omega
  · rw [hneg _ (by omega)]

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
include hneg hdetK

omit hneg in
/-- **The fixed-word solution over `Λ`**, normalized at a column `n` of `J`: values `g_y` on the
unknown columns with `h_{x - n} + ∑_y g_y h_{x - y} = 0` at every fixed row `x`.  When `n ≠ 0`,
the constant term `g_0` is nonzero: otherwise the same relation, read on the columns of the
system normalized at `0`, is a nonzero null vector of an invertible matrix. -/
theorem fixed_solution_gen (μ : MarkedInner) (hl : μ.IsLegal) (hc : μ.case = .d) {s t n : ℤ}
    (hph : μ.HasPhases s t) (hn : n ∈ betaY μ.E) (hnv : n ≤ μ.width) :
    ∃ g : ℤ → K, (∀ y, y ∉ fixedCols μ s n → g y = 0) ∧
      (∀ x ∈ fixedRows μ, hk (x - n) + ∑ y ∈ fixedCols μ s n, g y * hk (x - y) = 0) ∧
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
  have hdet := hdetK hξ hζ hle
  have hR : ∀ y, y ∈ fixedRows μ ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ fixedCols μ s n := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → K), ∑ j, F (ζ j) = ∑ y ∈ fixedCols μ s n, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → K := fun i => hk (ξ i - n)
  set w := -((jtK hk ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtK hk ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → K, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ fixedCols μ s n → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ fixedRows μ, hk (x - n) + ∑ y ∈ fixedCols μ s n, g y * hk (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hk (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hk (ξ i - n) + ∑ j, w j * hk (ξ i - ζ j) = 0
    rw [show ∑ j, w j * hk (ξ i - ζ j) =
        ∑ j, hk (ξ i - ζ j) * w j from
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
  have hdet0 := hdetK hξ hζ0 hle0
  have hsum0 : ∀ (F : ℤ → K), ∑ j, F (ζ0 j) = ∑ y ∈ fixedCols μ s 0, F y :=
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
  obtain ⟨W, hWn, hWo⟩ : ∃ W : ℤ → K, W n = 1 ∧ ∀ y, y ≠ n → W y = g y :=
    ⟨fun y => if y = n then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtK hk ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, hk (ξ i - ζ0 j) * W (ζ0 j) = 0
    rw [hsum0 (fun y => hk (ξ i - y) * W y),
      ← Finset.add_sum_erase _ _ hnC0, hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    have h0C : (0 : ℤ) ∈ fixedCols μ s n ∨ (0 : ℤ) ∉ fixedCols μ s n := em _
    have hsum : ∑ y ∈ fixedCols μ s n, g y * hk (ξ i - y) =
        ∑ y ∈ (fixedCols μ s n).erase 0, g y * hk (ξ i - y) := by
      rcases h0C with h0 | h0
      · rw [← Finset.add_sum_erase _ _ h0, hgz, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsum] at hrw
    have hW : ∀ y ∈ (fixedCols μ s n).erase 0,
        hk (ξ i - y) * W y = g y * hk (ξ i - y) :=
      fun y hy => by
        have hyn : y ≠ n := fun h => by subst h; exact hnC (Finset.mem_of_mem_erase hy)
        rw [hWo y hyn]; ring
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
theorem lambda_point_gen :
    ∃ c : LandingCoords L → K,
      (chartG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧ ∀ n : ℕ, n < 2 * L.μ.period.toNat →
      PowerSeries.coeff n ((chartP L c s.toNat : PowerSeries (K)) *
        (chartG L c s.toNat t.toNat : PowerSeries (K))⁻¹) =
        hk n := by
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
  obtain ⟨g, hg0, hrow0, hgnz⟩ := fixed_solution_gen hk hdetK L.μ hl hc hph htY (by omega)
  have hCnn := fixedCols_nonneg (n := t) hl hc hph
  obtain ⟨Gt, hGtg⟩ : ∃ Gt : ℕ → K, ∀ e : ℕ, Gt e = g e :=
    ⟨fun e => g e, fun _ => rfl⟩
  obtain ⟨Gp, hGpdef⟩ : ∃ Gp : PowerSeries (K), Gp =
      PowerSeries.X ^ t.toNat + ∑ e ∈ (fixedCols L.μ s t).image Int.toNat,
        PowerSeries.C (Gt e) * PowerSeries.X ^ e := ⟨_, rfl⟩
  have himg : ∀ (F : ℕ → K),
      ∑ e ∈ (fixedCols L.μ s t).image Int.toNat, F e =
        ∑ y ∈ fixedCols L.μ s t, F y.toNat := fun F =>
    Finset.sum_image fun y hy y' hy' h => by
      have := hCnn y hy; have := hCnn y' hy'; omega
  -- the rows of `G_p H`
  have hrow : ∀ x ∈ fixedRows L.μ, PowerSeries.coeff x.toNat (Gp * lambdaK hk) = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := by
      rcases Finset.mem_union.mp hx with h | h
      · have := (hX x).mp h; omega
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h; have := (Finset.mem_filter.mp hz).2; omega
    rw [hGpdef, add_mul, Finset.sum_mul, map_add, map_sum, coeff_X_pow_mul_lambdaK hk hneg, himg]
    have hc' : ∀ y ∈ fixedCols L.μ s t, PowerSeries.coeff x.toNat
        (PowerSeries.C (Gt y.toNat) * PowerSeries.X ^ y.toNat * lambdaK hk) = g y * hk (x - y) :=
      fun y hy => by
        have := hCnn y hy
        rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_lambdaK hk hneg]
        rw [hGtg, Int.toNat_of_nonneg this, Int.toNat_of_nonneg hx0]
    rw [Finset.sum_congr rfl hc', Int.toNat_of_nonneg hx0, htz]
    exact hrow0 x hx
  set Pt : ℕ → K := fun e => PowerSeries.coeff e (Gp * lambdaK hk)
  set Rt : ℕ → K := fun m => if m = 1 then -Gt (s.toNat + L.μ.period.toNat)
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
      (chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries (K)) ≠ 0 := by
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
          ((chartG L (specC L Pt Gt Rt) s.toNat t.toNat : PowerSeries _) * lambdaK hk) := by
    intro e he
    rw [Polynomial.coeff_coe, hP e he]
    simp only [Pt]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Polynomial.coeff_coe, hG p.1 (by omega)]
  refine ⟨specC L Pt Gt Rt, hGc, fun n hn => ?_⟩
  rw [coeff_div_of_trunc hG0 hconv hn, coeff_lambdaK]

end Point

end Gen

end SkewRibbonRecognition
