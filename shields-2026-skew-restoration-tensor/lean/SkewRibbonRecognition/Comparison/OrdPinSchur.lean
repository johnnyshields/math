-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdPinSchur.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdPinSchur.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdPinSchur.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdPinClock
import SkewRibbonRecognition.Cofaces.AmpLeftRecord

/-!
# The fine series satisfies `H G = P` coefficientwise

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the coefficients of the fine
numerator `P` and denominator `G` and the alphabet of `H = P / G` satisfy
`∑_{y ≤ x} G_y h_{x-y} = P_x` (`fine_HG_coeff`), and the numerator coefficient at the clock position
is the clock (`coeff_fineNeutralP_clock`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPS {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- **`H G = P` read at the coefficient `x`.** -/
theorem fine_HG_coeff (t x : ℕ) :
    ∑ y ∈ Finset.range (x + 1), (fineBaseG L t).coeff y * alphabet (fineH L t) ((x : ℤ) - y)
      = (fineNeutralP L).coeff x := by
  have hHG : fineH L t * (fineBaseG L t : PowerSeries (CoordField (FineCoords L))) =
      (fineNeutralP L : PowerSeries (CoordField (FineCoords L))) := by
    unfold fineH
    rw [mul_assoc, fineBaseGinv_mul, mul_one]
  have := congrArg (PowerSeries.coeff x) hHG
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  rw [Polynomial.coeff_coe] at this
  rw [← this]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
  simp only [Polynomial.coeff_coe, alphabet]
  rw [if_pos (by omega)]
  congr 3
  omega

/-- **The numerator coefficient at the clock position is the clock.** -/
theorem coeff_fineNeutralP_clock {s : ℕ} (hs : s ∈ lowPPositions L) :
    (fineNeutralP L).coeff s = coordElt (clockCoord L s) := by
  have hsv : s ≤ L.μ.width := by
    have := (Finset.mem_filter.mp hs).1
    have := Finset.mem_range.mp this
    omega
  rw [coeff_fineNeutralP, Finset.sum_ite_eq (lowPPositions L) s, if_pos hs]
  have : ∑ p : OutsideP L.μ.E L.μ.width,
      (if s = p.val.toNat then coordElt (outPC p) else 0 : CoordField (FineCoords L)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : (L.μ.width : ℤ) < (p.val : ℤ) := outsidePosP_gt L p
    have : s ≠ p.val.toNat := by omega
    rw [if_neg this]
  rw [this, add_zero]
  rfl

/-- **Rows of `J` carry no numerator coefficient**: a position that is a row of `J` is neither a
low numerator position nor an outside numerator position. -/
theorem coeff_fineNeutralP_row {x : ℕ} (hx : (x : ℤ) ∈ betaX L.μ.E) :
    (fineNeutralP L).coeff x = 0 := by
  rw [coeff_fineNeutralP]
  have h1 : ∑ k ∈ lowPPositions L,
      (if x = k then coordElt (lowPC (L := L) k) else 0 : CoordField (FineCoords L)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkx : x ≠ k := by
      rintro rfl
      exact (Finset.mem_filter.mp hk).2 hx
    rw [if_neg hkx]
  have h2 : ∑ p : OutsideP L.μ.E L.μ.width,
      (if x = p.val.toNat then coordElt (outPC p) else 0 : CoordField (FineCoords L)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp : p.val ∉ betaX L.μ.E := (Finset.mem_filter.mp p.2).2
    have hp0 : (L.μ.width : ℤ) < (p.val : ℤ) := outsidePosP_gt L p
    have : x ≠ p.val.toNat := by
      intro h
      apply hp
      have : (p.val : ℤ) = (x : ℤ) := by omega
      rw [this]; exact hx
    rw [if_neg this]
  rw [h1, h2, add_zero]

/-- A nonzero denominator coefficient at a position other than `t` is at a column of `J`. -/
theorem fineBaseG_coeff_ne_zero {t y : ℕ} (hyt : y ≠ t)
    (hne : (fineBaseG L t).coeff y ≠ 0) : (y : ℤ) ∈ betaY L.μ.E := by
  by_contra hy
  apply hne
  rw [coeff_fineBaseG]
  have h0 : (if y = t then (1 : CoordField (FineCoords L)) else 0) = 0 := if_neg hyt
  have h1 : ∑ k ∈ lowGPositions L t,
      (if y = k then coordElt (lowGC (L := L) k) else 0 : CoordField (FineCoords L)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkY : (k : ℤ) ∈ betaY L.μ.E := (Finset.mem_filter.mp hk).2.2
    have : y ≠ k := by rintro rfl; exact hy hkY
    rw [if_neg this]
  have h2 : ∑ g : OutsideG L.μ.E L.μ.width,
      (if y = g.val.toNat then coordElt (outGC g) else 0 : CoordField (FineCoords L)) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    have hgY : g.val ∈ betaY L.μ.E := (Finset.mem_filter.mp g.2).2
    have hg0 : (L.μ.width : ℤ) < (g.val : ℤ) := outsidePosG_gt L g
    have : y ≠ g.val.toNat := by
      intro h
      apply hy
      have : (y : ℤ) = g.val := by omega
      rw [this]; exact hgY
    rw [if_neg this]
  rw [h0, h1, h2]; simp

/-- `Θ_{C₀ c} = 0`: the residual vanishes at the columns of the fixed block. -/
theorem thetaSeries_col_eq_zero {K : Type*} [Field K] {k : ℕ} (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hu : IsUnit (fixedBlock h r B₀ C₀).det) (c : Fin k) :
    thetaSeries h r s B₀ C₀ (C₀ c) = 0 := by
  have := congrFun (leftRecord_mul h r s B₀ C₀ hu) c
  simp only [Matrix.vecMul, dotProduct, fixedBlock, Matrix.of_apply] at this
  unfold thetaSeries
  rw [← this]
  simp

/-- **`Θ_t[0]` is the clock.**  At an ordinary landing, with the native rows `B₀` among the rows of
`J` and every column of `J` below `r` other than `t` among `C₀`, the order-zero residual at the
column `t` is the clock coordinate `P_s` itself: `H G = P` read at `s` and at the rows `B₀` gives
`Θ_t = P_s - ∑_{y ≠ t} G_y Θ_y`, and every `Θ_y` with `G_y ≠ 0` and `y < r` is a `Θ_{C₀ c} = 0`. -/
theorem coeff_zero_theta_t_eq_clock {s t : ℕ} (hs : s ∈ lowPPositions L)
    (htv : t ≤ L.μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hBX : ∀ b, B₀ b ∈ betaX L.μ.E)
    (hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
      ∃ c, C₀ c = y) :
    PowerSeries.coeff 0 (thetaSeries (alphabet (fineH L t)) L.μ.period.toNat s B₀ C₀ t)
      = coordElt (clockCoord L s) := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set r := L.μ.period.toNat with hr
  set h : ℤ → CoordField (FineCoords L) := alphabet (fineH L t) with hh
  have hsv : s ≤ L.μ.width := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hs).1; omega
  let Y : Finset ℤ := (Finset.range r).image (Nat.cast : ℕ → ℤ)
  let G : ℤ → CoordField (FineCoords L) := fun y => (fineBaseG L t).coeff y.toNat
  have hYmem : ∀ y : ℤ, y ∈ Y ↔ 0 ≤ y ∧ y < r := fun y => by
    simp only [Y, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨by positivity, by exact_mod_cast hn⟩
    · rintro ⟨h0, h1⟩; exact ⟨y.toNat, by omega, by omega⟩
  have htY : (t : ℤ) ∈ Y := (hYmem _).2 ⟨by positivity, by omega⟩
  have hGt : G t = 1 := by
    show (fineBaseG L t).coeff (t : ℤ).toNat = 1
    rw [Int.toNat_natCast, coeff_fineBaseG]
    have h1 : ∑ k ∈ lowGPositions L t,
        (if t = k then coordElt (lowGC (L := L) k) else 0 : CoordField (FineCoords L)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have : t ≠ k := fun h => (Finset.mem_filter.mp hk).2.1 h.symm
        rw [if_neg this]
    have h2 : ∑ g : OutsideG L.μ.E L.μ.width,
        (if t = g.val.toNat then coordElt (outGC g) else 0 : CoordField (FineCoords L)) = 0 :=
      Finset.sum_eq_zero fun g _ => by
        have hg0 : (L.μ.width : ℤ) < (g.val : ℤ) := outsidePosG_gt L g
        have : t ≠ g.val.toNat := by omega
        rw [if_neg this]
    rw [h1, h2]; simp
  -- `H G = P` at a position `x < r`
  have hHG : ∀ x : ℤ, 0 ≤ x → x < r →
      ∑ y ∈ Y, G y * h (x - y) = (fineNeutralP L).coeff x.toNat := by
    intro x hx0 hxr
    have := fine_HG_coeff (L := L) t x.toNat
    rw [← this]
    have hxn : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    simp only [Y]
    rw [Finset.sum_image (fun a _ b _ hab => by exact_mod_cast hab)]
    have hsub : Finset.range (x.toNat + 1) ⊆ Finset.range r := fun n hn => by
      have := Finset.mem_range.mp hn
      exact Finset.mem_range.mpr (by omega)
    have hz : ∀ n ∈ Finset.range r, n ∉ Finset.range (x.toNat + 1) →
        G (n : ℤ) * h (x - n) = 0 := fun n _ hn => by
      have : x < (n : ℤ) := by
        have := Finset.mem_range.not.mp hn
        omega
      rw [show h (x - n) = 0 from alphabet_neg _ (by omega), mul_zero]
    rw [← Finset.sum_subset hsub hz]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [G, Int.toNat_natCast]
    rw [hxn]
  have hPs : (fineNeutralP L).coeff s = coordElt (clockCoord L s) := coeff_fineNeutralP_clock hs
  have hs1 : ∑ y ∈ Y, G y * h ((s : ℤ) - y) = coordElt (clockCoord L s) := by
    rw [hHG (s : ℤ) (by positivity) (by have := hl.hs; omega), Int.toNat_natCast, hPs]
  have hB1 : ∀ b, ∑ y ∈ Y, G y * h (B₀ b - y) = 0 := fun b => by
    have hb0 := hl.hB0 b
    rw [hHG (B₀ b) hb0 (hl.hB b)]
    exact coeff_fineNeutralP_row (by rw [Int.toNat_of_nonneg hb0]; exact hBX b)
  have th0 : ∀ d : ℤ, PowerSeries.coeff 0 (thetaSeries h r s B₀ C₀ d) =
      h (s - d) - ∑ b, PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) * h (B₀ b - d) := fun d => by
    unfold thetaSeries
    simp only [map_sub, map_sum, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, respSeries, PowerSeries.coeff_mk]
    simp
  have key := theta_schur_identity Y G (t : ℤ) htY hGt h (s : ℤ) B₀
    (fun b => PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b)) (coordElt (clockCoord L s)) hs1 hB1
  rw [th0, key]
  have hzero : ∑ y ∈ Y.erase (t : ℤ), G y * (h (s - y) -
      ∑ b, PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) * h (B₀ b - y)) = 0 := by
    refine Finset.sum_eq_zero fun y hy => ?_
    obtain ⟨hyt, hyY⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy0, hyr⟩ := (hYmem y).1 hyY
    by_cases hG : G y = 0
    · rw [hG, zero_mul]
    · have hyt' : y.toNat ≠ t := by omega
      have hYy : (y.toNat : ℤ) ∈ betaY L.μ.E :=
        fineBaseG_coeff_ne_zero hyt' (by simpa [G] using hG)
      rw [Int.toNat_of_nonneg hy0] at hYy
      obtain ⟨c, hc⟩ := hCY y hYy hy0 hyr hyt
      have := th0 y
      rw [← hc, thetaSeries_col_eq_zero h r s B₀ C₀ hD c] at this
      simp only [map_zero] at this
      rw [← hc, ← this, mul_zero]
  rw [hzero, sub_zero]

/-- **The `F_1` intercept pin `q' = +1`.**  At the denominator input of position `r + δ + t` the
fine first response is the clock itself, so its partials in the outside coordinates vanish and its
intercept `fineB` is the clock coordinate. -/
theorem fineB_inr_pin {s t : ℕ} {δ : ℤ} (hs : s ∈ lowPPositions L)
    (htv : t ≤ L.μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hBX : ∀ b, B₀ b ∈ betaX L.μ.E)
    (hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
      ∃ c, C₀ c = y)
    (g : OutsideG L.μ.E L.μ.width)
    (hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ = 0) :
    fineB t L.μ.period.toNat s δ B₀ C₀ (.inr g) = coordElt (clockCoord L s) := by
  classical
  set r := L.μ.period.toNat with hr
  set o : OutIn L := .inr g with ho
  have hF1 : fineF L t r s δ B₀ C₀ 1 o = coordElt (clockCoord L s) := by
    have hk : inKind L o = false := rfl
    have hpos : (inPos L o : ℤ) - δ = (r : ℤ) + t := by
      have : (inPos L o : ℤ) = (g.val.toNat : ℤ) := rfl
      omega
    unfold fineF
    rw [hk]
    simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG, hpos, coeffZ]
    have hneg : ∀ m : ℤ, m < 0 → alphabet (fineH L t) m = 0 := fun m hm => alphabet_neg _ hm
    have := coeff_one_thetaSeries_shift (alphabet (fineH L t)) hneg r (s : ℤ) (t : ℤ) B₀ C₀
      hl.hB (by positivity)
    simpa using this.trans (coeff_zero_theta_t_eq_clock hs htv B₀ C₀ hl hD hBX hCY)
  unfold fineB fineA
  rw [hF1]
  have hz : ∀ j : OutIn L, partialField (inFine L j) (coordElt (clockCoord L s)) = 0 := fun j => by
    rw [partialField_coordElt, if_neg]
    rcases j with p | g'
    · simp [inFine, clockCoord]
    · simp [inFine, clockCoord]
  simp [hz]

/-- **The list facts of the pin.**  The native rows are rows of `J`, and every column of `J` in
`[0, r)` other than `t` is a native column. -/
theorem ordinary_pin_list_hyps {s t : ℕ} (hn : NatListFacts L s t) :
    (∀ b, ((natRows L b : ℕ) : ℤ) ∈ betaX L.μ.E) ∧
    (∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
      ∃ c, ((natCols L t c : ℕ) : ℤ) = y) := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have wB : ∀ x : ℤ, 1 ≤ x → x < L.μ.period + L.μ.width → Xw L.μ.E x = wordB L.μ.E x :=
    fun x h1 h2 => by
      unfold Xw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have wA : ∀ x : ℤ, 1 ≤ x → x < L.μ.period + L.μ.width → Yw L.μ.E x = wordA L.μ.E x :=
    fun x h1 h2 => by
      unfold Yw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨fun b => ?_, fun y hy hy0 hyr hyt => ?_⟩
  · have hmem := (hn.hBset (natRows L b : ℕ)).2 ⟨b, rfl⟩
    simp only [SkewGluing.FoldSupplied.mixRowSet, Finset.mem_filter, Finset.mem_range] at hmem
    obtain ⟨hk, hk1, hkB⟩ := hmem
    rw [mem_betaX_iff_Xw hJ]
    refine ⟨by exact_mod_cast hk1, by omega, ?_⟩
    rw [wB _ (by exact_mod_cast hk1) (by omega)]
    exact hkB
  · have hyc := (mem_betaY_iff_Yw hJ y).1 hy
    have hy' : y.toNat ∈ (SkewGluing.FoldSupplied.nativeColSet L.μ.E L.μ.period.toNat).erase t := by
      rw [Finset.mem_erase]
      refine ⟨by omega, ?_⟩
      simp only [SkewGluing.FoldSupplied.nativeColSet, Finset.mem_insert, Finset.mem_filter,
        Finset.mem_range]
      by_cases h0 : y = 0
      · left; omega
      · right
        refine ⟨by omega, by omega, ?_⟩
        have := hyc.2.2
        rw [wA y (by omega) (by omega)] at this
        have e : ((y.toNat : ℕ) : ℤ) = y := Int.toNat_of_nonneg hy0
        rw [e]; exact this
    obtain ⟨c, hc⟩ := (hn.hCset _).1 hy'
    exact ⟨c, by rw [hc]; exact Int.toNat_of_nonneg hy0⟩

/-- **The `F_0` pin `q = +1`.**  At the denominator input of position `δ + t` the order-zero fine
response is the clock itself (no mates needed): `F_0 = Θ_t[0] = P_s`. -/
theorem fineF_zero_inr_pin {s t : ℕ} {δ : ℤ} (hs : s ∈ lowPPositions L)
    (htv : t ≤ L.μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hBX : ∀ b, B₀ b ∈ betaX L.μ.E)
    (hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t →
      ∃ c, C₀ c = y)
    (g : OutsideG L.μ.E L.μ.width) (hp : (g.val.toNat : ℤ) = δ + t) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inr g) = coordElt (clockCoord L s) := by
  have hk : inKind L (.inr g : OutIn L) = false := rfl
  have hpos : (inPos L (.inr g : OutIn L) : ℤ) - δ = t := by
    have : (inPos L (.inr g : OutIn L) : ℤ) = (g.val.toNat : ℤ) := rfl
    omega
  unfold fineF
  rw [hk]
  simp only [kindF, Bool.false_eq_true, ite_false, ordinaryFG, hpos, coeffZ,
    if_neg (by norm_num : ¬ ((0 : ℤ) < 0))]
  simpa using coeff_zero_theta_t_eq_clock hs htv B₀ C₀ hl hD hBX hCY

end SkewRibbonRecognition.Comparison
