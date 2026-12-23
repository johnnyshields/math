/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8NativeWordsAt
import SkewRestorationBash.PureCellH8StartOfReceipt
import SkewRestorationBash.PureCellTerminalHeads
import SkewRestorationBash.Exit.CellsReceiptOmit

/-!
# The h8 calibration of an ending read

For a full child on `c + [0, p + w]` the head at `c + p` is its terminal head.  The regular terminal
block of the whole (`actual_ending_head_regular`, `eq:terminal-high-blocks-H4/H5`) is the child's
proper terminal block plus `b₁ ⊗ ρ`.  With the native terminal dictionary `L₀ = T₋ + b₋ ρ`
(`eq:singly-free-heads-H8a`, the hypothesis `hTerm`) and `b₁ ≡ b₋ (mod e₀)`, the block is the native
zero model plus a multiple of the common native gap, which is `FirstGridHeadCalibration` with start
count zero.  This is the ending-read counterpart of `original_start_h8_calibration_at_first`.
-/

open scoped Matrix
namespace SkewRestorationBash
open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

local notation "PS" => PowerSeries CohField

theorem coeff_mul_windowSeries {w : ℕ} (X : PowerSeries CohField) (f : Fin (w + 1) → CohField)
    (i : Fin (w + 1)) :
    PowerSeries.coeff i.val (X * windowSeries f) = (powerSeriesToeplitz w X *ᵥ f) i := by
  classical
  have hF (k : ℕ) (hk : k < w + 1) : PowerSeries.coeff k (windowSeries f) = f ⟨k, hk⟩ := by
    rw [windowSeries, PowerSeries.coeff_mk, dif_pos hk]
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hmv : (powerSeriesToeplitz w X *ᵥ f) i =
      ∑ j : Fin (w + 1), (if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) X else 0) * f j := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k X) (w + 1) i j * f j = _
    rw [Shields.toeplitzLower_apply]
  rw [hmv]
  have hi := i.isLt
  have e1 : ∑ j : Fin (w + 1), (if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) X else 0) * f j =
      ∑ k ∈ Finset.range (w + 1), (if k ≤ i.val then PowerSeries.coeff (i.val - k) X *
        (if h : k < w + 1 then f ⟨k, h⟩ else 0) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then PowerSeries.coeff (i.val - k) X *
        (if h : k < w + 1 then f ⟨k, h⟩ else 0) else 0) (w + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ i.val
    · simp [h, j.isLt]
    · simp [h]
  rw [e1, ← Finset.sum_filter]
  have e2 : Finset.filter (fun k => k ≤ i.val) (Finset.range (w + 1)) = Finset.range (i.val + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [e2]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [hF k (by omega), dif_pos (by omega)]
  simp [mul_comm]


def endWholeGauge {n : ℕ} (C : PhysicalCoframeCap n) : (PowerSeries CohField)ˣ :=
  normalizedSeriesUnit (PowerSeries.mk C.coefficients) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero)

private theorem end_gauge_lower {n : ℕ} (C : PhysicalCoframeCap n) :
    (C.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
  intro i j hij
  change Shields.toeplitzLower C.coefficients (n + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show i.val < j.val from hij))]

private theorem end_window_gauge {n q S : ℕ} (h : q + (S + 1) ≤ n + 1) (C : PhysicalCoframeCap n) :
    regularWindowGauge h C.gauge (end_gauge_lower C) = capSeriesGauge S (endWholeGauge C) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower C.coefficients (n + 1) (strideWindow h i) (strideWindow h j) =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k (PowerSeries.mk C.coefficients)) (S + 1) i j
  simp only [Shields.toeplitzLower_apply, PowerSeries.coeff_mk]
  change (if q + j.val ≤ q + i.val then C.coefficients (q + i.val - (q + j.val)) else 0) = _
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left (Nat.add_le_add_left hij q), ite_eq_left hij,
      show q + i.val - (q + j.val) = i.val - j.val by omega]
  · rw [ite_eq_right (show ¬ q + j.val ≤ q + i.val by omega), ite_eq_right hij]


theorem endWholeGauge_coeff {n : ℕ} (C : PhysicalCoframeCap n) (k : ℕ) :
    PowerSeries.coeff k (endWholeGauge C : PowerSeries CohField) = C.coefficients k := by
  change PowerSeries.coeff k (PowerSeries.mk C.coefficients) = _
  rw [PowerSeries.coeff_mk]

/-- **The calibration of an ending read.**  The read has a full child on `c + [0, p + w]` and its
head at `c + p` is the terminal head of that child.  The regular terminal block of the whole
(`actual_ending_head_regular`) is the child's proper terminal block plus `b₁ ⊗ ρ`, with `b₁` the
first grid's vector and `ρ` the terminal input row; the native terminal dictionary `hTerm`
(`L₀ = T₋ + b₋ ρ`, `eq:singly-free-heads-H8a`) turns the proper block into the native zero model,
and `b₁ ≡ b₋ (mod e₀)` leaves a multiple `μ` of the native gap row. -/
theorem ending_read_calibration_at {η : MarkedInner} {D : Diagram} {n c : ℕ}
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (AE : CentralOccupiedGridReceipt η (l := η.period.toNat) ht hw)
    (N O : H8NativeRead η.width) (T : PS) (hT : T = centralNativeCellProduct η)
    (hcount : cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat) = 0)
    (hlow : ∀ k < η.period.toNat,
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k ∈ letterField η.period.toNat)
    (b₁ : Fin (η.width + 1) → CohField) (μ : CohField)
    (hμ : μ ∈ centralOtherRaws (η.period.toNat + η.width))
    (hb₁ : b₁ = N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) +
      μ • (Pi.single 0 1 : Fin (η.width + 1) → CohField))
    (hbK : ∀ i, ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i ∈
          centralOtherRaws (η.period.toNat + η.width))
    (hshape : ∀ k ≤ η.period.toNat + η.width, ∃ x e : CohField,
      x ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      e ∈ centralOtherRaws (η.period.toNat + η.width) ∧
      (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k = x +
        topQuotientOf physicalLetters (chartBeta η.E) *
          (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
            ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
              Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
                ⟨k - η.period.toNat, by omega⟩ else 0) +
        (topQuotientOf physicalLetters (chartBeta η.E))⁻¹ * e)
    (hTerm : normalizedInverse (capSeriesGauge η.width
        (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)))
      (AE.cell.window.proper.submatrix
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : η.period.toNat + (η.width + 1) ≤ η.period.toNat + η.width + 1))) =
      N.zeroModel - Matrix.vecMulVec
        (N.zeroModel *ᵥ (Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField))
        ((Pi.single (Fin.last η.width) 1 : Fin (η.width + 1) → CohField) ᵥ*
          powerSeriesToeplitz η.width T)) :
    FirstGridHeadCalibration (η.period.toNat + η.width)
      (cellStart (chartBeta D) (η.period.toNat + η.width) (c + η.period.toNat))
      ((wholePhysicalCoframeCap (cellProfile D).2 ht).normalized.submatrix
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1))
        (strideWindow (by omega : c + η.period.toNat + (η.width + 1) ≤ n + 1)))
      N.zeroModel (h8CommonStart N O T) (h8CommonGap η.width T) := by
  classical
  let p := η.period.toNat
  let w := η.width
  let S := p + w
  let C := wholePhysicalCoframeCap (cellProfile D).2 ht
  let Aw := endWholeGauge C
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  let R := AE.cell.forward
  let L := AE.cell.backward
  have hpS : p ≤ S := Nat.le_add_right p w
  have hps : 0 < S := hp.trans_le hpS
  -- the pole constant
  have hanc := actual_head_anchor_receipt hps AE.border.rows AE.border.cols
    AE.border.terminalRow AE.border.leastCol AE.border.inverse AE.border.raw_mul
  have hr := AE.readout
  dsimp only at hanc hr
  rw [hr.1] at hanc
  have hχ₀ : χ ≠ 0 := hanc.2.1
  have hχv : centralInfinity S χ = WithZero.exp 1 := hanc.2.2.1
  -- own coframes omit the selected raw
  have hown := terminal_own_coframes_omit_anchor R L AE.forward_unit AE.backward_unit
    (central_occupied_numerator_omits ht hp hw AE)
  -- the series of the identification
  let col : Fin (w + 1) → CohField :=
    ((capSeriesGauge w Aw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁)
  let Dser : PS := PowerSeries.mk fun k => PowerSeries.coeff (p + k) (Aw : PS) - PowerSeries.coeff (p + k) R
  choose! x e hx he hsh using hshape
  let xs : PS := PowerSeries.mk fun k => x (p + k) - PowerSeries.coeff (p + k) R
  let es : PS := PowerSeries.mk fun k => e (p + k)
  let as : PS := windowSeries col
  have hD : ∀ k ≤ w, PowerSeries.coeff k Dser =
      PowerSeries.coeff k (xs + PowerSeries.C χ * as + PowerSeries.C χ⁻¹ * es) := by
    intro k hk
    have hk' : p + k ≤ S := by omega
    have h1 := hsh (p + k) hk'
    rw [dite_eq_left ⟨by omega, hk'⟩] at h1
    have e1 : (⟨p + k - p, by omega⟩ : Fin (w + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp)
    rw [e1] at h1
    have hcol : PowerSeries.coeff k as = col ⟨k, by omega⟩ :=
      congrFun (coframe_column_window_series col) ⟨k, by omega⟩
    simp only [Dser, xs, es, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hcol]
    rw [endWholeGauge_coeff]
    rw [h1]
    ring
  have hlower := end_gauge_lower C
  have hwin : regularWindowGauge hw C.gauge hlower =
      Units.map (powerSeriesToeplitz (p + w)).toMonoidHom Aw := end_window_gauge hw C
  have hlo : ∀ k < p, PowerSeries.coeff k (Aw : PS) = PowerSeries.coeff k R := by
    intro k hk
    rw [endWholeGauge_coeff]
    exact AE.cell.own_prefix k hk
  have hband : ∀ k ≤ w, PowerSeries.coeff (p + k) (Aw : PS) - PowerSeries.coeff (p + k) R =
      PowerSeries.coeff k Dser := fun k _ => by simp only [Dser, PowerSeries.coeff_mk]
  have hlowK : ∀ k < p, C.coefficients k ∈ centralOtherRaws S := by
    intro k hk
    apply Subfield.closure_mono _ (hlow k hk)
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨l, ne_of_lt ((show l < p from hl).trans_le hpS), rfl⟩
  have hA : ∀ k ≤ w, PowerSeries.coeff k (Aw : PS) ∈ centralOtherRaws S := by
    intro k hk
    rw [endWholeGauge_coeff]
    exact hlowK k (by omega)
  have hL : ∀ k ≤ w, PowerSeries.coeff k L ∈ centralOtherRaws S := fun k hk =>
    hown.2 k (by omega)
  have hxs : ∀ k ≤ w, PowerSeries.coeff k xs ∈ centralOtherRaws S := by
    intro k hk
    simp only [xs, PowerSeries.coeff_mk]
    exact (centralOtherRaws S).sub_mem (hx (p + k) (by omega)) (hown.1 (p + k) (by omega))
  have has : ∀ k ≤ w, PowerSeries.coeff k as ∈ centralOtherRaws S := by
    intro k hk
    have hcol : PowerSeries.coeff k as = col ⟨k, by omega⟩ :=
      congrFun (coframe_column_window_series col) ⟨k, by omega⟩
    rw [hcol]
    exact hbK _
  have hes : ∀ k ≤ w, PowerSeries.coeff k es ∈ centralOtherRaws S := by
    intro k hk
    simp only [es, PowerSeries.coeff_mk]
    exact he (p + k) (by omega)
  have hproper : let tail : Fin (w + 1) → Fin (p + w + 1) :=
        strideWindow (by omega : p + (w + 1) ≤ p + w + 1)
      ∀ i j, AE.cell.window.proper (tail i) (tail j) ∈ centralOtherRaws S :=
    fun i j => receipt_proper_omits AE _ _
  have hreg := actual_ending_head_regular (q := c) (N := n + 1) (p := p) (w := w) hp hw
    AE.cell.window C.gauge hlower Aw hwin Dser xs as es hχ₀ hχv hlo hband hD hA hL hxs has hes
    hproper
  -- the product of the two own coframes through degree `w`
  have hown_prefix : ∀ j < p, C.coefficients j = PowerSeries.coeff j R := fun j hj => AE.cell.own_prefix j hj
  have hrowEq : ∀ k ≤ w, PowerSeries.coeff k (L * (Aw : PS)) = PowerSeries.coeff k T := by
    intro k hk
    have hkp : k < p := by omega
    have hpr := AE.cell.paired_product k hkp
    have h1 : PowerSeries.coeff k ((Aw : PS) * L) = PowerSeries.coeff k (R * L) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [endWholeGauge_coeff, hown_prefix ij.1 (by omega)]
    rw [mul_comm L, h1]
    exact hpr.trans (by rw [hT])
  -- the calibration
  refine ⟨μ, hμ, fun i j => ?_⟩
  have hreg' := (hreg i j).2
  -- positions
  have e1 : (strideWindow (by omega : c + p + (w + 1) ≤ n + 1)) i =
      strideWindow hw (strideWindow (by omega : p + (w + 1) ≤ p + w + 1) i) :=
    Fin.ext (by simp only [strideWindow]; omega)
  have e2 : (strideWindow (by omega : c + p + (w + 1) ≤ n + 1)) j =
      strideWindow hw (strideWindow (by omega : p + (w + 1) ≤ p + w + 1) j) :=
    Fin.ext (by simp only [strideWindow]; omega)
  have hQ : (C.normalized.submatrix (strideWindow (by omega : c + p + (w + 1) ≤ n + 1))
      (strideWindow (by omega : c + p + (w + 1) ≤ n + 1))) i j =
      normalizedInverse C.gauge C.negativeInverse
        (strideWindow hw (strideWindow (by omega : p + (w + 1) ≤ p + w + 1) i))
        (strideWindow hw (strideWindow (by omega : p + (w + 1) ≤ p + w + 1) j)) := by
    change C.normalized _ _ = _
    rw [e1, e2]; rfl
  -- the pieces of the model
  have hρ : ∀ j : Fin (w + 1),
      ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T) j =
        PowerSeries.coeff (w - j.val) T := by
    intro j
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (Fin.last w)]
    · simp only [Pi.single_eq_same, one_mul]
      change Shields.toeplitzLower (fun k => PowerSeries.coeff k T) (w + 1) (Fin.last w) j = _
      rw [Shields.toeplitzLower_apply, ite_eq_left (by simpa using Nat.le_of_lt_succ j.isLt)]
      simp
    · intro k _ hk
      simp [Pi.single_apply, hk]
    · simp
  have hbcoef : PowerSeries.coeff i.val ((↑Aw⁻¹ : PS) * as) = b₁ i := by
    rw [coeff_mul_windowSeries]
    have hmul : (powerSeriesToeplitz w (↑Aw⁻¹ : PS) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *
        (capSeriesGauge w Aw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) = 1 := by
      change powerSeriesToeplitz w (↑Aw⁻¹ : PS) * powerSeriesToeplitz w (Aw : PS) = 1
      rw [← map_mul, Units.inv_mul, map_one]
    change ((powerSeriesToeplitz w (↑Aw⁻¹ : PS)) *ᵥ
      ((capSeriesGauge w Aw : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ b₁)) i = b₁ i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hrowj : PowerSeries.coeff (w - j.val) (L * (Aw : PS)) =
      ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T) j := by
    rw [hρ j]
    exact hrowEq _ (Nat.sub_le _ _)
  have hTij := congrArg (fun M => M i j) hTerm
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply] at hTij
  have hVij : h8CommonGap w T i j =
      (Pi.single 0 1 : Fin (w + 1) → CohField) i *
        ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T) j := rfl
  have hb1i : b₁ i = (N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) i +
      μ * (Pi.single 0 1 : Fin (w + 1) → CohField) i := by
    rw [hb₁]; simp; rfl
  simp only [hcount, Nat.cast_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [hQ, hVij]
  refine lt_of_eq_of_lt (congrArg (centralInfinity (p + w)) ?_) hreg'
  rw [hbcoef, hrowj]
  have hT' : normalizedInverse (Units.map (powerSeriesToeplitz w).toMonoidHom Aw)
      (AE.cell.window.proper.submatrix
        (strideWindow (by omega : p + (w + 1) ≤ p + w + 1))
        (strideWindow (by omega : p + (w + 1) ≤ p + w + 1))) i j =
      N.zeroModel i j - (N.zeroModel *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) i *
        ((Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField) ᵥ* powerSeriesToeplitz w T) j := hTij
  rw [hT', hb1i]
  ring

end
end SkewRestorationBash
