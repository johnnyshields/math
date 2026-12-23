/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/EdgeLate.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.LayoutReading
import SkewRestorationClock.Probes.PrivateReturnFinal4
import SkewRestorationClock.Strip.BoardRows
import SkewRestorationClock.Grid.Gridded

/-!
# The edge at the end of a non-late large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Even on the first head a late right shift cannot affect a positive local
output row, since that native row sees no later input."

For a whole large interval `[a₀ p, (a₀ + l) p + w]` of a reading `P` against a trial `T`
(`CoveredBlock`), the edge from the last covered window `I_{a₀+l-1}` to the window `I_{a₀+l}` after the
interval has the rows of the second window outside the block.  If the nongrid rows of `P` and `T` agree
below `(a₀ + l + 1) p` (`hag`: the row agreement `Strip.ext_proj_row_agree` for the ratio gridded through
that degree, which holds when `(a₀ + l + 1) p ≤ t p`) and `(a₀ + l + 1) p ≤ M_t p`, then:

* `CoveredBlock.coefficient_late`, `CoveredBlock.residual_late`: the grid-row coefficient and
  `MotionResidual` at the pair `(i, i + 1)` with `i + 2 ≤ a₀ + l + 1`;
* `edge_of_packLate`: `EdgeBlockEq` at that pair, for the boundary pair `i + 1 = a₀ + l`;
* `hbdry_of_packLate`: the input `hbdry` of `readingBlocks_of_layout` for every large interval that
  carries a `CoveredPackLate`.

Intervals with `(a₀ + l + 1) p > t p` (maximum or late intervals) are not covered.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

namespace CoveredBlock

variable {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {S R : K⟦X⟧} {p a0 l w Mt : ℕ}

/-- The grid-row coefficient of the residual vanishes for rows up to the end of the window after the
interval. -/
theorem coefficient_late (hC : CoveredBlock P T S R p a0 l w Mt)
    (hag : ∀ x, ¬ p ∣ x → x < (a0 + l + 1) * p → ∀ q, 1 ≤ q → ext P x q = ext T x q)
    (hlateM : (a0 + l + 1) * p ≤ Mt * p) (hm1 : (a0 + l + 1) * p ≤ m + 1) {v j r' : ℕ} (hr : ¬ p ∣ r') (hrl : r' < (l + 1) * p)
    (hjr : j * p ≤ r') :
    ext (mulMat m (drive P ((X : K⟦X⟧) ^ v) p)) (a0 * p + r') (a0 * p + j * p) -
      ext (P * mulMat m ((X : K⟦X⟧) ^ p * (X : K⟦X⟧) ^ v)) (a0 * p + r') (a0 * p + j * p) = 0 := by
  have hp := hC.hp
  obtain ⟨x, hx⟩ : ∃ x, r' = x + j * p := ⟨r' - j * p, by omega⟩
  have hxnd : ¬ p ∣ x := fun h => hr (by rw [hx]; exact Nat.dvd_add h (dvd_mul_left p j))
  have e0 : (a0 + l + 1) * p = a0 * p + (l + 1) * p := by ring
  have hxl : x < (a0 + l + 1) * p := by omega
  have hrm : a0 * p + r' < m + 1 := by omega
  have hnd2 : ¬ p ∣ a0 * p + r' := fun h => hr ((Nat.dvd_add_right (dvd_mul_left p a0)).1 h)
  rw [ext_mulMat, if_pos ⟨by omega, hrm⟩, coeff_drive_monomial, ← pow_add, ext_mul_mulMat_monomial,
    show a0 * p + r' - (a0 * p + j * p) = x by omega, hag x hxnd hxl (p + v) (by omega),
    show a0 * p + j * p + (p + v) = a0 * p + (j * p + p + v) by ring,
    hag (a0 * p + r') hnd2 (by omega) (a0 * p + (j * p + p + v)) (by omega)]
  have s0 := hC.H2.shift r' (j * p + p + v) hr (by omega) a0 (by omega)
  rw [show a0 * p + r' = r' + a0 * p by ring,
    show a0 * p + (j * p + p + v) = (j * p + p + v) + a0 * p by ring, s0, hx,
    show j * p + p + v = (p + v) + j * p by ring]
  rw [hC.H2.shift x (p + v) hxnd (by omega) j (by omega)]
  exact sub_self _

/-- **`MotionResidual` on a window `I_i` with `I_{i+1}` inside the interval or the window after it**
(`a₀ ≤ i`, `i + 2 ≤ a₀ + l + 1`), for a non-late interval. -/
theorem residual_late (hC : CoveredBlock P T S R p a0 l w Mt)
    (hag : ∀ x, ¬ p ∣ x → x < (a0 + l + 1) * p → ∀ q, 1 ≤ q → ext P x q = ext T x q)
    (hlateM : (a0 + l + 1) * p ≤ Mt * p) (hm1 : (a0 + l + 1) * p ≤ m + 1) {i v : ℕ} (hai : a0 ≤ i) (hi2 : i + 2 ≤ a0 + l + 1)
    (hv : v < p - (w + 1)) :
    MotionResidual P (drive P ((X : K⟦X⟧) ^ v) p) ((X : K⟦X⟧) ^ p * (X : K⟦X⟧) ^ v) p
      (p - (w + 1)) (i * p + (w + 1)) := by
  have hp := hC.hp
  have hw := hC.hw
  obtain ⟨c, rfl⟩ : ∃ c, i = a0 + c := ⟨i - a0, by omega⟩
  intro i' k hi' hk
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' : t < (a0 + c) * p + (w + 1) := by simpa using ht
  have e1 : (a0 + c) * p = a0 * p + c * p := by ring
  have e2 : (c + 1) * p = c * p + p := by ring
  have hlc : (c + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
  have hlc2 : (c + 2) * p ≤ (l + 1) * p := Nat.mul_le_mul_right p (by omega)
  have e3 : (c + 2) * p = c * p + p + p := by ring
  by_cases htb : t < a0 * p
  · rw [hC.cutP1 t k htb (by omega), mul_zero]
  · obtain ⟨t', rfl⟩ : ∃ t', t = a0 * p + t' := ⟨t - a0 * p, by omega⟩
    by_cases hg : p ∣ t'
    · obtain ⟨j, rfl⟩ := hg
      have hjp : p * j = j * p := Nat.mul_comm p j
      have hjc : j ≤ c := by
        by_contra hcon
        have : (c + 1) * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
        omega
      have hjcp : j * p ≤ c * p := Nat.mul_le_mul_right p hjc
      have hr : (a0 + c) * p + (w + 1) + p + i' = a0 * p + ((c + 1) * p + (w + 1 + i')) := by ring
      have hnd : ¬ p ∣ (c + 1) * p + (w + 1 + i') := fun h =>
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
          ((Nat.dvd_add_right (dvd_mul_left p (c + 1))).1 h)
      have := hC.coefficient_late hag hlateM hm1 (v := v) (j := j) (r' := (c + 1) * p + (w + 1 + i'))
        hnd (by omega) (by omega)
      rw [hr, hjp, this, zero_mul]
    · have ht'' : t' < (c + 1) * p := by omega
      have hdiv : t' / p < c + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht'')
      have h5 : (t' / p + 1) * p ≤ (c + 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [hC.rows hg (by omega) (by omega), mul_zero]

end CoveredBlock

/-- One whole large interval of a reading with its trial data, and the row agreement of the reading
and the trial through the window after the interval. -/
def CoveredPackLate (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) (p a0 l w : ℕ) : Prop :=
  ∃ (T KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (S R R2 : K⟦X⟧) (Mt : ℕ),
    CoveredBlock P T S R p a0 l w Mt ∧ CoveredCols P KT n S R2 p a0 l w Mt ∧
      (∀ x, ¬ p ∣ x → x < (a0 + l + 1) * p → ∀ q, 1 ≤ q → ext P x q = ext T x q) ∧
      (a0 + l + 1) * p ≤ Mt * p

theorem CoveredPackLate.toPack {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n : K⟦X⟧}
    {p a0 l w : ℕ} (h : CoveredPackLate P n p a0 l w) : CoveredPack P n p a0 l w := by
  obtain ⟨T, KT, S, R, R2, Mt, hC, hK, -, -⟩ := h
  exact ⟨T, KT, S, R, R2, Mt, hC, hK⟩

/-- **The edge at the end of a non-late large interval.**  The boundary pair `i0 + 1 = a0 + l`. -/
theorem edge_of_packLate (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {v p w Mw i0 a0 l : ℕ}
    (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i0 + 2 ≤ Mw) (hM : Mw * p ≤ m)
    (hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0)
    (hpack : CoveredPackLate P n p a0 l w) (h1 : a0 ≤ i0) (h2 : i0 + 1 = a0 + l)
    (hv : v < p - (w + 1)) :
    EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)) := by
  have e1 : (i0 + 1) * p = i0 * p + p := by ring
  have e2 : (i0 + 2) * p = i0 * p + p + p := by ring
  have e3 : (i0 + 1 + 1) * p = i0 * p + p + p := by ring
  have hM2 : (i0 + 2) * p ≤ Mw * p := Nat.mul_le_mul_right p hi
  have r0 : ∀ i k, i < p - (w + 1) → i0 * p + (w + 1) + (p - (w + 1)) ≤ k →
      ext P (i0 * p + (w + 1) + i) k = 0 := fun i k hi' hk => hrows i0 (by omega) i k hi' (by omega)
  have r1 : ∀ i k, i < p - (w + 1) → i0 * p + (w + 1) + p + (p - (w + 1)) ≤ k →
      ext P (i0 * p + (w + 1) + p + i) k = 0 := by
    intro i k hi' hk
    have := hrows (i0 + 1) (by omega) i k hi' (by omega)
    rwa [show (i0 + 1) * p + (w + 1) + i = i0 * p + (w + 1) + p + i by ring] at this
  have hst := drive_start_of_rows P ((X : K⟦X⟧) ^ v) (s := p) hrowsp
  obtain ⟨T, KT, S, R, R2, Mt, hC, hK, hag, hlateM⟩ := hpack
  have cc : CompCuts P n p (p - (w + 1)) (i0 * p + (w + 1)) :=
    ⟨r0, r1, fun k j hj1 hj2 hk => hK.cols h1 (by omega) hj1 hj2 hk⟩
  exact edge_block_of_comp P n _ cc hn hst (by omega)
    (motionRowsLocal_of_rows P _ r0 r1 (by omega) hst
      (hC.residual_late hag hlateM (by have := hK.hmT; omega) h1 (by omega) hv))

/-- **`hbdry` of `readingBlocks_of_layout` for the non-late large intervals**: every large interval
carries a `CoveredPackLate`. -/
theorem hbdry_of_packLate (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    {v p w Mw i0 : ℕ} (large : ℕ → ℕ → Prop) (hp : 0 < p) (hw : w + 1 ≤ p) (hi : i0 + 2 ≤ Mw)
    (hM : Mw * p ≤ m) (hrows : ∀ j, j + 1 ≤ Mw → RowsOK P p w j)
    (hrowsp : ∀ d q, d < p → p ≤ q → ext P d q = 0) (hn : constantCoeff n ≠ 0)
    (hpack : ∀ a l, large a l → CoveredPackLate P n p a l w) (hv : v < p - (w + 1)) :
    ∀ a l, large a l → a ≤ i0 → i0 + 1 = a + l →
      EdgeBlockEq P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i0 * p + (w + 1)) :=
  fun a l hl h1 h2 => edge_of_packLate P n hp hw hi hM hrows hrowsp hn (hpack a l hl) h1 h2 hv


section Ratio

open SkewGluing SkewRestorationClock.Strip SkewRestorationClock.Grid

/-- **The row agreement `hag` of a reading and its trial from the ratio of their units.**  If
`U_H = R U_T` with `R` of constant term `1` gridded below `N ≤ m + 1`, the nongrid rows of
`projOp L_H` and `projOp L_T` below `N` agree (`Strip.ext_proj_row_agree`, with `l = ρ`, `R ≡ ρ(z^p)`
below `N`). -/
theorem hag_of_gridded {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT)
    (h0H : 0 ∉ CH) (h0T : 0 ∉ CT) (hlastH : Fin.last m ∉ IH) (hlastT : Fin.last m ∉ IT)
    {p N : ℕ} (hp : 0 < p) {R : LambdaField⟦X⟧}
    (hR : unitU m LH jtSeries = R * unitU m LT jtSeries) (hR0 : constantCoeff R = 1)
    (hg : GriddedBelow p N R) (hN : N ≤ m + 1) :
    ∀ x, ¬ p ∣ x → x < N → ∀ q, 1 ≤ q →
      Operators.ext (projOp m LH jtSeries) x q = Operators.ext (projOp m LT jtSeries) x q := by
  intro x hx hxN q hq
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp.ne').1 hg
  have hl0 : coeff 0 ρ = 1 := by
    have h := hρ 0 (by omega)
    rw [coeff_zero_eq_constantCoeff_apply, hR0, coeff_expand, if_pos (dvd_zero p)] at h
    rw [Nat.zero_div] at h
    exact h.symm
  have hstrip : ∀ n, n < N → coeff n (unitU m LH jtSeries) =
      coeff n (unitU m LT jtSeries * gridExpand p ρ) := by
    intro n hn
    rw [hR, gridExpand_eq_expand hp.ne', mul_comm, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have h1 : ij.2 ≤ n := by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega
    rw [hρ ij.2 (by omega)]
  by_cases hqm : q ≤ m
  · exact ext_proj_row_agree h0H h0T hH hT hlastH hlastT le_rfl hp hl0 hstrip hxN (by omega) hx hq hqm
  · rw [Operators.ext_of_ge_right _ (by omega) x, Operators.ext_of_ge_right _ (by omega) x]

end Ratio

end SkewRestorationClock.Operators
