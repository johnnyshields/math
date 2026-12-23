/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoveredResidual.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CoveredBlock

/-!
# The residual of the motion rows inside a large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Canceling `C` now gives `eq:edge`" for private windows inside a whole
large interval, from the formula `P_H = M_{1/R} P_{T_K} M_R` on the principal block and the strip
restrictions of the trial.

`CoveredBlock P T S R p a₀ l w Mt` collects the data of one whole large interval `[a₀ p, (a₀ + l) p + w]`
of the mate `P` against the trial `T`: the cuts of `P` and `T` at its ends, the block formula, the strip
rows and periodicity of `T`, the ratios `S = R⁻¹`, `R` gridded below `l p` with `S R = 1`, and the
agreement of the nongrid rows of `P` and `T` below `l p` (`ext_proj_row_agree`).
`motionResidual_covered` is `MotionResidual` on a window `I_i` with `I_{i+1}` also inside the interval.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ}

structure CoveredBlock (P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (S R : K⟦X⟧)
    (p a0 l w Mt : ℕ) : Prop where
  hp : 0 < p
  hw : w + 1 ≤ p
  hbs : a0 * p + (l * p + w + 1) ≤ m + 1
  hproj : blk P (a0 * p) (a0 * p) (l * p + w + 1) =
    mulMat (l * p + w) S * blk T (a0 * p) (a0 * p) (l * p + w + 1) * mulMat (l * p + w) R
  cutP1 : ∀ k j, k < a0 * p → a0 * p ≤ j → ext P k j = 0
  cutP2 : ∀ k j, k < a0 * p + (l * p + w) + 1 → a0 * p + (l * p + w) + 1 ≤ j → ext P k j = 0
  cutT2 : ∀ k j, k < a0 * p + (l * p + w) + 1 → a0 * p + (l * p + w) + 1 ≤ j → ext T k j = 0
  H1 : StripRows T p Mt
  H2 : StripPeriodicFrom T p Mt p
  hTM : a0 * p + (l * p + w) < Mt * p
  hSR : S * R = 1
  gS : ∀ d, d < l * p → ¬ p ∣ d → coeff d S = 0
  gR : ∀ d, d < l * p → ¬ p ∣ d → coeff d R = 0
  ag : ∀ x, ¬ p ∣ x → x < l * p → ∀ q, 1 ≤ q → ext P x q = ext T x q

/-- The coarse convolution of two gridded inverse series. -/
theorem conv_of_inv {p : ℕ} (hp : 0 < p) {S R : K⟦X⟧} (hSR : S * R = 1) {D : ℕ}
    (gS : ∀ d, d < D → ¬ p ∣ d → coeff d S = 0) (gR : ∀ d, d < D → ¬ p ∣ d → coeff d R = 0)
    {γ : ℕ} (hγ : γ * p < D) :
    ∑ α ∈ range (γ + 1), coeff (α * p) S * coeff ((γ - α) * p) R = if γ = 0 then 1 else 0 := by
  have h1 : coeff (γ * p) (S * R) = if γ = 0 then 1 else 0 := by
    rw [hSR, coeff_one]
    by_cases h : γ = 0
    · simp [h]
    · simp [h, Nat.mul_eq_zero, hp.ne']
  rw [← h1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  have h2 := sum_grid_left hp (γ * p) (fun d => coeff d R) (fun k => coeff k S)
    (fun d hd hnd => gR d (by omega) hnd)
  rw [show ∑ k ∈ range (γ * p + 1), coeff k S * coeff (γ * p - k) R =
      ∑ k ∈ range (γ * p + 1), coeff (γ * p - k) R * coeff k S from
    Finset.sum_congr rfl fun k _ => mul_comm _ _, h2]
  rw [Nat.mul_div_cancel _ hp, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α ≤ γ := by simpa [Nat.lt_succ_iff] using hα
  simp only [Nat.add_sub_cancel]
  rw [show γ - (γ - α) = α by omega, Nat.sub_mul, mul_comm]

theorem coeff_drive_monomial (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (v p x : ℕ) :
    coeff x (drive P ((X : K⟦X⟧) ^ v) p) = ext P x (p + v) := by
  by_cases hx : x < m + 1
  · rw [coeff_drive_eq P _ p x hx, ← pow_add]
    simp only [coeff_X_pow]
    by_cases hq : p + v < m + 1
    · rw [Finset.sum_eq_single (p + v)]
      · simp
      · intro q _ hne
        rw [if_neg (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hq) h
    · rw [ext_of_ge_right _ (by omega) _]
      exact Finset.sum_eq_zero fun q hq => by
        rw [if_neg (by have := Finset.mem_range.1 hq; omega), mul_zero]
  · unfold drive
    rw [coeff_ofVec_of_not_lt _ hx, ext_of_ge_left _ (by omega) _]

theorem ext_mul_mulMat_monomial (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (r t e : ℕ) :
    ext (P * mulMat m ((X : K⟦X⟧) ^ e)) r t = ext P r (t + e) := by
  rw [ext_mul_mulMat_eq]
  simp only [coeff_X_pow]
  by_cases he : e < m + 1
  · rw [Finset.sum_eq_single e]
    · simp
    · intro q _ hne
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 he) h
  · rw [ext_of_ge_right _ (by omega) _]
    exact Finset.sum_eq_zero fun q hq => by
      rw [if_neg (by have := Finset.mem_range.1 hq; omega), mul_zero]

namespace CoveredBlock

variable {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {S R : K⟦X⟧} {p a0 l w Mt : ℕ}

/-- The mate's block entry is the trial's entry. -/
theorem base (hC : CoveredBlock P T S R p a0 l w Mt) {x y : ℕ} (hx : ¬ p ∣ x) (hxl : x < l * p)
    (hy : p ≤ y) (hys : y ≤ l * p + w) : ext P (a0 * p + x) (a0 * p + y) = ext T x y := by
  have hp := hC.hp
  have hw := hC.hw
  refine mate_block_base P T (S := S) (R := R) hp hC.hbs hC.hproj hC.cutT2 hC.H1 hC.H2 hC.hTM
    (fun d hd hnd => hC.gS d (by omega) hnd) (fun h hh hnd => hC.gR h (by omega) hnd) ?_ hx
    (by omega) hy hys
  intro γ hγ
  refine conv_of_inv hp hC.hSR hC.gS hC.gR (D := l * p) ?_
  have := (Nat.le_div_iff_mul_le hp).1 hγ
  omega

/-- The nongrid rows of the mate's block vanish beyond their band. -/
theorem rows (hC : CoveredBlock P T S R p a0 l w Mt) {t' : ℕ} (ht : ¬ p ∣ t') (htl : t' < l * p)
    {k : ℕ} (hk : a0 * p + (t' / p + 1) * p ≤ k) : ext P (a0 * p + t') k = 0 := by
  have hp := hC.hp
  have hw := hC.hw
  have hT := hC.hTM
  by_cases hks : k ≤ a0 * p + (l * p + w)
  · obtain ⟨y, rfl⟩ : ∃ y, k = a0 * p + y := ⟨k - a0 * p, by omega⟩
    have h1 : p ≤ (t' / p + 1) * p := by nlinarith [Nat.zero_le (t' / p)]
    rw [hC.base ht htl (by omega) (by omega)]
    exact hC.H1 t' y (by omega) ht (by omega)
  · exact hC.cutP2 _ _ (by omega) (by omega)

/-- The grid-row coefficient of the residual vanishes inside the interval. -/
theorem coefficient (hC : CoveredBlock P T S R p a0 l w Mt) {v j r' : ℕ} (hr : ¬ p ∣ r')
    (hrl : r' < l * p) (hjr : j * p ≤ r') (hY : j * p + p + v ≤ l * p + w) :
    ext (mulMat m (drive P ((X : K⟦X⟧) ^ v) p)) (a0 * p + r') (a0 * p + j * p) -
      ext (P * mulMat m ((X : K⟦X⟧) ^ p * (X : K⟦X⟧) ^ v)) (a0 * p + r') (a0 * p + j * p) = 0 := by
  have hp := hC.hp
  have hw := hC.hw
  obtain ⟨x, hx⟩ : ∃ x, r' = x + j * p := ⟨r' - j * p, by omega⟩
  have hxnd : ¬ p ∣ x := fun h => hr (by rw [hx]; exact Nat.dvd_add h (dvd_mul_left p j))
  have hxl : x < l * p := by omega
  have hrm : a0 * p + r' < m + 1 := by have := hC.hbs; omega
  rw [ext_mulMat, if_pos ⟨by omega, hrm⟩, coeff_drive_monomial, ← pow_add, ext_mul_mulMat_monomial,
    show a0 * p + r' - (a0 * p + j * p) = x by omega, hC.ag x hxnd hxl (p + v) (by omega),
    show a0 * p + j * p + (p + v) = a0 * p + (j * p + p + v) by ring,
    hC.base hr hrl (by omega) hY, hx, show j * p + p + v = (p + v) + j * p by ring]
  rw [hC.H2.shift x (p + v) hxnd (by omega) j (by have := hC.hTM; omega)]
  exact sub_self _

/-- **`MotionResidual` on a window `I_i` with `I_{i+1}` also inside the interval** (`a₀ ≤ i`,
`i + 2 ≤ a₀ + l`). -/
theorem residual (hC : CoveredBlock P T S R p a0 l w Mt) {i v : ℕ} (hai : a0 ≤ i)
    (hi2 : i + 2 ≤ a0 + l) (hv : v < p - (w + 1)) :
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
  have hlc : (c + 2) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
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
      have := hC.coefficient (v := v) (j := j) (r' := (c + 1) * p + (w + 1 + i')) hnd
        (by omega) (by omega) (by omega)
      rw [hr, hjp, this, zero_mul]
    · have ht'' : t' < (c + 1) * p := by omega
      have hdiv : t' / p < c + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht'')
      have h5 : (t' / p + 1) * p ≤ (c + 1) * p := Nat.mul_le_mul_right p (by omega)
      rw [hC.rows hg (by omega) (by omega), mul_zero]

end CoveredBlock

/-- The data of one whole large interval for the compensated columns `K = P M_n`: the block formula
`K_H = M_S K_T M_{R_2}` with the ratios gridded and the private-column bound of the trial's `K`. -/
structure CoveredCols (P KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n S R2 : K⟦X⟧)
    (p a0 l w Mt : ℕ) : Prop where
  hp : 0 < p
  hw : w + 1 ≤ p
  hbs : a0 * p + (l * p + w + 1) ≤ m + 1
  hprojK : blk (P * mulMat m n) (a0 * p) (a0 * p) (l * p + w + 1) =
    mulMat (l * p + w) S * blk KT (a0 * p) (a0 * p) (l * p + w + 1) * mulMat (l * p + w) R2
  hKT : StripColsPriv KT p w Mt
  hmT : m = Mt * p + w
  hMtp : 0 < Mt * p
  cutK1 : ∀ k j, k < a0 * p → a0 * p ≤ j → ext (P * mulMat m n) k j = 0
  gR2 : ∀ d, d < l * p + w + 1 → ¬ p ∣ d → coeff d R2 = 0

namespace CoveredCols

variable {P KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {n S R2 : K⟦X⟧} {p a0 l w Mt : ℕ}

/-- **The compensated columns of a covered private window vanish before its start**: the head rows of
the window included. -/
theorem cols (hK : CoveredCols P KT n S R2 p a0 l w Mt) {i : ℕ} (hai : a0 ≤ i) (hil : i < a0 + l)
    {k j : ℕ} (hj1 : i * p + (w + 1) ≤ j) (hj2 : j < i * p + (w + 1) + (p - (w + 1)))
    (hk : k < i * p + (w + 1)) : ext (P * mulMat m n) k j = 0 := by
  have hp := hK.hp
  have hw := hK.hw
  have hmul : a0 * p ≤ i * p := Nat.mul_le_mul_right p hai
  by_cases hkb : k < a0 * p
  · exact hK.cutK1 k j hkb (by omega)
  obtain ⟨c, rfl⟩ : ∃ c, i = a0 + c := ⟨i - a0, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, k = a0 * p + x := ⟨k - a0 * p, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, j = a0 * p + y := ⟨j - a0 * p, by omega⟩
  have e1 : (a0 + c) * p = a0 * p + c * p := by ring
  have hcl : (c + 1) * p ≤ l * p := Nat.mul_le_mul_right p (by omega)
  have e2 : (c + 1) * p = c * p + p := by ring
  have hys : y ≤ l * p + w := by omega
  have hbs := hK.hbs
  rw [← ext_blk _ hbs (by omega : x ≤ l * p + w) hys, hK.hprojK, ext_mul_mulMat_eq]
  obtain ⟨e, he⟩ : ∃ e, y = c * p + e := ⟨y - c * p, by omega⟩
  have hew : w + 1 ≤ e := by omega
  have hep : e < p := by omega
  rw [sum_grid_right hp (l * p + w + 1) (l * p + w - y) (by omega) _ (fun h => coeff h R2)
    (fun h hh hnd => hK.gR2 h (by omega) hnd) ?_]
  swap
  · intro h hh
    exact ext_of_ge_right _ (by omega) _
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hβ' : β ≤ (l * p + w - y) / p := by simpa [Nat.lt_succ_iff] using hβ
  have hβp : β * p ≤ l * p + w - y := (Nat.le_div_iff_mul_le hp).1 hβ'
  rw [ext_mulMat_mul_eq S _ (by omega : x ≤ l * p + w), Finset.sum_eq_zero, zero_mul]
  intro k' hk'
  have hk'x : k' ≤ x := by simpa [Nat.lt_succ_iff] using hk'
  rw [ext_blk _ hbs (by omega : k' ≤ l * p + w) (by omega : y + β * p ≤ l * p + w)]
  have hmod : (a0 * p + (y + β * p)) % p = e := by
    have : a0 * p + (y + β * p) = e + (a0 + c + β) * p := by
      rw [he]; ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hep]
  have hdiv : (a0 * p + (y + β * p)) / p = a0 + c + β := by
    have : a0 * p + (y + β * p) = e + (a0 + c + β) * p := by
      rw [he]; ring
    rw [this, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hep, Nat.zero_add]
  have h1 : (a0 + c + β) * p = a0 * p + c * p + β * p := by ring
  rw [hK.hKT (a0 * p + k') (a0 * p + (y + β * p)) (by have := hK.hMtp; have := hK.hmT; omega)
    (by rw [hmod]; omega) (by rw [hdiv]; omega), mul_zero]

end CoveredCols

end SkewRestorationClock.Operators
