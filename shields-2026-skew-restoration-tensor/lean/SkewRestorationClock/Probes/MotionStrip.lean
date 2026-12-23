/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/MotionStrip.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.MotionResidual
import SkewRestorationClock.Grid.PrivateBands

/-!
# `MotionRowsLocal` from the strip rows and their band periodicity

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "Both `f` and `g` start at or after `p`. ... Canceling `C` now gives
`eq:edge`."  The cancellation needs the rows of the motion on the second private window `I_{i+1}`
to vanish on the columns from the end of `I_i` (`Operators.MotionRowsLocal`).  With `f = z^p u`,
`g = P f`, the nonzero entries of the residual `Operators.MotionResidual` come from the rows `t < a`
before the first window, and:

* a nongrid row `t` of `P` (`p ∤ t`) has no entry beyond its band (`StripRows`, the row bound of
  `lem:strip`, `Grid.StripBounds.rowP`), so `P[t, k] = 0` for `k` from the end of `I_i`;
* a grid row `t = j p` has the coefficient `(M_g - P M_f)[r, t] = Σ_q u_q (P[r - t, p + q] - P[r, t + p + q])`
  of the row `r` of `I_{i+1}`, and the nongrid row `r - t` and `r` of `P` agree after the grid shift
  (`StripPeriodic`, the band periodicity of the nongrid rows: "the private squares repeat on the strip
  with the same exterior gauges").

`motionResidual_of_strip` proves the residual from these two hypotheses; `motionRowsLocal_of_strip`
adds the start of `g` (from the rows and the vanishing first row) and gives `MotionRowsLocal`.
`StripPeriodic` is not a field of `Grid.StripBounds`; it is the part of "every nongrid row of `P`
agrees with the corresponding strip row" that the Lean structure leaves out.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- The row bound of `lem:strip`: a nongrid row `k < M p` of `P` has no entry in a later band. -/
def StripRows (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p M : ℕ) : Prop :=
  ∀ k l, k < M * p → ¬ p ∣ k → (k / p + 1) * p ≤ l → ext P k l = 0

/-- Band periodicity of the nongrid rows of `P` below `M p` for the columns `y ≥ y0`: the entry in row
`x + p`, column `y + p` is the entry in row `x`, column `y`. -/
def StripPeriodicFrom (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p M y0 : ℕ) : Prop :=
  ∀ x y, x + p < M * p → ¬ p ∣ x → y0 ≤ y → ext P (x + p) (y + p) = ext P x y

/-- Band periodicity for all columns `y ≥ 1` (column `0` is not a column of the board). -/
abbrev StripPeriodic (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p M : ℕ) : Prop :=
  StripPeriodicFrom P p M 1

/-- The band shift iterated `j` times. -/
theorem StripPeriodicFrom.shift {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M y0 : ℕ}
    (H : StripPeriodicFrom P p M y0) (x y : ℕ) (hx : ¬ p ∣ x) (hy : y0 ≤ y) :
    ∀ j, x + j * p < M * p → ext P (x + j * p) (y + j * p) = ext P x y := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hlt
    have hnd : ¬ p ∣ x + j * p := fun h => hx ((Nat.dvd_add_left (dvd_mul_left p j)).1 h)
    have e1 : x + (j + 1) * p = (x + j * p) + p := by ring
    have e2 : y + (j + 1) * p = (y + j * p) + p := by ring
    rw [e1, e2, H _ _ (by rw [← e1]; exact hlt) hnd (by omega)]
    exact ih (by rw [e1] at hlt; omega)

theorem StripPeriodic.shift {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M : ℕ}
    (H : StripPeriodic P p M) (x y : ℕ) (hx : ¬ p ∣ x) (hy : 1 ≤ y) :
    ∀ j, x + j * p < M * p → ext P (x + j * p) (y + j * p) = ext P x y :=
  StripPeriodicFrom.shift H x y hx hy

theorem StripPeriodicFrom.mono {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M y0 y1 : ℕ}
    (H : StripPeriodicFrom P p M y0) (h : y0 ≤ y1) : StripPeriodicFrom P p M y1 :=
  fun x y hx hnd hy => H x y hx hnd (le_trans h hy)

/-- The coefficients of `P f` as row sums of `P`. -/
theorem coeff_drive_eq (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) (s j : ℕ)
    (hj : j < m + 1) :
    coeff j (drive P u s) = ∑ q ∈ range (m + 1), ext P j q * coeff q ((X : K⟦X⟧) ^ s * u) := by
  unfold drive
  rw [coeff_ofVec_of_lt _ hj]
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
  rw [← Fin.sum_univ_eq_sum_range (fun q => ext P j q * coeff q ((X : K⟦X⟧) ^ s * u)) (m + 1)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show ext P j (q : ℕ) = P ⟨j, hj⟩ q from by
    rw [ext]; simp [hj, q.2]]

/-- A row sum against a shifted series. -/
theorem sum_shift (A F : ℕ → K) (t : ℕ) (ht : t ≤ m + 1) :
    ∑ q ∈ range (m + 1), A q * (if t ≤ q then F (q - t) else 0) =
      ∑ q ∈ range (m + 1 - t), A (t + q) * F q := by
  rw [← Finset.sum_range_add_sum_Ico _ ht]
  have h0 : ∑ q ∈ range t, A q * (if t ≤ q then F (q - t) else 0) = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have : ¬ t ≤ q := by simpa using hq
    simp [this]
  rw [h0, zero_add, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [show t ≤ t + q by omega]

/-- **The grid-row coefficient of the residual vanishes.**  For a row `r = (j + c) p + (w + 1) + p + i'`
of the second window and the grid column `t = j p`, the coefficient `(M_g - P M_f)[r, t]`, `f = z^p u`,
`g = P f`, vanishes: the nongrid row `r - t` of `P` and the row `r` agree after the shift by `j` bands. -/
theorem grid_coefficient_zero (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M j c i' : ℕ} (hp : 0 < p) (H1 : StripRows P p M) (H2 : StripPeriodicFrom P p M p)
    (hMm : M * p ≤ m) (hi : j + c + 2 ≤ M) (hi' : w + 1 + i' < p) :
    ext (mulMat m (drive P u p)) ((j + c) * p + (w + 1) + p + i') (j * p) -
      ext (P * mulMat m ((X : K⟦X⟧) ^ p * u)) ((j + c) * p + (w + 1) + p + i') (j * p) = 0 := by
  obtain ⟨e, he⟩ : ∃ e, e = w + 1 + i' := ⟨_, rfl⟩
  have he0 : 0 < e := by omega
  have hep : e < p := by omega
  obtain ⟨x, hx⟩ : ∃ x, x = (c + 1) * p + e := ⟨_, rfl⟩
  have hr : (j + c) * p + (w + 1) + p + i' = x + j * p := by rw [hx]; subst he; ring
  have hxnd : ¬ p ∣ x := by
    rw [hx]
    intro h
    exact Nat.not_dvd_of_pos_of_lt he0 hep ((Nat.dvd_add_right (dvd_mul_left p (c + 1))).1 h)
  have hxdiv : x / p = c + 1 := by
    rw [hx, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hep, Nat.zero_add]
  -- size bookkeeping with the products as atoms
  have hM1 : (j + c + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hM2 : (j + c + 2) * p = j * p + (c + 1) * p + p := by ring
  have hxlt : x + j * p < M * p := by
    rw [hx]; omega
  have hrm : x + j * p < m + 1 := by omega
  have hjt : j * p ≤ m + 1 := by omega
  rw [hr, ext_mulMat, if_pos ⟨by omega, hrm⟩, Nat.add_sub_cancel,
    coeff_drive_eq P u p x (by omega), ext_mul]
  have hsum2 : ∑ q ∈ range (m + 1), ext P (x + j * p) q * ext (mulMat m ((X : K⟦X⟧) ^ p * u)) q (j * p) =
      ∑ q ∈ range (m + 1), ext P (x + j * p) q *
        (if j * p ≤ q then coeff (q - j * p) ((X : K⟦X⟧) ^ p * u) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ext_mulMat]
    have hq' : q < m + 1 := by simpa using hq
    simp [hq']
  rw [hsum2, sum_shift (fun q => ext P (x + j * p) q) (fun q => coeff q ((X : K⟦X⟧) ^ p * u)) (j * p) hjt]
  have hsh : ∀ q, ext P (x + j * p) (j * p + q) * coeff q ((X : K⟦X⟧) ^ p * u) =
      ext P x q * coeff q ((X : K⟦X⟧) ^ p * u) := by
    intro q
    by_cases hq : q < p
    · rw [coeff_X_pow_mul']
      simp [show ¬ p ≤ q by omega]
    · rw [Nat.add_comm (j * p) q, H2.shift x q hxnd (by omega) j hxlt]
  simp only [hsh]
  refine sub_eq_zero.2 ((Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_).symm)
  intro q _ hq
  have hq' : m + 1 - j * p ≤ q := by simpa using hq
  have hs : (c + 1 + 1) * p = (c + 1) * p + p := by ring
  rw [H1 x q (by omega) hxnd (by rw [hxdiv]; omega), zero_mul]

/-- A nongrid row `b p + e` (`0 < e < p`) below `M p` has no entry from the next band on. -/
theorem StripRows.band_zero {P : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {p M : ℕ}
    (H : StripRows P p M) (hp : 0 < p) {b e l : ℕ} (he0 : 0 < e) (hep : e < p) (hb : b + 1 ≤ M)
    (hl : (b + 1) * p ≤ l) : ext P (b * p + e) l = 0 := by
  have hnd : ¬ p ∣ b * p + e := fun h =>
    Nat.not_dvd_of_pos_of_lt he0 hep ((Nat.dvd_add_right (dvd_mul_left p b)).1 h)
  have hdiv : (b * p + e) / p = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hep, Nat.zero_add]
  have hlt : b * p + e < M * p := by
    have : (b + 1) * p ≤ M * p := Nat.mul_le_mul_right p hb
    have e1 : (b + 1) * p = b * p + p := by ring
    omega
  exact H _ l hlt hnd (by rw [hdiv]; exact hl)

/-- **The residual from the strip rows and their band periodicity.** -/
theorem motionResidual_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (H1 : StripRows P p M)
    (H2 : StripPeriodicFrom P p M p)
    (hMm : M * p ≤ m) (hi : i + 2 ≤ M) :
    MotionResidual P (drive P u p) ((X : K⟦X⟧) ^ p * u) p (p - (w + 1)) (i * p + (w + 1)) := by
  intro i' k hi' hk
  refine Finset.sum_eq_zero fun t ht => ?_
  have ht' : t < i * p + (w + 1) := by simpa using ht
  have hip : (i + 1) * p = i * p + p := by ring
  by_cases hd : p ∣ t
  · obtain ⟨j, rfl⟩ := hd
    have hj : j < i + 1 := by
      refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
      rw [Nat.mul_comm p j, Nat.mul_comm p (i + 1)]
      have hjp : p * j = j * p := Nat.mul_comm p j
      omega
    obtain ⟨c, rfl⟩ : ∃ c, i = j + c := ⟨i - j, by omega⟩
    have := grid_coefficient_zero P u (w := w) (M := M) (j := j) (c := c) (i' := i') hp H1 H2 hMm
      (by omega) (by omega)
    rw [Nat.mul_comm p j, this, zero_mul]
  · have hdiv : t / p < i + 1 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [Nat.mul_comm]; omega
    have h1 : (t / p + 1) * p ≤ (i + 1) * p := Nat.mul_le_mul_right p (by omega)
    have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [H1 t k (by omega) hd (by omega), mul_zero]

/-- **The start of `P f` at `p`** from the strip rows and the vanishing first row. -/
theorem drive_start (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧) {p M : ℕ} (hp : 0 < p)
    (H1 : StripRows P p M) (hM : 1 ≤ M) (hrow0 : ∀ l, ext P 0 l = 0) :
    ∀ j, j < p → coeff j (drive P u p) = 0 := by
  intro j hj
  by_cases hjm : j < m + 1
  · rw [coeff_drive_eq P u p j hjm]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q < p
    · rw [coeff_X_pow_mul']
      simp [show ¬ p ≤ q by omega]
    · by_cases hj0 : j = 0
      · subst hj0; rw [hrow0, zero_mul]
      · have hnd : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) hj
        have hdiv : j / p = 0 := Nat.div_eq_of_lt hj
        have : p ≤ M * p := Nat.le_mul_of_pos_left p hM
        rw [H1 j q (by omega) hnd (by rw [hdiv]; omega), zero_mul]
  · unfold drive
    rw [coeff_ofVec_of_not_lt _ hjm]

/-- **`MotionRowsLocal` from the strip rows and their band periodicity** (the cancellation of `C` in
`lem:private-return`): the rows of `motionExpr P u p` on the second private window `I_{i + 1}`
vanish on the columns from the end of `I_i`. -/
theorem motionRowsLocal_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (H1 : StripRows P p M)
    (H2 : StripPeriodicFrom P p M p)
    (hMm : M * p ≤ m) (hi : i + 2 ≤ M) (hrow0 : ∀ l, ext P 0 l = 0) :
    MotionRowsLocal P u p (p - (w + 1)) (i * p + (w + 1)) := by
  have hip : (i + 1) * p = i * p + p := by ring
  have hip2 : (i + 2) * p = i * p + p + p := by ring
  have hip3 : (i + 1 + 1) * p = i * p + p + p := by ring
  refine motionRowsLocal_of_rows P u ?_ ?_ ?_ (drive_start P u hp H1 (by omega) hrow0)
    (motionResidual_of_strip P u hp hw H1 H2 hMm hi)
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + p + i' = (i + 1) * p + (w + 1 + i') by rw [hip]; ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · have : (i + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
    omega

/-- The hypotheses are consistent: the zero matrix satisfies them. -/
theorem strip_hypotheses_zero (p M : ℕ) :
    StripRows (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) p M ∧
      StripPeriodic (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) p M ∧
      ∀ l, ext (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) 0 l = 0 := by
  have h0 : ∀ i j : ℕ, ext (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) K) i j = 0 := by
    intro i j; unfold ext; split_ifs <;> simp
  exact ⟨fun k l _ _ _ => h0 k l, fun x y _ _ _ => by rw [h0, h0], fun l => h0 0 l⟩

/-- **`MotionRowsLocal` from `Grid.StripBounds` and the band periodicity** of the nongrid rows. -/
theorem motionRowsLocal_of_stripBounds (P Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hS : SkewRestorationClock.Grid.StripBounds P Kmat p w M)
    (H2 : StripPeriodicFrom P p M p) (hMm : M * p ≤ m) (hi : i + 2 ≤ M)
    (hrow0 : ∀ l, ext P 0 l = 0) :
    MotionRowsLocal P u p (p - (w + 1)) (i * p + (w + 1)) :=
  motionRowsLocal_of_strip P u hp hw hS.rowP H2 hMm hi hrow0

end SkewRestorationClock.Operators
