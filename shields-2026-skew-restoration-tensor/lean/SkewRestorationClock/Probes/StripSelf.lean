/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/StripSelf.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CompCutsStrip
import SkewRestorationClock.Probes.CompDriver

/-!
# The self windows and the reading blocks from the strip restrictions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The self test likewise uses `z^v` or idempotence on these columns."

The compensated chain (`Operators.mate_blocks_upper_stationary_C`) takes, for each reading of each
board, the block identities `Operators.ReadingBlocks` of `eq:edge`: the edge `a → a + p` and the two
self windows (the edge at `s = 0`).  `edge_block_of_strip` gave the edge `a → a + p`.  Here the self
windows: the same cancellation with `f = u` (`s = 0`), the first column of the driver being zero,
then `readingBlocks_of_strip` (driver `z^v`, `v ≥ 1`) and `readingBlocks0_of_strip` (constant driver).
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- **The grid-row coefficient of the residual vanishes**, for a row `r = (j + c) p + e`, `0 < e < p`,
of any private band and a driver `z^s u` with vanishing first coefficient. -/
theorem grid_coefficient_zero_gen (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p M j c e s : ℕ} (hp : 0 < p) (H1 : StripRows P p M) (H2 : StripPeriodic P p M)
    (hMm : M * p ≤ m) (hi : j + c + 1 ≤ M) (he0 : 0 < e) (hep : e < p)
    (hF0 : coeff 0 ((X : K⟦X⟧) ^ s * u) = 0) :
    ext (mulMat m (drive P u s)) ((j + c) * p + e) (j * p) -
      ext (P * mulMat m ((X : K⟦X⟧) ^ s * u)) ((j + c) * p + e) (j * p) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = c * p + e := ⟨_, rfl⟩
  have hr : (j + c) * p + e = x + j * p := by rw [hx]; ring
  have hxnd : ¬ p ∣ x := by
    rw [hx]
    intro h
    exact Nat.not_dvd_of_pos_of_lt he0 hep ((Nat.dvd_add_right (dvd_mul_left p c)).1 h)
  have hxdiv : x / p = c := by
    rw [hx, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hep, Nat.zero_add]
  have hM1 : (j + c + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hM2 : (j + c + 1) * p = j * p + c * p + p := by ring
  have hxlt : x + j * p < M * p := by
    rw [hx]; omega
  have hrm : x + j * p < m + 1 := by omega
  have hjt : j * p ≤ m + 1 := by omega
  rw [hr, ext_mulMat, if_pos ⟨by omega, hrm⟩, Nat.add_sub_cancel,
    coeff_drive_eq P u s x (by omega), ext_mul]
  have hsum2 : ∑ q ∈ range (m + 1), ext P (x + j * p) q *
        ext (mulMat m ((X : K⟦X⟧) ^ s * u)) q (j * p) =
      ∑ q ∈ range (m + 1), ext P (x + j * p) q *
        (if j * p ≤ q then coeff (q - j * p) ((X : K⟦X⟧) ^ s * u) else 0) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ext_mulMat]
    have hq' : q < m + 1 := by simpa using hq
    simp [hq']
  rw [hsum2, sum_shift (fun q => ext P (x + j * p) q) (fun q => coeff q ((X : K⟦X⟧) ^ s * u))
    (j * p) hjt]
  have hsh : ∀ q, ext P (x + j * p) (j * p + q) * coeff q ((X : K⟦X⟧) ^ s * u) =
      ext P x q * coeff q ((X : K⟦X⟧) ^ s * u) := by
    intro q
    by_cases hq : q = 0
    · subst hq
      rw [hF0, mul_zero, mul_zero]
    · rw [Nat.add_comm (j * p) q, H2.shift x q hxnd (by omega) j hxlt]
  simp only [hsh]
  refine sub_eq_zero.2 ((Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_).symm)
  intro q _ hq
  have hq' : m + 1 - j * p ≤ q := by simpa using hq
  have hs : (c + 1) * p = c * p + p := by ring
  rw [H1 x q (by omega) hxnd (by rw [hxdiv]; omega), zero_mul]

/-- **The residual of the motion rows on the second window `a + s`, `s = σ p`**, from the strip rows
and their periodicity (`σ = 0` is the self window, `σ = 1` the edge). -/
theorem motionResidual_gen (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M i σ s : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (H1 : StripRows P p M)
    (H2 : StripPeriodic P p M) (hMm : M * p ≤ m) (hi : i + σ + 1 ≤ M) (hs : s = σ * p)
    (hF0 : coeff 0 ((X : K⟦X⟧) ^ s * u) = 0) :
    MotionResidual P (drive P u s) ((X : K⟦X⟧) ^ s * u) s (p - (w + 1)) (i * p + (w + 1)) := by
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
    have := grid_coefficient_zero_gen P u (p := p) (M := M) (j := j) (c := c + σ)
      (e := w + 1 + i') (s := s) hp H1 H2 hMm (by omega) (by omega) (by omega) hF0
    rw [show (j + c) * p + (w + 1) + s + i' = (j + (c + σ)) * p + (w + 1 + i') by
      rw [hs]; ring]
    rw [Nat.mul_comm p j, this, zero_mul]
  · have hdiv : t / p < i + 1 := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [Nat.mul_comm]; omega
    have h1 : (t / p + 1) * p ≤ (i + 1) * p := Nat.mul_le_mul_right p (by omega)
    have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    rw [H1 t k (by omega) hd (by omega), mul_zero]

/-- **`MotionRowsLocal` on the self window** (`s = 0`): the driver `u` has no constant term. -/
theorem motionRowsLocal_self_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (H1 : StripRows P p M) (H2 : StripPeriodic P p M)
    (hMm : M * p ≤ m) (hi : i + 1 ≤ M) (hu0 : coeff 0 u = 0) :
    MotionRowsLocal P u 0 (p - (w + 1)) (i * p + (w + 1)) := by
  have hip : (i + 1) * p = i * p + p := by ring
  have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  refine motionRowsLocal_of_rows P u ?_ ?_ ?_ (fun k hk => absurd hk (Nat.not_lt_zero _))
    (motionResidual_gen P u hp hw H1 H2 hMm (σ := 0) (by omega) (by simp)
      (by simpa using hu0))
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + 0 + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · omega

/-- **`CompCuts` for the self window** from the strip restrictions. -/
theorem compCuts_self_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 1 ≤ M)
    (H1 : StripRows P p M) (hK : StripColsPriv (P * mulMat m n) p w M) :
    CompCuts P n 0 (p - (w + 1)) (i * p + (w + 1)) := by
  have hip : (i + 1) * p = i * p + p := by ring
  have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  refine ⟨?_, ?_, ?_⟩
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + 0 + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro k l hal hlt hk
    obtain ⟨e, he⟩ : ∃ e, l = i * p + e := ⟨l - i * p, by omega⟩
    have hmod : l % p = e := by
      rw [he, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hdiv : l / p = i := by
      rw [he, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
    refine hK k l (by omega) (by omega) ?_
    rw [hdiv]; omega

/-- **`eq:edge` on a self window** (the edge at `s = 0`). -/
theorem edge_block_self_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 1 ≤ M)
    (H1 : StripRows P p M) (H2 : StripPeriodic P p M) (hK : StripColsPriv (P * mulMat m n) p w M)
    (hn : constantCoeff n ≠ 0) (hu0 : coeff 0 u = 0) :
    EdgeBlockEq P u 0 (p - (w + 1)) (i * p + (w + 1)) := by
  have hM1 : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hip : (i + 1) * p = i * p + p := by ring
  exact edge_block_of_comp P n u (compCuts_self_of_strip P n hp hw hm hi H1 hK) hn
    (fun k hk => absurd hk (Nat.not_lt_zero _)) (by omega)
    (motionRowsLocal_self_of_strip P u hp hw H1 H2 (by omega) hi hu0)

/-- **The reading blocks of a board for the driver `z^v`, `v ≥ 1`**, on the private windows
`I_i`, `I_{i+1}`: the edge and the two self windows. -/
theorem readingBlocks_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {v : ℕ}
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 2 ≤ M)
    (H1 : StripRows P p M) (H2 : StripPeriodic P p M) (hK : StripColsPriv (P * mulMat m n) p w M)
    (hrow0 : ∀ l, ext P 0 l = 0) (hn : constantCoeff n ≠ 0) (hv : 1 ≤ v) :
    ReadingBlocks P ((X : K⟦X⟧) ^ v) p (p - (w + 1)) (i * p + (w + 1)) := by
  have hv0 : coeff 0 ((X : K⟦X⟧) ^ v) = 0 := by
    rw [coeff_X_pow]; simp [show (0 : ℕ) ≠ v by omega]
  refine ⟨edge_block_of_strip P n _ hp hw hm hi H1 (StripPeriodicFrom.mono H2 hp) hK hrow0 hn,
    edge_block_self_of_strip P n _ hp hw hm (by omega) H1 H2 hK hn hv0, ?_⟩
  have e : i * p + (w + 1) + p = (i + 1) * p + (w + 1) := by ring
  rw [e]
  exact edge_block_self_of_strip P n _ hp hw hm hi H1 H2 hK hn hv0

/-- **The reading blocks of a board for the constant driver**, with the idempotence of the two
principal blocks (`P P = P`). -/
theorem readingBlocks0_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 2 ≤ M)
    (hPP : P * P = P) (H1 : StripRows P p M) (H2 : StripPeriodicFrom P p M p)
    (hK : StripColsPriv (P * mulMat m n) p w M)
    (hrow0 : ∀ l, ext P 0 l = 0) (hn : constantCoeff n ≠ 0) :
    ReadingBlocks0 P p (p - (w + 1)) (i * p + (w + 1)) := by
  have hM1 : (i + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hip : (i + 2) * p = i * p + p + p := by ring
  have hc : ∀ i', i' + 1 ≤ M →
      blk P (i' * p + (w + 1)) (i' * p + (w + 1)) (p - (w + 1)) *
        blk P (i' * p + (w + 1)) (i' * p + (w + 1)) (p - (w + 1)) =
        blk P (i' * p + (w + 1)) (i' * p + (w + 1)) (p - (w + 1)) := by
    intro i' hi'
    have hM' : (i' + 1) * p ≤ M * p := Nat.mul_le_mul_right p hi'
    have hip' : (i' + 1) * p = i' * p + p := by ring
    have cc := compCuts_self_of_strip P n hp hw hm hi' H1 hK
    exact blk_idem_comp P n hn hPP _ _ (by omega) cc.rows0 cc.cols
  refine ⟨?_, hc i (by omega), ?_⟩
  · exact edge_block_of_strip P n 1 hp hw hm hi H1 H2 hK hrow0 hn
  · have e : i * p + (w + 1) + p = (i + 1) * p + (w + 1) := by ring
    rw [e]
    exact hc (i + 1) (by omega)

end SkewRestorationClock.Operators
