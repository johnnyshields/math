/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/StripTransport.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.CompCutsStrip
import SkewRestorationClock.Strip.Bounds

/-!
# The first row, the turned reading, and the transport from the trial to the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "On each whole large interval ... `P_H = M_{1/R} P_{T_K} M_R`,
`𝒦_H = M_{1/R} 𝒦_{T_K} M_{1/R'}`" with the ratios gridded.

* `projOp_row_zero`: row `0` of `P = M_{1/U} L M_{H U}` vanishes when `0 ∉ C` for the padded inverse
  (the hypothesis `H0` of `motionRowsLocal_of_strip`).
* `stripColsPriv_of_antiT`: the private-column bound of `𝒦` from the row bound of its half-turn;
  the reflection is `Operators.antiT_kOp` and `Strip.ext_antiT`, no hypothesis.
* `stripRows_transport`, `stripPeriodic_transport`, `stripRow0_transport`: a left multiplication by
  a gridded lower triangular Toeplitz matrix and a right multiplication by any lower triangular
  Toeplitz matrix keep the strip rows, the band periodicity and the vanishing first row.
  `stripColsPriv_transport`: the same for `StripColsPriv` with both multipliers gridded.
  So the hypotheses may be placed on the trial.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-! ### The first row -/

theorem ext_mul_row_zero (X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (h : ∀ k, ext X 0 k = 0)
    (l : ℕ) : ext (X * Y) 0 l = 0 := by
  rw [ext_mul]
  exact Finset.sum_eq_zero fun k _ => by rw [h k, zero_mul]

theorem ext_mulMat_mul_row_zero (g : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (h : ∀ k, ext L 0 k = 0) (k : ℕ) : ext (mulMat m g * L) 0 k = 0 := by
  rw [ext_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [ext_mulMat]
  split_ifs with hj
  · have : j = 0 := by omega
    subst this
    rw [h k, mul_zero]
  · rw [zero_mul]

/-- Row `0` of `P = M_{1/U} L M_{H U}` vanishes when row `0` of `L` does. -/
theorem projOpOf_row_zero (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U : K⟦X⟧)
    (h : ∀ k, ext L 0 k = 0) (l : ℕ) : ext (projOpOf L H U) 0 l = 0 :=
  ext_mul_row_zero _ _ (ext_mulMat_mul_row_zero _ _ h) l

/-- **`H0`**: row `0` of `P` vanishes for a padded inverse with `0 ∉ C`. -/
theorem projOp_row_zero {C I : Finset (Fin (m + 1))} {H : K⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} (hL : IsPaddedInverse (mulMat m H) L C I)
    (h0 : 0 ∉ C) (l : ℕ) : ext (projOp m L H) 0 l = 0 :=
  projOpOf_row_zero L H _ (fun k => by
    by_cases hk : k < m + 1
    · rw [show ext L 0 k = L 0 ⟨k, hk⟩ from by simp [ext, hk]]
      exact hL.row_eq_zero 0 h0 _
    · exact ext_of_ge_right _ (by omega) _) l

/-! ### Row and column sums of Toeplitz products -/

/-- The entry of a left Toeplitz product as a row sum. -/
theorem ext_mulMat_mul_eq (S : K⟦X⟧) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {z : ℕ}
    (hz : z ≤ m) (y : ℕ) :
    ext (mulMat m S * X) z y = ∑ k ∈ range (z + 1), coeff (z - k) S * ext X k y := by
  rw [ext_mul]
  have hsub : range (z + 1) ⊆ range (m + 1) := Finset.range_subset_range.2 (by omega)
  rw [← Finset.sum_subset hsub (f := fun k => ext (mulMat m S) z k * ext X k y)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ z := by simpa [Nat.lt_succ_iff] using hk
    rw [ext_mulMat, if_pos ⟨hk', by omega⟩]
  · intro k _ hk
    have : ¬ k ≤ z := by simpa [Nat.lt_succ_iff] using hk
    rw [ext_mulMat, if_neg (fun h => this h.1), zero_mul]

/-- The entry of a right Toeplitz product as a column sum. -/
theorem ext_mul_mulMat_eq (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (R : K⟦X⟧) (x y : ℕ) :
    ext (X * mulMat m R) x y = ∑ h ∈ range (m + 1), ext X x (y + h) * coeff h R := by
  rw [ext_mul]
  by_cases hy : y ≤ m + 1
  · have h1 : ∑ q ∈ range (m + 1), ext X x q * ext (mulMat m R) q y =
        ∑ q ∈ range (m + 1), ext X x q * (if y ≤ q then coeff (q - y) R else 0) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [ext_mulMat]
      have hq' : q < m + 1 := by simpa using hq
      simp [hq']
    rw [h1, sum_shift (fun q => ext X x q) (fun h => coeff h R) y hy]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
    intro h _ hh
    have : m + 1 - y ≤ h := by simpa using hh
    rw [ext_of_ge_right _ (by omega : m + 1 ≤ y + h), zero_mul]
  · have h1 : ∑ q ∈ range (m + 1), ext X x q * ext (mulMat m R) q y = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' : q < m + 1 := by simpa using hq
      rw [ext_mulMat, if_neg (by omega), mul_zero]
    rw [h1]
    exact (Finset.sum_eq_zero fun h _ => by
      rw [ext_of_ge_right _ (by omega : m + 1 ≤ y + h), zero_mul]).symm

/-! ### Transport by Toeplitz multipliers -/

/-- A series is gridded below `M p` when only the powers divisible by `p` occur in the degrees
below `M p` (`Grid.GriddedBelow p (M * p)`). -/
def Gridded (p M : ℕ) (S : K⟦X⟧) : Prop := ∀ n, n < M * p → ¬ p ∣ n → coeff n S = 0

variable {p M : ℕ}

/-- A left multiplication by a gridded Toeplitz matrix keeps the strip rows. -/
theorem stripRows_left (S : K⟦X⟧) (hS : Gridded p M S) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (H1 : StripRows X p M) (hMm : M * p ≤ m) : StripRows (mulMat m S * X) p M := by
  intro k l hk hnd hl
  have hkm : k ≤ m := by omega
  rw [ext_mulMat_mul_eq S X hkm l]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  by_cases hc : coeff (k - j) S = 0
  · rw [hc, zero_mul]
  · have hdv : p ∣ k - j := by by_contra h; exact hc (hS _ (by omega) h)
    have hjnd : ¬ p ∣ j := fun h => hnd (by
      have := Nat.dvd_add hdv h; rwa [Nat.sub_add_cancel hjk] at this)
    have hb : (j / p + 1) * p ≤ (k / p + 1) * p :=
      Nat.mul_le_mul_right p (Nat.succ_le_succ (Nat.div_le_div_right hjk))
    rw [H1 j l (by omega) hjnd (by omega), mul_zero]

/-- A right multiplication by a Toeplitz matrix keeps the strip rows. -/
theorem stripRows_right (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (R : K⟦X⟧)
    (H1 : StripRows X p M) : StripRows (X * mulMat m R) p M := by
  intro k l hk hnd hl
  rw [ext_mul_mulMat_eq]
  exact Finset.sum_eq_zero fun h _ => by rw [H1 k (l + h) hk hnd (by omega), zero_mul]

/-- A right multiplication by a Toeplitz matrix keeps the band periodicity. -/
theorem stripPeriodic_right {y0 : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (R : K⟦X⟧)
    (H2 : StripPeriodicFrom X p M y0) : StripPeriodicFrom (X * mulMat m R) p M y0 := by
  intro x y hx hnd hy
  rw [ext_mul_mulMat_eq, ext_mul_mulMat_eq]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show y + p + h = (y + h) + p by ring, H2 x (y + h) hx hnd (by omega)]

/-- A left multiplication by a gridded Toeplitz matrix keeps the band periodicity. -/
theorem stripPeriodic_left {y0 : ℕ} (hp : 0 < p) (S : K⟦X⟧) (hS : Gridded p M S)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H1 : StripRows X p M)
    (H2 : StripPeriodicFrom X p M y0) (hMm : M * p ≤ m) :
    StripPeriodicFrom (mulMat m S * X) p M y0 := by
  intro x y hx hnd hy
  rw [ext_mulMat_mul_eq S X (by omega : x + p ≤ m), ext_mulMat_mul_eq S X (by omega : x ≤ m)]
  have e : x + p + 1 = p + (x + 1) := by omega
  rw [e, Finset.sum_range_add]
  have h1 : ∑ k ∈ range p, coeff (x + p - k) S * ext X k (y + p) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkp : k < p := by simpa using hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hS _ (by omega) (fun h => hnd ((Nat.dvd_add_left (dvd_refl p)).1 (by simpa using h))), zero_mul]
    · rw [H1 k (y + p) (by omega) (Nat.not_dvd_of_pos_of_lt (by omega) hkp)
        (by rw [Nat.div_eq_of_lt hkp]; omega), mul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ x := by simpa [Nat.lt_succ_iff] using hk
  rw [show x + p - (p + k) = x - k by omega]
  by_cases hc : coeff (x - k) S = 0
  · rw [hc, zero_mul, zero_mul]
  · have hdv : p ∣ x - k := by by_contra h; exact hc (hS _ (by omega) h)
    have hknd : ¬ p ∣ k := fun h => hnd (by
      have := Nat.dvd_add hdv h; rwa [Nat.sub_add_cancel hk'] at this)
    rw [Nat.add_comm p k, H2 k y (by omega) hknd hy]

/-- **Transport of the strip hypotheses**: `Y = M_S X M_R`, `S` gridded, keeps `StripRows`,
`StripPeriodic` and the vanishing first row of `X`. -/
theorem strip_transport {y0 : ℕ} (hp : 0 < p) (S R : K⟦X⟧) (hS : Gridded p M S)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H1 : StripRows X p M)
    (H2 : StripPeriodicFrom X p M y0)
    (H0 : ∀ l, ext X 0 l = 0) (hMm : M * p ≤ m) :
    StripRows (mulMat m S * X * mulMat m R) p M ∧
      StripPeriodicFrom (mulMat m S * X * mulMat m R) p M y0 ∧
      ∀ l, ext (mulMat m S * X * mulMat m R) 0 l = 0 :=
  ⟨stripRows_right _ R (stripRows_left S hS X H1 hMm),
    stripPeriodic_right _ R (stripPeriodic_left hp S hS X H1 H2 hMm),
    ext_mul_row_zero _ _ (ext_mulMat_mul_row_zero S X H0)⟩

/-- **Transport of the private-column bound** by two gridded Toeplitz multipliers. -/
theorem stripColsPriv_transport {w : ℕ} (hp : 0 < p) (hw : w < p) (hm : m = M * p + w)
    (S R : K⟦X⟧) (hS : Gridded p M S) (hR : Gridded p M R)
    (Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hK : StripColsPriv Kmat p w M) : StripColsPriv (mulMat m S * Kmat * mulMat m R) p w M := by
  intro k l hl hphase hk
  by_cases hlm : l ≤ m
  swap
  · exact ext_of_ge_right _ (by omega) _
  have hlw : w < l := lt_of_lt_of_le hphase (Nat.mod_le l p)
  have hdm := Nat.div_add_mod' l p
  have hq : l / p < M := by
    by_contra hcon
    have : M * p ≤ l / p * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hkM : k < M * p := by
    have : (l / p + 1) * p ≤ M * p := Nat.mul_le_mul_right p hq
    have e : (l / p + 1) * p = l / p * p + p := by ring
    omega
  rw [ext_mul_mulMat_eq]
  refine Finset.sum_eq_zero fun h _ => ?_
  by_cases hhlt : h < M * p
  swap
  · rw [ext_of_ge_right _ (by omega) _, zero_mul]
  by_cases hch : coeff h R = 0
  · rw [hch, mul_zero]
  · have hdh : p ∣ h := by by_contra hh; exact hch (hR _ hhlt hh)
    obtain ⟨h', rfl⟩ := hdh
    by_cases hkm : k ≤ m
    · rw [ext_mulMat_mul_eq S Kmat hkm]
      have hd : (l + p * h') / p = l / p + h' := Nat.add_mul_div_left l h' hp
      have hmd : (l + p * h') % p = l % p := Nat.add_mul_mod_self_left l p h'
      have hmul : (l / p + h') * p = l / p * p + h' * p := by ring
      have hmul' : p * h' = h' * p := by ring
      have : ∑ j ∈ range (k + 1), coeff (k - j) S * ext Kmat j (l + p * h') = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
        rw [hK j (l + p * h') (by omega) (by rw [hmd]; exact hphase)
          (by rw [hd, hmul]; omega), mul_zero]
      rw [this, zero_mul]
    · rw [ext_of_ge_left _ (by omega) _, zero_mul]

/-- **The private-column bound from the row bound of the half-turn.**  The reflection is
`Operators.antiT_kOp` (the half-turn of `𝒦` is the `𝒦` of the turned reading) and `Strip.ext_antiT`. -/
theorem stripColsPriv_of_antiT (Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {p w M : ℕ}
    (hp : 0 < p) (hm : m = M * p + w) (hw : w < p) (H : StripRows (antiT Kmat) p M) :
    StripColsPriv Kmat p w M :=
  stripColsPriv_of_turn Kmat (antiT Kmat) hp hm hw
    (fun _ _ hk hl => SkewRestorationClock.Strip.ext_antiT Kmat hk hl) H

end SkewRestorationClock.Operators
