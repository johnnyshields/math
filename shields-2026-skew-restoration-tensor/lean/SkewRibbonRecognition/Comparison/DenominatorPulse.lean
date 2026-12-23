-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/DenominatorPulse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/DenominatorPulse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/DenominatorPulse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.PulseCrossing

/-!
# The live crossing of a denominator pulse at the base point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the live crossing in the proof of `ph:finite-block`): "A
denominator pulse lies beyond the source exactly for `k ≥ a` and gives the complete omitted-column
residual."

On a chart ring `K_c` with `G H = P`, a derivation `∂` that sends the denominator to the pulse
`z^e` and annihilates the numerator, and a base point `ev : K_c → K`, take any source of `H` and
its raised matrix, and a coarse column whose shifted record `z^c G` lies on the source columns
with coarse part `e_{k₀}`, kills the fixed rows, and at the base point lies on the columns.  The
pulse moves the record to the single new position `c + e`.  When that position is a source
column, the column combination absorbs it; when it is omitted, the compression varies by the
residual of the omitted column `c + e` against the row record:

`ev ∂ (W K_Q U)_{j,k₀} = -[c + e omitted] (h_{Q + x_j - c - e} - ∑_p ev((B D⁻¹)_{j p}) h_{Q + x_p - c - e})`.

The raised values are the honest sums over the source columns; the full shifted product
`z^c G · H = z^c P` differs from them by the omitted columns, and only the omitted column at the
pulse survives at the base point.

* `ev_der_raised_den`: the base-point variation of a raised value of the record.
* `den_pulse_entry`: the base-point crossing of one entry of the compression.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The variation of a raised value of the record under a denominator pulse.**  The raised value
`π_N = ∑_y [z^y](z^c G) h_{N - y}` over the source columns varies, at the base point, by minus the
entry `h_{N - c - e}` of the new position `c + e` when it is not a source column, and not at all
when it is. -/
theorem ev_der_raised_den (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (e : ℕ) (hP : ∀ m', d (coeff m' P) = 0)
    (hG : ∀ m', d (coeff m' G) = if m' = e then 1 else 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    ev (d (hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)))
      = if ∃ z, colVal yc yf z = c + e then 0 else -ev (hEntry H N (c + e)) := by
  classical
  set cols : Finset ℕ := Finset.univ.image (colVal yc yf)
  set omt : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ cols)
  have hdisj : Disjoint cols omt := by
    rw [Finset.disjoint_left]; intro y hy hy'; exact (Finset.mem_filter.mp hy').2 hy
  -- the full shifted product splits over the source columns and the omitted ones
  have hfull := sum_shift_mul_coeff G H (cols ∪ omt) c N (fun m' h1 _ => by
    by_cases hm : c + m' ∈ cols
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩))
  rw [Finset.sum_union hdisj, hGH, Finset.sum_image (fun a _ b _ hab => hinj hab),
    Fintype.sum_sum_type] at hfull
  simp only [colVal, Sum.elim_inl, Sum.elim_inr, hcoarse, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hfull
  have hπ : hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)
      = (if c ≤ N then coeff (N - c) P else 0)
        - ∑ y ∈ omt, shiftCoeff G c y * hEntry H N y := by
    rw [← hfull]
    simp only [mul_comm (hEntry H N _)]
    ring
  rw [hπ]
  have hdP : d (if c ≤ N then coeff (N - c) P else 0) = 0 := by
    split_ifs
    · exact hP _
    · exact map_zero d
  have hdS : ∀ y, d (shiftCoeff G c y) = if c ≤ y ∧ y - c = e then 1 else 0 := fun y => by
    simp only [shiftCoeff]
    split_ifs with h1 h2 h2 <;> simp_all
  have hevS : ∀ y ∈ omt, ev (shiftCoeff G c y) = 0 := by
    intro y hy
    simp only [shiftCoeff]
    split_ifs with h1
    · by_contra hne
      have : coeff (y - c) (PowerSeries.map ev G) ≠ 0 := by rwa [coeff_map]
      obtain ⟨z, hz⟩ := hY _ this
      exact (Finset.mem_filter.mp hy).2
        (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, by rw [hz]; omega⟩)
    · exact map_zero ev
  simp only [map_sub, hdP, map_zero, zero_sub, map_sum, Derivation.leibniz, smul_eq_mul,
    map_add, map_mul, hdS, map_neg]
  have hterm : ∀ y ∈ omt, ev (shiftCoeff G c y) * ev (d (hEntry H N y))
      + ev (hEntry H N y) * ev (if c ≤ y ∧ y - c = e then 1 else 0)
      = if y = c + e then ev (hEntry H N (c + e)) else 0 := by
    intro y hy
    rw [hevS y hy, zero_mul, zero_add]
    by_cases h : y = c + e
    · subst h; simp
    · rw [ite_eq_right h, if_neg (by omega), map_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hcol : ∃ z, colVal yc yf z = c + e
  · rw [if_pos hcol, if_neg, neg_zero]
    intro h
    obtain ⟨z, hz⟩ := hcol
    exact (Finset.mem_filter.mp h).2 (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, hz⟩)
  · rw [if_neg hcol]
    by_cases hle : c + e ≤ N
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun h => hcol (by
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h; exact ⟨z, hz⟩)⟩)]
    · rw [if_neg (fun h => by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega)]
      simp [hEntry, show ¬ c + e ≤ N from hle]

/-- **The base-point crossing of one entry of the compression under a denominator pulse.**  For
any source of `H` with `G H = P` and fixed block `D` of unit determinant, if the shifted record
`z^c G` has coarse part `e_{k₀}`, annihilates the fixed rows, and at the base point lies on the
source columns, and if at the base point the numerator vanishes at every shifted raised fixed row,
then a denominator pulse `z^e` crosses the entry `(j, k₀)` of the compression by the residual of the
omitted column `c + e`. -/
theorem den_pulse_entry (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (e : ℕ) (hP : ∀ m', d (coeff m' P) = 0)
    (hG : ∀ m', d (coeff m' G) = if m' = e then 1 else 0)
    (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) P = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0)
    (hD : IsUnit (Matrix.of fun p q => hEntry H (xf p) (yf q)).det) (j : m) :
    ev (d (compress (Matrix.of fun j q => hEntry H (xc j) (yf q))
        (Matrix.of fun p k => hEntry H (xf p) (yc k))
        (Matrix.of fun p q => hEntry H (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry H (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry H (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry H (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry H (Q + xf p) (yf q)) j k₀))
      = if ∃ z, colVal yc yf z = c + e then 0 else
          -(ev (hEntry H (Q + xc j) (c + e))
            - ∑ p, ev (((Matrix.of fun j q => hEntry H (xc j) (yf q)) *
                (Matrix.of fun p q => hEntry H (xf p) (yf q))⁻¹) j p)
              * ev (hEntry H (Q + xf p) (c + e))) := by
  classical
  set u : n → Kc := fun q => shiftCoeff G c (yf q)
  set π : ℕ → Kc := fun N => hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * u q with hπdef
  set D := Matrix.of fun p q => hEntry H (xf p) (yf q)
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have hcoarse' : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0 :=
      fun k => by
    have := congrArg ev (hcoarse k)
    simp only [shiftCoeff] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  have hu : ∀ p, (Matrix.of fun p k => hEntry H (xf p) (yc k)) p k₀
      + ∑ q, D p q * u q = 0 := by
    intro p
    simp only [D, Matrix.of_apply, u]
    rw [sum_columns_shift G H yc yf hinj c (xf p) k₀ hcoarse
      (fun m' h1 h2 => hYsrc p m' h1 h2)]
    split_ifs with h
    · rw [hGH]; exact hnull p h
    · rfl
  rw [compress_record _ _ D D⁻¹ hDD _ _ _ _ j k₀ u hu (π (Q + xc j)) (fun p => π (Q + xf p))
    (by simp [π, u]) (fun p => by simp [π, u])]
  have hev0 : ∀ p, ev (π (Q + xf p)) = 0 := by
    intro p
    have hev : ∀ N y, ev (hEntry H N y) = hEntry (PowerSeries.map ev H) N y := fun N y => by
      simp only [hEntry]; split_ifs <;> simp
    have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
      simp only [shiftCoeff]; split_ifs <;> simp
    simp only [π, u, map_add, map_sum, map_mul, hev, hevS]
    rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGH]
    split_ifs with h
    · rw [coeff_map]; exact hneutral p h
    · rfl
  rw [record_crossing_one ev d _ _ _ hev0]
  have hder : ∀ N, ev (d (π N))
      = if ∃ z, colVal yc yf z = c + e then 0 else -ev (hEntry H N (c + e)) := fun N =>
    ev_der_raised_den ev d P G H hGH e hP hG yc yf hinj c N k₀ hcoarse hY
  simp only [hder]
  split_ifs
  · simp
  · simp only [mul_neg, Finset.sum_neg_distrib]
    ring

end SkewRibbonRecognition.Comparison
