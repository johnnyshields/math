-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedPulseEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedPulseEntry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedPulseEntry.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.DenominatorPulse
import SkewRibbonRecognition.Comparison.TwoPulseCrossing

/-!
# The two-wave crossing of numerator and denominator pulses at the base point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the two-wave equation
`ph:two`): "the second equation contains both pulse assignments and the variation of the inverse
against the old crossing".

A pulse `∂` moves the numerator at `e_P` by a constant `ρ` and the denominator at `e_G` by a
constant `γ`; a numerator pulse is `γ = 0`, a denominator pulse `ρ = 0`.  On a chart ring with
`G H = P` and a base point `ev`, the raised values of the column record split into the numerator
coefficient and the omitted columns (`raised_split`).  Two pulses then vary the entry `(j, k₀)` of
the compression by

`-∑_p (ev(∂' X_{j p}) ρ [Q + x_p = c + e_P] + ev(∂ X_{j p}) ρ' [Q + x_p = c + e_P'])
  - [c + e_G omitted] γ ev ∂' R(c + e_G) - [c + e_G' omitted] γ' ev ∂ R(c + e_G')`,

with `X = B D⁻¹` the row record and `R(y) = h_{Q + x_j - y} - ∑_p X_{j p} h_{Q + x_p - y}` the
residual of the omitted column `y`: each numerator part meets its row, read against the variation
of the row record under the other pulse, and each omitted denominator part contributes the variation
of its residual under the other pulse (`pulse_entry_two_gen`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The source columns. -/
noncomputable def srcCols (yc : m → ℕ) (yf : n → ℕ) : Finset ℕ :=
  Finset.univ.image (colVal yc yf)

omit [DecidableEq m] [DecidableEq n] in
theorem mem_srcCols {yc : m → ℕ} {yf : n → ℕ} {y : ℕ} :
    y ∈ srcCols yc yf ↔ ∃ z, colVal yc yf z = y := by
  simp [srcCols]

omit [Algebra ℚ Kc] in
/-- **The raised values split into the numerator and the omitted columns.** -/
theorem raised_split (G H P : Kc⟦X⟧) (hGH : G * H = P) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0) :
    hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)
      = (if c ≤ N then coeff (N - c) P else 0)
        - ∑ y ∈ (Finset.range (N + 1)).filter (· ∉ srcCols yc yf),
            shiftCoeff G c y * hEntry H N y := by
  classical
  set cols := srcCols yc yf with hcols
  set omt : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ cols)
  have hdisj : Disjoint cols omt := by
    rw [Finset.disjoint_left]; intro y hy hy'; exact (Finset.mem_filter.mp hy').2 hy
  have hfull := sum_shift_mul_coeff G H (cols ∪ omt) c N (fun m' h1 _ => by
    by_cases hm : c + m' ∈ cols
    · exact Finset.mem_union_left _ hm
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩))
  rw [Finset.sum_union hdisj, hGH, hcols, srcCols, Finset.sum_image (fun a _ b _ hab => hinj hab),
    Fintype.sum_sum_type] at hfull
  simp only [colVal, Sum.elim_inl, Sum.elim_inr, hcoarse, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hfull
  rw [← hfull]
  simp only [mul_comm (hEntry H N _)]
  ring

omit [Algebra ℚ Kc] [DecidableEq m] [DecidableEq n] in
theorem ev_shiftCoeff_omitted (ev : Kc →+* K) (G : Kc⟦X⟧) (yc : m → ℕ) (yf : n → ℕ) (c N : ℕ)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (y : ℕ) (hy : y ∈ (Finset.range (N + 1)).filter (· ∉ srcCols yc yf)) :
    ev (shiftCoeff G c y) = 0 := by
  simp only [shiftCoeff]
  split_ifs with h1
  · by_contra hne
    have : coeff (y - c) (PowerSeries.map ev G) ≠ 0 := by rwa [coeff_map]
    obtain ⟨z, hz⟩ := hY _ this
    exact (Finset.mem_filter.mp hy).2 (mem_srcCols.mpr ⟨z, by rw [hz]; omega⟩)
  · exact map_zero ev

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- An omitted position at most `N`, read through a value vanishing beyond `N`. -/
theorem ite_mem_omitted (cols : Finset ℕ) (N y : ℕ) (x : K) (hx : N < y → x = 0) :
    (if y ∈ (Finset.range (N + 1)).filter (· ∉ cols) then x else 0)
      = if y ∈ cols then 0 else x := by
  classical
  by_cases hc : y ∈ cols
  · have hn : y ∉ (Finset.range (N + 1)).filter (· ∉ cols) := fun h => (Finset.mem_filter.mp h).2 hc
    simp only [hn, hc, ite_true, ite_false]
  · rw [ite_eq_right hc]
    by_cases hle : y ≤ N
    · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)]
    · rw [ite_eq_right (fun h => by have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega),
        hx (by omega)]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem der_shiftCoeff_pulse (d : Derivation ℚ Kc Kc) (G : Kc⟦X⟧) (eG : ℕ) (γ : Kc)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0) (c y : ℕ) :
    d (shiftCoeff G c y) = if y = c + eG then γ else 0 := by
  unfold shiftCoeff
  by_cases h1 : c ≤ y
  · rw [ite_eq_left h1, hG]
    by_cases h2 : y = c + eG
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h1, map_zero, ite_eq_right (by omega)]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem der_hEntry_beyond (d : Derivation ℚ Kc Kc) (H : Kc⟦X⟧) (N y : ℕ) (hy : N < y) :
    d (hEntry H N y) = 0 := by
  rw [hEntry, ite_eq_right (by omega), map_zero]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem der_numer_pulse (d : Derivation ℚ Kc Kc) (P : Kc⟦X⟧) (eP : ℕ) (ρ : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0) (c N : ℕ) :
    d (if c ≤ N then coeff (N - c) P else 0) = if N = c + eP then ρ else 0 := by
  by_cases h : c ≤ N
  · rw [ite_eq_left h, hP]
    by_cases h2 : N = c + eP
    · rw [ite_eq_left (by omega), ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]
  · rw [ite_eq_right h, map_zero, ite_eq_right (by omega)]

/-- **The base-point variation of a raised value under a general pulse.** -/
theorem ev_der_raised_gen (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG : ℕ) (ρ γ : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    ev (d (hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q)))
      = (if N = c + eP then ev ρ else 0)
        - (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (hEntry H N (c + eG))) := by
  classical
  rw [raised_split G H P hGH yc yf hinj c N k₀ hcoarse, map_sub, der_numer_pulse d P eP ρ hP,
    map_sub, map_sum, map_sum ev]
  congr 1
  · split_ifs <;> simp
  have hterm : ∀ y ∈ (Finset.range (N + 1)).filter (· ∉ srcCols yc yf),
      ev (d (shiftCoeff G c y * hEntry H N y))
        = if y = c + eG then ev γ * ev (hEntry H N (c + eG)) else 0 := by
    intro y hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      ev_shiftCoeff_omitted ev G yc yf c N hY y hy, zero_mul, zero_add,
      der_shiftCoeff_pulse d G eG γ hG]
    by_cases h : y = c + eG
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
    · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  exact ite_mem_omitted _ N _ _ fun h => by rw [hEntry, ite_eq_right (by omega), map_zero, mul_zero]

/-- **The base-point second variation of a raised value under two general pulses.** -/
theorem ev_der_der_raised_gen (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (eP eG eP' eG' : ℕ) (ρ γ ρ' γ' : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0)
    (hG' : ∀ m', d' (coeff m' G) = if m' = eG' then γ' else 0)
    (hρ : d' ρ = 0) (hγ : d' γ = 0) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (c N : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m') :
    ev (d' (d (hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * shiftCoeff G c (yf q))))
      = -((if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (d' (hEntry H N (c + eG))))
          + (if c + eG' ∈ srcCols yc yf then 0 else ev γ' * ev (d (hEntry H N (c + eG'))))) := by
  classical
  rw [raised_split G H P hGH yc yf hinj c N k₀ hcoarse, map_sub, der_numer_pulse d P eP ρ hP,
    map_sub, map_sum, map_sub, map_sum, map_sum ev]
  have hP2 : d' (if N = c + eP then ρ else 0) = 0 := by
    split_ifs
    · exact hρ
    · exact map_zero _
  rw [hP2, map_zero, zero_sub]
  congr 1
  have hterm : ∀ y ∈ (Finset.range (N + 1)).filter (· ∉ srcCols yc yf),
      ev (d' (d (shiftCoeff G c y * hEntry H N y)))
        = (if y = c + eG then ev γ * ev (d' (hEntry H N y)) else 0)
          + (if y = c + eG' then ev γ' * ev (d (hEntry H N y)) else 0) := by
    intro y hy
    have hs0 := ev_shiftCoeff_omitted ev G yc yf c N hY y hy
    have hds := der_shiftCoeff_pulse d G eG γ hG c y
    have hds' := der_shiftCoeff_pulse d' G eG' γ' hG' c y
    have hdds : d' (d (shiftCoeff G c y)) = 0 := by
      rw [hds]; split_ifs
      · exact hγ
      · exact map_zero _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hs0, hdds, hds', hds,
      zero_mul, mul_zero, zero_add, add_zero]
    split_ifs <;> simp [mul_comm, add_comm, hγ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [ite_mem_omitted _ N _ _ fun h => by rw [der_hEntry_beyond d' H N _ h, map_zero, mul_zero],
    ite_mem_omitted _ N _ _ fun h => by rw [der_hEntry_beyond d H N _ h, map_zero, mul_zero]]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- **The two-wave crossing through the records, in general.**  At a point where the raised values
vanish at every fixed row, the second variation of `π_j - ∑_p X_{j p} π_p`. -/
theorem record_crossing_two_gen (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (X : n → Kc)
    (πc : Kc) (πf : n → Kc) (h0 : ∀ p, ev (πf p) = 0) :
    ev (d' (d (πc - ∑ p, X p * πf p)))
      = ev (d' (d πc)) - ∑ p, (ev (d' (X p)) * ev (d (πf p)) + ev (d (X p)) * ev (d' (πf p))
          + ev (X p) * ev (d' (d (πf p)))) := by
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, h0,
    zero_mul, mul_zero, add_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun p _ => by ring

/-- **The base-point two-wave crossing of one entry of the compression, for general pulses.** -/
theorem pulse_entry_two_gen (ev : Kc →+* K) (d d' : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (eP eG eP' eG' : ℕ) (ρ γ ρ' γ' : Kc)
    (hP : ∀ m', d (coeff m' P) = if m' = eP then ρ else 0)
    (hG : ∀ m', d (coeff m' G) = if m' = eG then γ else 0)
    (hP' : ∀ m', d' (coeff m' P) = if m' = eP' then ρ' else 0)
    (hG' : ∀ m', d' (coeff m' G) = if m' = eG' then γ' else 0)
    (hρ : d' ρ = 0) (hγ : d' γ = 0)
    (hGinv : Ginv * G = 1) (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) (G * (P * Ginv)) = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hneutral : ∀ p, c ≤ Q + xf p → ev (coeff (Q + xf p - c) P) = 0)
    (hD : IsUnit (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q)).det) (j : m) :
    ev (d' (d (compress (Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry (P * Ginv) (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (Q + xf p) (yf q)) j k₀)))
      = -((∑ p, ev (d' (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
              (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p))
                * (if Q + xf p = c + eP then ev ρ else 0)
            + ∑ p, ev (d (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
              (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p))
                * (if Q + xf p = c + eP' then ev ρ' else 0))
          + (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (d'
              (hEntry (P * Ginv) (Q + xc j) (c + eG)
                - ∑ p, ((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
                  (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p
                  * hEntry (P * Ginv) (Q + xf p) (c + eG))))
          + (if c + eG' ∈ srcCols yc yf then 0 else ev γ' * ev (d
              (hEntry (P * Ginv) (Q + xc j) (c + eG')
                - ∑ p, ((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
                  (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p
                  * hEntry (P * Ginv) (Q + xf p) (c + eG'))))) := by
  classical
  set H := P * Ginv with hH
  set u : n → Kc := fun q => shiftCoeff G c (yf q)
  set π : ℕ → Kc := fun N => hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * u q with hπdef
  set D := Matrix.of fun p q => hEntry H (xf p) (yf q)
  set X := (Matrix.of fun j q => hEntry H (xc j) (yf q)) * D⁻¹ with hXdef
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  have hcoarse' : ∀ k, shiftCoeff (PowerSeries.map ev G) c (yc k) = if k = k₀ then 1 else 0 :=
      fun k => by
    have := congrArg ev (hcoarse k)
    simp only [shiftCoeff] at this ⊢
    split_ifs at this ⊢ <;> simp_all
  have hGP : G * H = P := by rw [hH, mul_left_comm, mul_comm G, hGinv, mul_one]
  have hu : ∀ p, (Matrix.of fun p k => hEntry H (xf p) (yc k)) p k₀
      + ∑ q, D p q * u q = 0 := by
    intro p
    simp only [D, Matrix.of_apply, u]
    rw [sum_columns_shift G H yc yf hinj c (xf p) k₀ hcoarse
      (fun m' h1 h2 => hYsrc p m' h1 h2)]
    split_ifs with h
    · exact hnull p h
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
    rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGP]
    split_ifs with h
    · rw [coeff_map]; exact hneutral p h
    · rfl
  rw [record_crossing_two_gen ev d d' (X j) _ _ hev0]
  have h1 : ∀ N, ev (d (π N)) = (if N = c + eP then ev ρ else 0)
      - (if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (hEntry H N (c + eG))) := fun N =>
    ev_der_raised_gen ev d P G H hGP eP eG ρ γ hP hG yc yf hinj c N k₀ hcoarse hY
  have h1' : ∀ N, ev (d' (π N)) = (if N = c + eP' then ev ρ' else 0)
      - (if c + eG' ∈ srcCols yc yf then 0 else ev γ' * ev (hEntry H N (c + eG'))) := fun N =>
    ev_der_raised_gen ev d' P G H hGP eP' eG' ρ' γ' hP' hG' yc yf hinj c N k₀ hcoarse hY
  have h2 : ∀ N, ev (d' (d (π N)))
      = -((if c + eG ∈ srcCols yc yf then 0 else ev γ * ev (d' (hEntry H N (c + eG))))
          + (if c + eG' ∈ srcCols yc yf then 0 else ev γ' * ev (d (hEntry H N (c + eG'))))) :=
    fun N => ev_der_der_raised_gen ev d d' P G H hGP eP eG eP' eG' ρ γ ρ' γ' hP hG hG' hρ hγ yc
      yf hinj c N k₀ hcoarse hY
  simp only [h1, h1', h2]
  by_cases hc1 : c + eG ∈ srcCols yc yf <;> by_cases hc2 : c + eG' ∈ srcCols yc yf <;>
    simp only [hc1, hc2, ite_true, ite_false, sub_zero, mul_zero, zero_mul, add_zero, zero_add,
      neg_zero, map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_sub,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, neg_add,
      mul_neg, Finset.sum_neg_distrib] <;>
    (try simp only [mul_comm, mul_left_comm, mul_assoc]) <;> ring

end SkewRibbonRecognition.Comparison
