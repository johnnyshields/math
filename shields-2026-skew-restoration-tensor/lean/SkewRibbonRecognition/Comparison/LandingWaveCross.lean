-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWaveCross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWaveCross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWaveCross.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.WaveCrossing
import SkewRibbonRecognition.Comparison.LandingBaselineCore

/-!
# The crossing of a numerator pulse at a chart whose raised values do not vanish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`: "A
genuine high wave at cutoff `a` shifts the complete native variation by `u^{M-a}`.  Differentiation
of the full baseline, including the inverse variation against its old crossing, gives
`ph:ordinary-gradient`."

`pulse_entry` is the base-point crossing of one entry of the compression at a point where the
raised values of the numerator vanish on the fixed rows.  On the whole chart the returned monomials
meet those rows, so the raised values are the returned coefficients and the variation of the row
record is read against them.  `pulse_entry_returned` is the crossing without that vanishing: the
variation of the entry is the pulse crossing of `pulse_entry` minus the variation of the row record
read against the raised values of `P`.

Sorry-free.
-/

set_option linter.unusedFintypeInType false

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Crossing

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The base-point crossing of one entry of the compression, raised values not vanishing.**  The
hypotheses of `pulse_entry` without `hneutral`; the extra term is the variation of the row record
read against the base-point raised values of the numerator. -/
theorem pulse_entry_returned (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
    (e : ℕ) (hP : ∀ m, d (coeff m P) = if m = e then 1 else 0)
    (hG : ∀ m, d (coeff m G) = 0)
    (hGinv : Ginv * G = 1) (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) (G * (P * Ginv)) = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hD : IsUnit (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q)).det) (j : m) :
    ev (d (compress (Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry (P * Ginv) (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry (P * Ginv) (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry (P * Ginv) (Q + xf p) (yf q)) j k₀))
      = (if Q + xc j = c + e then 1 else 0)
        - ∑ p, ev (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p)
            * (if Q + xf p = c + e then 1 else 0)
        - ∑ p, ev (d (((Matrix.of fun j q => hEntry (P * Ginv) (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry (P * Ginv) (xf p) (yf q))⁻¹) j p))
            * (if c ≤ Q + xf p then ev (coeff (Q + xf p - c) P) else 0) := by
  classical
  set H := P * Ginv with hH
  set u : n → Kc := fun q => shiftCoeff G c (yf q)
  set π : ℕ → Kc := fun N => hEntry H N (yc k₀) + ∑ q, hEntry H N (yf q) * u q with hπdef
  set D := Matrix.of fun p q => hEntry H (xf p) (yf q)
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
  have hev0 : ∀ p, ev (π (Q + xf p))
      = if c ≤ Q + xf p then ev (coeff (Q + xf p - c) P) else 0 := by
    intro p
    have hev : ∀ N y, ev (hEntry H N y) = hEntry (PowerSeries.map ev H) N y := fun N y => by
      simp only [hEntry]; split_ifs <;> simp
    have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
      simp only [shiftCoeff]; split_ifs <;> simp
    simp only [π, u, map_add, map_sum, map_mul, hev, hevS]
    rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGP]
    split_ifs with h
    · rw [coeff_map]
    · rfl
  have hder : ∀ N, ev (d (π N)) = if N = c + e then 1 else 0 := fun N =>
    ev_der_raised ev d P G Ginv e hP hG hGinv yc yf hinj c N k₀ hcoarse hY
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hev0, hder]
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Crossing


section Rhs

variable {Kc K : Type*} [CommRing Kc] [CommRing K] {k' : ℕ} {m : Type*}

/-- **The pulse crossing term of a coarse entry.**  The first two terms of `pulse_entry_returned`
at the actual ordinary source are minus the response `[a ≤ k] F_{j - k + a, i}`. -/
theorem pulse_rhs_eq (ev : Kc →+* K) (P Ginv : Kc⟦X⟧)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b) (k₀ : m)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (j : m) :
    (if Q + (jx j * r + s) = ky k₀ * r + ((M - a) * r + i) then (1 : K) else 0)
      - ∑ p : FixIdx M v B₀, ev (((Matrix.of fun j (q : FixIdx M v B₀) =>
            hEntry (P * Ginv) (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
          (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry (P * Ginv) (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p)
        * (if Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i) then 1 else 0)
      = -(if a ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFP (alphabet (P * Ginv)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))
          else 0) := by
  classical
  have hr : (0 : ℤ) < r := by omega
  set H := P * Ginv
  -- the row record
  have hX : ∀ p : FixIdx M v B₀,
      ((Matrix.of fun j (q : FixIdx M v B₀) => hEntry H (jx j * r + s) (q.1.1.val * r + C₀ q.1.2))
        * (Matrix.of fun (p q : FixIdx M v B₀) =>
            hEntry H (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
      = if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
          (leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.1.2)
        else 0 := by
    intro p
    have := actual_rowRecord H M r v s B₀ C₀ hB hC hs hvr hlo hDu hD ⟨jx j, by
      have := hjx j; omega⟩ p
    refine Eq.trans rfl (this.trans ?_)
    simp only [Fin.le_def]
  simp only [hX]
  -- the division of the pulse row
  set z : ℤ := (i : ℤ) - δ
  set q := z / r
  set β := z % r
  have hz : z = q * r + β := by have := Int.mul_ediv_add_emod z r; linarith [mul_comm (r : ℤ) q]
  have hβ0 : 0 ≤ β := Int.emod_nonneg _ (by omega)
  have hβr : β < r := Int.emod_lt_of_pos _ hr
  have hq0 : 0 ≤ q := Int.ediv_nonneg hi0 (by omega)
  have hq1 : q ≤ 1 := by
    by_contra hh
    have : 2 * (r : ℤ) ≤ q * r := by nlinarith
    omega
  have hFP : ordinaryFP (alphabet H) r s δ (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i
      = X ^ q.toNat * lambdaBase (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
          β := by
    rw [ordinaryFP, lambdaSeries, ite_eq_right (by omega)]
  -- the meeting conditions
  have hMa : ((M - a : ℕ) : ℤ) = M - a := by omega
  have hcoarseIff : (Q + (jx j * r + s) = ky k₀ * r + ((M - a) * r + i))
      ↔ ((jx j : ℤ) + a - ky k₀ = q ∧ (s : ℤ) = β) := by
    rw [← mul_add_eq_iff hr (by omega) (by omega) hβ0 hβr, ← hz]
    constructor
    · intro h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast [hMa] at h'
      rw [hQ] at h'
      nlinarith
    · intro h
      have : ((Q + (jx j * r + s) : ℕ) : ℤ) = ((ky k₀ * r + ((M - a) * r + i) : ℕ) : ℤ) := by
        push_cast [hMa]; rw [hQ]; nlinarith
      exact_mod_cast this
  have hfixIff : ∀ p : FixIdx M v B₀,
      (Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + ((M - a) * r + i))
        ↔ ((p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β) := by
    intro p
    have hb := hB p.1.2
    rw [← mul_add_eq_iff hr (by omega) (by omega) hβ0 hβr, ← hz]
    constructor
    · intro h
      have h' := congrArg (fun n : ℕ => (n : ℤ)) h
      push_cast [hMa] at h'
      rw [hQ] at h'
      nlinarith
    · intro h
      have : ((Q + (p.1.1.val * r + B₀ p.1.2) : ℕ) : ℤ)
          = ((ky k₀ * r + ((M - a) * r + i) : ℕ) : ℤ) := by
        push_cast [hMa]; rw [hQ]; nlinarith
      exact_mod_cast this
  simp only [hcoarseIff, hfixIff, hFP]
  have hcoeffZ : ∀ (n : ℤ) (f : Kc⟦X⟧), coeffZ n (X ^ q.toNat * f)
      = if q ≤ n then coeff (n - q).toNat f else 0 := by
    intro n f
    unfold coeffZ
    by_cases hn : n < 0
    · rw [ite_eq_left hn, ite_eq_right (by omega)]
    · rw [ite_eq_right hn, coeff_X_pow_mul']
      by_cases hqn : q ≤ n
      · rw [ite_eq_left (by omega), ite_eq_left hqn,
          show n.toNat - q.toNat = (n - q).toNat by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hqn]
  simp only [hcoeffZ]
  set L := leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  set nj : ℤ := (jx j : ℤ) + a - ky k₀
  have hterm : ∀ p : FixIdx M v B₀,
      ev (if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val) (L p.1.2) else 0)
        * (if (p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β then 1 else 0)
      = if (p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β then
          ev (if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val) (L p.1.2) else 0) else 0 :=
    fun p => by split_ifs <;> simp
  simp only [hterm]
  by_cases hβs : (s : ℤ) = β
  · -- the pulse meets the coarse phase
    have hsum : ∀ p : FixIdx M v B₀, ¬ ((p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β) :=
      fun p h => hsB p.1.2 (by omega)
    simp only [hsum, ite_false, Finset.sum_const_zero, sub_zero]
    have hlb : lambdaBase (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β = -1 := by
      simp only [lambdaBase, ite_eq_left hβs.symm]
    rw [hlb]
    by_cases hak : a ≤ ky k₀
    · rw [ite_eq_left hak]
      by_cases hq : nj = q
      · rw [ite_eq_left ⟨hq, hβs⟩, ite_eq_left (le_of_eq hq.symm),
          show (nj - q).toNat = 0 by omega]
        simp
      · rw [ite_eq_right (fun h => hq h.1)]
        by_cases h1 : q ≤ nj
        · rw [ite_eq_left h1, map_neg, coeff_one, ite_eq_right (show (nj - q).toNat ≠ 0 by omega)]
          simp
        · rw [ite_eq_right h1]; simp
    · rw [ite_eq_right hak, ite_eq_right (fun h => by have := hjx1 j; omega)]
      simp
  · -- the pulse meets a fixed phase, or no row at all
    rw [ite_eq_right (fun h => hβs h.2), zero_sub]
    have hlb : lambdaBase (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
        = rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β := by
      simp only [lambdaBase, ite_eq_right (Ne.symm hβs)]
    rw [hlb]
    by_cases hex : ∃ b, (B₀ b : ℤ) = β
    · obtain ⟨b, hb⟩ := hex
      have hrr : rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
          = L b := by
        have hex' : ∃ b', (fun b => (B₀ b : ℤ)) b' = β := ⟨b, hb⟩
        simp only [rowRecordAt, dite_eq_left hex']
        congr 1
        apply hBinj
        have := hex'.choose_spec
        simp only at this
        omega
      rw [hrr]
      by_cases hak : a ≤ ky k₀
      · -- the single fixed row met, at block `q + k - a`
        have hj' : (q + ky k₀ - a).toNat < M := by have := hky k₀; omega
        let p₀ : FixIdx M v B₀ := ⟨(⟨(q + ky k₀ - a).toNat, by omega⟩, b), Or.inl hj'⟩
        have hp₀ : ((p₀.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p₀.1.2 : ℤ) = β) := by
          simp only [p₀]; omega
        rw [Finset.sum_eq_single p₀, ite_eq_left hp₀, ite_eq_left hak]
        · simp only [p₀]
          by_cases hle : (q + ky k₀ - a).toNat ≤ jx j
          · rw [ite_eq_left hle, ite_eq_left (show q ≤ nj by omega),
              show jx j - (q + ky k₀ - a).toNat = (nj - q).toNat by omega]
          · rw [ite_eq_right hle, ite_eq_right (show ¬ q ≤ nj by omega)]
        · intro p _ hp
          refine ite_eq_right ?_
          rintro ⟨h1, h2⟩
          apply hp
          have hb' : p.1.2 = b := hBinj (by omega)
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext; simp only [p₀]; omega
          · exact hb'
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- no row is met below the cutoff: the wrapped row is excluded
        rw [ite_eq_right hak, neg_zero, neg_eq_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        refine ite_eq_right ?_
        rintro ⟨h1, h2⟩
        have hq1' : q = 1 := by omega
        have hp0 : p.1.1.val = 0 := by omega
        exact hwrap p.1.2 (by rw [hz, hq1', ← h2]; ring)
    · have hrr : rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β
          = 0 := by
        simp only [rowRecordAt, dite_eq_right hex]
      rw [hrr]
      have hsum : ∀ p : FixIdx M v B₀,
          ¬ ((p.1.1.val : ℤ) + a - ky k₀ = q ∧ (B₀ p.1.2 : ℤ) = β) :=
        fun p h => hex ⟨p.1.2, h.2⟩
      simp only [hsum, ite_false, Finset.sum_const_zero, neg_zero,
        map_zero, ite_self]
end Rhs


section Actual

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- **The live one-wave crossing on the actual source of a chart with returns.**  At the base point
`ev`, a numerator pulse `∂P = z^{(M - a) r + i}` varies the entry `(j, k₀)` of the compression by
`-[k ≥ a] F_{j - k + a, i}` minus the returned coefficients `R_ℓ` read against the variation of the
row record `T = L_β`:
`-∑_{ℓ = 1}^{M} ev R_ℓ · ev ∂ [u^{j - (ℓ + k - M - τ)}] T`, the terms with
`0 ≤ k + ℓ - M - τ ≤ j`.  The raised values of the numerator at the fixed rows are the returned
coefficients (`hret`). -/
theorem actual_pulse_crossing_returned (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G Ginv : Kc⟦X⟧) (R : ℕ → Kc)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hjx1 : ∀ j, 1 ≤ jx j)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ) (a i : ℕ) (ha : 1 ≤ a)
    (haM : a ≤ M) (hi0 : 0 ≤ (i : ℤ) - δ) (hi2 : (i : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (i : ℤ) - δ ≠ r + B₀ b)
    (hP : ∀ n, d (coeff n P) = if n = (M - a) * r + i then 1 else 0)
    (hG : ∀ n, d (coeff n G) = 0) (hGinv : Ginv * G = 1)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ (p : FixIdx M v B₀) n', ky k₀ * r + n' ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff n' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (G * (P * Ginv)) = 0)
    (hY : ∀ n', coeff n' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n')
    (β τ : ℕ)
    (hret : ∀ p : FixIdx M v B₀, (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
        ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, ev (R ℓ) *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ then 1 else 0))
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (j : m) :
    ev (d (actualCompress (P * Ginv) M r v s t B₀ C₀ jx ky Q j k₀))
      = -(if a ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFP (alphabet (P * Ginv)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i)) else 0)
        - ∑ ℓ ∈ Finset.Icc 1 M, ev (R ℓ) *
          ev (d (if M + τ ≤ ℓ + ky k₀ ∧ ℓ + ky k₀ - (M + τ) ≤ jx j then
            coeff (jx j - (ℓ + ky k₀ - (M + τ)))
              (rowRecordAt (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ)) else 0)) := by
  classical
  have hpe := pulse_entry_returned ev d P G Ginv ((M - a) * r + i) hP hG hGinv
    (fun j => jx j * r + s) (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2)
    (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q
    (ky k₀ * r) k₀ hcoarse hYsrc hnull hY hD j
  refine hpe.trans ?_
  rw [pulse_rhs_eq ev P Ginv M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx
    hjx1 hky Q δ hQ a i ha haM hi0 hi2 hwrap k₀ hDu hD j]
  congr 1
  have hX : ∀ p : FixIdx M v B₀,
      ((Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (jx j * r + s) (q.1.1.val * r + C₀ q.1.2)) *
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (p.1.1.val * r + B₀ p.1.2) (q.1.1.val * r + C₀ q.1.2))⁻¹) j p
      = if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
          (leftRecord (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            p.1.2) else 0 := by
    intro p
    have := actual_rowRecord (P * Ginv) M r v s B₀ C₀ hB hC hs hvr hlo hDu hD ⟨jx j, by
      have := hjx j; omega⟩ p
    refine Eq.trans rfl (this.trans ?_)
    simp only [Fin.le_def]
  simp only [hX, hret, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓM := (Finset.mem_Icc.mp hℓ).2
  have h2 := sum_fixed_returned (P * Ginv) M r v s B₀ C₀ hBinj β τ (ky k₀) ℓ (jx j) (hky k₀) hℓM
  rw [← h2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ
  · simp only [if_pos hc, mul_one]; ring
  · simp only [if_neg hc, mul_zero, map_zero]

end Actual

section Shift

variable {Kc : Type*} [CommRing Kc] [Algebra ℚ Kc] {k' : ℕ}

/-- **The wave variation of the row record is the shifted coordinate variation.**  The variation of
the coefficient `J` of the row record at the phase `β` under a numerator pulse at `c r + i` is the
variation of the coefficient `J - c` under the pulse at `i`, and zero below the cutoff. -/
theorem der_rowRecordAt_shift (d d₀ : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (r c : ℕ) (i : ℕ)
    (hP : ∀ n, d (coeff n P) = if n = c * r + i then 1 else 0) (hG : ∀ n, d (coeff n G) = 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = if n = i then 1 else 0) (hG₀ : ∀ n, d₀ (coeff n G) = 0)
    (hGinv : Ginv * G = 1) (s : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hsr : s < r)
    (hBinj : Function.Injective B₀)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det) (β : ℤ) (J : ℕ) :
    d (coeff J (rowRecordAt (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ))
        (fun c => (C₀ c : ℤ)) β))
      = if c ≤ J then d₀ (coeff (J - c) (rowRecordAt (alphabet (P * Ginv)) r s
          (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) β)) else 0 := by
  classical
  have hBinj' : Function.Injective (fun b => (B₀ b : ℤ)) := fun x y h =>
    hBinj (by have h' : (B₀ x : ℤ) = B₀ y := h; exact_mod_cast h')
  rw [rowRecordAt_eq_sum _ r s _ _ hBinj']
  set L := leftRecord (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  have hL : ∀ e : ℕ, coeff e (∑ b, if (B₀ b : ℤ) = β then L b else 0)
      = ∑ b, if (B₀ b : ℤ) = β then coeff e (L b) else 0 := fun e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hrec := fun (b : Fin k') => der_rowRecord_entry d d₀ P G Ginv r c i hP hG hP₀ hG₀ hGinv s B₀
    C₀ hB hsr hDu b 0 J
  simp only [zero_le, ite_true, Nat.sub_zero, zero_add] at hrec
  rw [hL, map_sum]
  by_cases hc : c ≤ J
  · rw [ite_eq_left hc, hL, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : (B₀ b : ℤ) = β
    · simp only [ite_eq_left hb]
      rw [hrec b, ite_eq_left hc]
    · simp [hb]
  · rw [ite_eq_right hc]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (B₀ b : ℤ) = β
    · simp only [ite_eq_left hb]
      rw [hrec b, ite_eq_right hc]
    · simp [hb]

end Shift

end SkewRibbonRecognition.Comparison
