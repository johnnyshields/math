-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingWave2Cross.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingWave2Cross.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingWave2Cross.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.DenominatorCrossing
import SkewRibbonRecognition.Comparison.LandingWaveCross
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# The crossing of a denominator pulse at a chart whose raised values do not vanish

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-gradient`: "A genuine high wave at cutoff `a` shifts the complete native
variation by `u^{M-a}`.  Differentiation of the full baseline, including the inverse variation
against its old crossing, gives" the cutoff equation, here for a denominator input.

`den_pulse_entry_returned` is `den_pulse_entry` without the vanishing of the raised values of the
numerator at the fixed rows: the variation of the entry is the omitted-column residual of
`den_pulse_entry` minus the variation of the row record read against the raised values of `P`.
`actual_den_crossing_returned` reads this on the actual source of a chart with returns, the raised
values being the returned coefficients.  `der_rowRecordAt_shift_den` shifts the wave variation of
the row record onto the coordinate variation.

Sorry-free.
-/

set_option linter.unusedFintypeInType false

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

section Crossing

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K]
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem aux_pos {ι : Type*} [Fintype ι] {K : Type*} [CommRing K] (r dd : ι → K) :
    -∑ x, r x * dd x = -∑ p, dd p * r p := by
  simp only [mul_comm]

/-- **The base-point crossing of one entry of the compression under a denominator pulse, raised
values not vanishing.**  The hypotheses of `den_pulse_entry` without `hneutral`; the extra term is
the variation of the row record read against the base-point raised values of the numerator. -/
theorem den_pulse_entry_returned (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G H : Kc⟦X⟧)
    (hGH : G * H = P) (e : ℕ) (hP : ∀ m', d (coeff m' P) = 0)
    (hG : ∀ m', d (coeff m' G) = if m' = e then 1 else 0)
    (xc : m → ℕ) (xf : n → ℕ) (yc : m → ℕ) (yf : n → ℕ)
    (hinj : Function.Injective (colVal yc yf)) (Q c : ℕ) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G c (yc k) = if k = k₀ then 1 else 0)
    (hYsrc : ∀ p m', c + m' ≤ xf p → coeff m' G ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hnull : ∀ p, c ≤ xf p → coeff (xf p - c) P = 0)
    (hY : ∀ m', coeff m' (PowerSeries.map ev G) ≠ 0 → ∃ z, colVal yc yf z = c + m')
    (hD : IsUnit (Matrix.of fun p q => hEntry H (xf p) (yf q)).det) (j : m) :
    ev (d (compress (Matrix.of fun j q => hEntry H (xc j) (yf q))
        (Matrix.of fun p k => hEntry H (xf p) (yc k))
        (Matrix.of fun p q => hEntry H (xf p) (yf q))⁻¹
        (Matrix.of fun j k => hEntry H (Q + xc j) (yc k))
        (Matrix.of fun j q => hEntry H (Q + xc j) (yf q))
        (Matrix.of fun p k => hEntry H (Q + xf p) (yc k))
        (Matrix.of fun p q => hEntry H (Q + xf p) (yf q)) j k₀))
      = (if ∃ z, colVal yc yf z = c + e then 0 else
          -(ev (hEntry H (Q + xc j) (c + e))
            - ∑ p, ev (((Matrix.of fun j q => hEntry H (xc j) (yf q)) *
                (Matrix.of fun p q => hEntry H (xf p) (yf q))⁻¹) j p)
              * ev (hEntry H (Q + xf p) (c + e))))
        - ∑ p, ev (d (((Matrix.of fun j q => hEntry H (xc j) (yf q)) *
            (Matrix.of fun p q => hEntry H (xf p) (yf q))⁻¹) j p))
            * (if c ≤ Q + xf p then ev (coeff (Q + xf p - c) P) else 0) := by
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
  have hev0 : ∀ p, ev (π (Q + xf p))
      = if c ≤ Q + xf p then ev (coeff (Q + xf p - c) P) else 0 := by
    intro p
    have hev : ∀ N y, ev (hEntry H N y) = hEntry (PowerSeries.map ev H) N y := fun N y => by
      simp only [hEntry]; split_ifs <;> simp
    have hevS : ∀ y, ev (shiftCoeff G c y) = shiftCoeff (PowerSeries.map ev G) c y := fun y => by
      simp only [shiftCoeff]; split_ifs <;> simp
    simp only [π, u, map_add, map_sum, map_mul, hev, hevS]
    rw [ev_sum_columns ev G H yc yf hinj c _ k₀ hcoarse' hY, ← map_mul, hGH]
    split_ifs with h
    · rw [coeff_map]
    · rfl
  have hder : ∀ N, ev (d (π N))
      = if ∃ z, colVal yc yf z = c + e then 0 else -ev (hEntry H N (c + e)) := fun N =>
    ev_der_raised_den ev d P G H hGH e hP hG yc yf hinj c N k₀ hcoarse hY
  simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hev0, hder]
  by_cases hc : ∃ z, colVal yc yf z = c + e
  · simp only [hc, ite_true, zero_add, zero_sub, mul_zero]
    exact aux_pos _ _
  · simp only [hc, ite_false, mul_neg]
    simp only [neg_sub, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_comm]
    ring

end Crossing

section Actual

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
/-- **The live crossing of a denominator pulse on the actual source of a chart with returns.**  At
the base point `ev`, a denominator pulse `∂G = z^{(M - a) r + j}` with `∂P = 0` varies the entry
`(j_x, k)` of the compression by `-[k ≥ a] F_{G, j_x - k + a}` minus the returned coefficients
`R_ℓ` read against the variation of the row record `T = L_β`:
`-∑_{ℓ = 1}^{M} ev R_ℓ · ev ∂ [u^{j_x - (ℓ + k - M - τ)}] T`.  The raised values of the numerator
at the fixed rows are the returned coefficients (`hret`). -/
theorem actual_den_crossing_returned [Finite m] (ev : Kc →+* K) (d : Derivation ℚ Kc Kc)
    (P G Ginv : Kc⟦X⟧) (R : ℕ → Kc)
    (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hBinj : Function.Injective B₀) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (Q : ℕ) (δ : ℤ)
    (hQ : (Q : ℤ) = M * r + δ) (a jp : ℕ) (haM : a ≤ M) (hj0 : 0 ≤ (jp : ℤ) - δ) (hjv : v < jp)
    (hjc : ∃ c, jp = C₀ c ∨ (jp = r + C₀ c ∧ C₀ c ≤ v))
    (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = (M - a) * r + jp then 1 else 0) (hGinv : Ginv * G = 1)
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
          ev (coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFG (alphabet (P * Ginv)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) jp)) else 0)
        - ∑ ℓ ∈ Finset.Icc 1 M, ev (R ℓ) *
          ev (d (if M + τ ≤ ℓ + ky k₀ ∧ ℓ + ky k₀ - (M + τ) ≤ jx j then
            coeff (jx j - (ℓ + ky k₀ - (M + τ)))
              (rowRecordAt (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ))
                (fun c => (C₀ c : ℤ)) (β : ℤ)) else 0)) := by
  classical
  have := Fintype.ofFinite m
  have hGH : G * (P * Ginv) = P := by rw [mul_left_comm, mul_comm G, hGinv, mul_one]
  have hpe := den_pulse_entry_returned ev d P G (P * Ginv) hGH ((M - a) * r + jp) hP hG
    (fun j => jx j * r + s) (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2)
    (fun k => ky k * r + t) (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q
    (ky k₀ * r) k₀ hcoarse hYsrc (fun p h => by rw [← hGH]; exact hnull p h) hY hD j
  refine (Eq.trans ?_ hpe).trans ?_
  · rfl
  congr 1
  · by_cases hk : a ≤ ky k₀
    · have hnc : ¬ ∃ z, colVal (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
            = ky k₀ * r + ((M - a) * r + jp) := by
        have h2 : M * r ≤ ky k₀ * r + (M - a) * r := by
          rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        rintro ⟨z, hz⟩
        rcases z with k | q
        · simp only [colVal, Sum.elim_inl] at hz
          have h1 : ky k * r + r ≤ M * r := by
            have := Nat.mul_le_mul_right r (hky k); rwa [add_mul, one_mul] at this
          omega
        · simp only [colVal, Sum.elim_inr] at hz
          have hc := hC q.1.2
          rcases Nat.lt_or_ge q.1.1.val M with hq | hq
          · have h1 : q.1.1.val * r + r ≤ M * r := by
              have := Nat.mul_le_mul_right r (show q.1.1.val + 1 ≤ M by omega)
              rwa [add_mul, one_mul] at this
            omega
          · have hqM : q.1.1.val = M := by have := q.1.1.isLt; omega
            have hret := q.2
            simp only [Retained, hqM, lt_self_iff_false, false_or] at hret
            have := (hlo q.1.2).mp hret
            rw [hqM] at hz
            omega
      rw [ite_eq_right hnc, ite_eq_left hk]
      congr 1
      have key := congrArg ev (actual_omitted_residual (P * Ginv) M r v s B₀ C₀ hB hC hs hvr hlo
        hDu hD (jx j) (ky k₀) (hjx j) Q δ hQ a jp haM hk hj0)
      rw [map_sub, map_sum] at key
      simp only [map_mul] at key
      exact key
    · have hcol : ∃ z, colVal (fun k => ky k * r + t)
          (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z
            = ky k₀ * r + ((M - a) * r + jp) := by
        obtain ⟨c, hc | ⟨hc, hcv⟩⟩ := hjc
        · refine ⟨.inr ⟨(⟨ky k₀ + (M - a), by omega⟩, c), Or.inl (by simp; omega)⟩, ?_⟩
          simp only [colVal, Sum.elim_inr]
          rw [hc]; ring
        · refine ⟨.inr ⟨(⟨ky k₀ + (M - a) + 1, by omega⟩, c), ?_⟩, ?_⟩
          · rcases Nat.lt_or_ge (ky k₀ + (M - a) + 1) M with h | h
            · exact Or.inl h
            · exact Or.inr ((hlo c).mpr hcv)
          · simp only [colVal, Sum.elim_inr]
            rw [hc]; ring
      rw [ite_eq_left hcol, ite_eq_right hk, neg_zero]
  · have hX : ∀ p : FixIdx M v B₀,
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
    · simp only [ite_eq_left hc, mul_one]; ring
    · simp only [ite_eq_right hc, mul_zero, map_zero]

end Actual

section Shift

variable {Kc : Type*} [CommRing Kc] [Algebra ℚ Kc] {k' : ℕ}

/-- **The wave variation of the row record under a denominator pulse is the shifted coordinate
variation.**  The variation of the coefficient `J` of the row record at the phase `β` under a
denominator pulse at `c r + i` is the variation of the coefficient `J - c` under the pulse at `i`,
and zero below the cutoff. -/
theorem der_rowRecordAt_shift_den (d d₀ : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧) (r c : ℕ)
    (i : ℕ) (hP : ∀ n, d (coeff n P) = 0)
    (hG : ∀ n, d (coeff n G) = if n = c * r + i then 1 else 0)
    (hP₀ : ∀ n, d₀ (coeff n P) = 0) (hG₀ : ∀ n, d₀ (coeff n G) = if n = i then 1 else 0)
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
  set g : ℤ → Kc := alphabet (kindS false P Ginv) with hgdef
  have hg : ∀ m : ℤ, m < 0 → g m = 0 := fun m hm => alphabet_neg _ hm
  have hP' : ∀ e : ℕ, ∀ n, d (coeff n P) = if n = e then (if false then 1 else 0) else 0 :=
    fun e n => by simp [hP]
  have hP₀' : ∀ e : ℕ, ∀ n, d₀ (coeff n P) = if n = e then (if false then 1 else 0) else 0 :=
    fun e n => by simp [hP₀]
  have hd : ∀ m : ℤ, d (alphabet (P * Ginv) m) = g (m - ((c : ℤ) * r + i)) := fun m => by
    rw [der_alphabet_of_serDer d (P * Ginv) (kindS false P Ginv) (c * r + i)
      (serDer_kind d false P G Ginv (c * r + i) hGinv (hP' _) (fun n => by simp [hG n])) m]
    push_cast; rfl
  have hd₀ : ∀ m : ℤ, d₀ (alphabet (P * Ginv) m) = g (m - i) := fun m => by
    rw [der_alphabet_of_serDer d₀ (P * Ginv) (kindS false P Ginv) i
      (serDer_kind d₀ false P G Ginv i hGinv (hP₀' _) (fun n => by simp [hG₀ n])) m]
  rw [rowRecordAt_eq_sum _ r s _ _ hBinj']
  set L := leftRecord (alphabet (P * Ginv)) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
  have hL : ∀ e : ℕ, coeff e (∑ b, if (B₀ b : ℤ) = β then L b else 0)
      = ∑ b, if (B₀ b : ℤ) = β then coeff e (L b) else 0 := fun e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hrec := fun (b : Fin k') => der_rowRecord_entry_gen d d₀ (alphabet (P * Ginv)) g r c i hg
    hd hd₀ s B₀ C₀ hB hsr hDu b 0 J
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
