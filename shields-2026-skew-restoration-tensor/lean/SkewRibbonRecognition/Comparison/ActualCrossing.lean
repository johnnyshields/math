-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ActualCrossing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ActualCrossing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ActualCrossing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.PulseCrossing

/-!
# The live crossing on the actual ordinary source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, the live crossing in the proof of `ph:finite-block`):
"a numerator pulse of cutoff `a` meets row `(k - a) r + i - δ`.  Its exact prefix is `k ≥ a`.  An
apparent wrapped row at `k = a - 1` would have phase `b < w` ...  Thus the live crossing is
`-∑_{a,i} α_{a,i} [k ≥ a] F_{j-k+a,i}`."

The actual ordinary source has fixed rows `j' r + b` (`b ∈ B₀`, with the partial end block
`M r + b`, `b ≤ v`), fixed columns `j' r + c` (`c ∈ C₀`), coarse rows `j r + s` and coarse columns
`k r + t`.  The pulse `α_{a,i}` sits at `e = (M - a) r + i`, and the column `k` of the compression
is read through the record `z^{k r} G`.  Combining `pulse_entry` with the row record
`actual_rowRecord`, the variation at the base point is `-[k ≥ a] F_{j-k+a,i}` with
`F_{P_i} = Λ_{i - δ}` (`ordinaryFP`).  The wrapped row at `k = a - 1` is excluded by the hypothesis
`hwrap`, which `ph:UM` supplies on the actual board.

* `mul_add_eq_iff`: `x r + y = q r + β` with both phases in `[0, r)` forces `x = q`, `y = β`.
* `coeffZ`: the coefficient of `u^n` for an integer `n`, zero below zero.
* `actual_pulse_crossing`: the live one-wave crossing at the base point.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

theorem mul_add_eq_iff {r x q y β : ℤ} (hr : 0 < r) (hy0 : 0 ≤ y) (hy : y < r) (hβ0 : 0 ≤ β)
    (hβ : β < r) : x * r + y = q * r + β ↔ x = q ∧ y = β := by
  constructor
  · intro h
    have h' : (x - q) * r = β - y := by linarith
    rcases lt_trichotomy (x - q) 0 with h1 | h1 | h1
    · have : (x - q) * r ≤ -r := by nlinarith
      omega
    · have hxq : x = q := by omega
      subst hxq
      exact ⟨rfl, by linarith⟩
    · have : r ≤ (x - q) * r := by nlinarith
      omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- The coefficient of `u^n` for an integer `n`, zero below zero. -/
noncomputable def coeffZ {K : Type*} [CommRing K] (n : ℤ) (f : K⟦X⟧) : K :=
  if n < 0 then 0 else coeff n.toNat f

variable {Kc K : Type*} [CommRing Kc] [Algebra ℚ Kc] [CommRing K] {k' : ℕ}
  {m : Type*} [Fintype m] [DecidableEq m]

/-- **The live one-wave crossing on the actual ordinary source.**  At the base point `ev`, a
numerator pulse `∂P = z^{(M - a) r + i}` varies the entry `(j, k₀)` of the compression of the
actual source by `-[k ≥ a] F_{j - k + a, i}`, where `j = jx j` and `k = ky k₀` are the coarse
blocks and `F_{n,i} = [u^n] Λ_{i - δ}`.  The hypotheses on the record `z^{k r} G` are those of
`pulse_entry`; `hwrap` excludes the wrapped row at `k = a - 1`. -/
theorem actual_pulse_crossing (ev : Kc →+* K) (d : Derivation ℚ Kc Kc) (P G Ginv : Kc⟦X⟧)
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
    (hneutral : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      ev (coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P) = 0)
    (hDu : IsUnit (fixedBlock (alphabet (P * Ginv)) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed (P * Ginv) M r v B₀ C₀).det) (j : m) :
    ev (d (compress (Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (jx j * r + s) (q.1.1.val * r + C₀ q.1.2))
        (Matrix.of fun (p : FixIdx M v B₀) k =>
          hEntry (P * Ginv) (p.1.1.val * r + B₀ p.1.2) (ky k * r + t))
        (actualFixed (P * Ginv) M r v B₀ C₀)⁻¹
        (Matrix.of fun j k => hEntry (P * Ginv) (Q + (jx j * r + s)) (ky k * r + t))
        (Matrix.of fun j (q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (Q + (jx j * r + s)) (q.1.1.val * r + C₀ q.1.2))
        (Matrix.of fun (p : FixIdx M v B₀) k =>
          hEntry (P * Ginv) (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t))
        (Matrix.of fun (p q : FixIdx M v B₀) =>
          hEntry (P * Ginv) (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2))
        j k₀))
      = -(if a ≤ ky k₀ then
          ev (coeffZ ((jx j : ℤ) + a - ky k₀) (ordinaryFP (alphabet (P * Ginv)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) i))
          else 0) := by
  classical
  have hr : (0 : ℤ) < r := by omega
  have hpe := pulse_entry ev d P G Ginv ((M - a) * r + i) hP hG hGinv (fun j => jx j * r + s)
    (fun p : FixIdx M v B₀ => p.1.1.val * r + B₀ p.1.2) (fun k => ky k * r + t)
    (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj Q (ky k₀ * r) k₀ hcoarse hYsrc hnull
    hY hneutral hD j
  refine (Eq.trans ?_ hpe).trans ?_
  · rfl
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

end SkewRibbonRecognition.Comparison
