-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingBaselineCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingBaselineCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingBaselineCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.KeyedWaves
import SkewRibbonRecognition.Comparison.SourceChart

/-!
# The whole compression of an actual ordinary source, through the column record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `app:first-responses`, `ph:gradient`,
equation `ph:ordinary-baseline`: the returned monomial `R_ℓ z^{ℓ r + s}` of the whole chart meets
the actual source row `(ℓ + k - M - τ) r + β`, and its entire left coefficient is the row record
`L_β`.

For a point `H = P G⁻¹` of an actual ordinary source whose column record `z^{k r} G` kills the fixed
rows, `actualCompress_record_formula` is the exact formula
`(W K_Q U)_{j,k} = π_j - ∑_p (B D⁻¹)_{j p} π_p`, `π_N = [z^{N - k r}] P`, with the row record
`B D⁻¹` the left record `L` (`actual_rowRecord`).  No neutral cancellation and no base point
is used: the formula holds on the whole chart with the returned monomials present.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

set_option linter.unusedFintypeInType false

variable {K : Type*} [CommRing K] {k' : ℕ} {m : Type*} [Fintype m] [DecidableEq m]

/-- **The whole compression of an actual ordinary source.**  The entry `(j, k₀)` of the compression
of the source of `H = P G⁻¹` is the raised value of the numerator at the coarse row minus the row
record read against the raised values at the fixed rows. -/
theorem actualCompress_record_formula (H G P : K⟦X⟧) (hGP : G * H = P) (M r v s t : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v) (hvr : v < r)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (Q : ℕ)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P = 0) (j : m) :
    actualCompress H M r v s t B₀ C₀ jx ky Q j k₀
      = (if ky k₀ * r ≤ Q + (jx j * r + s) then coeff (Q + (jx j * r + s) - ky k₀ * r) P else 0)
        - ∑ p : FixIdx M v B₀,
            (if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
              (leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.1.2)
            else 0) *
            (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
              coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P else 0) := by
  classical
  set D := actualFixed H M r v B₀ C₀ with hDdef
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD
  set u : FixIdx M v B₀ → K := fun q => shiftCoeff G (ky k₀ * r) (q.1.1.val * r + C₀ q.1.2) with hu
  have hscol : ∀ N, hEntry H N (ky k₀ * r + t) +
      ∑ q : FixIdx M v B₀, hEntry H N (q.1.1.val * r + C₀ q.1.2) * u q
        = if ky k₀ * r ≤ N then coeff (N - ky k₀ * r) P else 0 := fun N => by
    have := sum_columns_shift G H (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj (ky k₀ * r) N k₀ hcoarse
      (fun m' _ h => hY m' h)
    rw [hGP] at this
    exact this
  have hnullu : ∀ p : FixIdx M v B₀,
      (Matrix.of fun (p : FixIdx M v B₀) k => hEntry H (p.1.1.val * r + B₀ p.1.2)
        (ky k * r + t)) p k₀ + ∑ q, D p q * u q = 0 := by
    intro p
    simp only [hDdef, actualFixed, Matrix.of_apply]
    rw [hscol]
    split_ifs with h
    · exact hnull p h
    · rfl
  unfold actualCompress
  rw [compress_record _ _ D D⁻¹ hDD _ _ _ _ j k₀ u hnullu
    (if ky k₀ * r ≤ Q + (jx j * r + s) then coeff (Q + (jx j * r + s) - ky k₀ * r) P else 0)
    (fun p => if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P else 0)
    (by simp only [Matrix.of_apply, hu]; exact hscol _)
    (fun p => by simp only [Matrix.of_apply, hu]; exact hscol _)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have := actual_rowRecord H M r v s B₀ C₀ hB hC hs hvr hlo hDu hD ⟨jx j, by
    have := hjx j; omega⟩ p
  refine Eq.trans rfl (this.trans ?_)
  simp only [Fin.le_def]


/-- **The returned monomials meet the actual source row.**  With `Q + β = (M + τ) r + s` and the
phases `β`, `b` below `r`, the raised fixed row `q r + b` minus the column record `k r` is the
returned position `s + ℓ r` exactly at `b = β`, `q + M + τ = k + ℓ`. -/
theorem returned_meets_row {Q M r s β τ q b k ℓ : ℕ} (hr : 0 < r) (hβ : β < r) (hb : b < r)
    (hQ : Q + β = (M + τ) * r + s) :
    Q + (q * r + b) = k * r + (s + ℓ * r) ↔ b = β ∧ q + M + τ = k + ℓ := by
  have key : Q + (q * r + b) = k * r + (s + ℓ * r) ↔
      ((M + τ + q : ℕ) : ℤ) * r + b = ((k + ℓ : ℕ) : ℤ) * r + β := by
    constructor
    · intro h
      have h' : ((Q + (q * r + b) : ℕ) : ℤ) = ((k * r + (s + ℓ * r) : ℕ) : ℤ) := by
        exact_mod_cast h
      have hQ' : (Q : ℤ) + β = (M + τ) * r + s := by exact_mod_cast hQ
      push_cast at h' ⊢
      nlinarith
    · intro h
      have hQ' : (Q : ℤ) + β = (M + τ) * r + s := by exact_mod_cast hQ
      have : ((Q + (q * r + b) : ℕ) : ℤ) = ((k * r + (s + ℓ * r) : ℕ) : ℤ) := by
        push_cast at h ⊢
        nlinarith
      exact_mod_cast this
  rw [key, mul_add_eq_iff (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hb)
    (by positivity) (by exact_mod_cast hβ)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by omega : M + τ + q = k + ℓ), by exact_mod_cast h1⟩


/-- The row record of the returned row, read at the single fixed row the returned monomial `R_ℓ`
meets.  The fixed row sits at the block `q = ℓ + k - M - τ` and the phase `β`. -/
theorem sum_fixed_returned (H : K⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (hBinj : Function.Injective B₀) (β τ k ℓ J : ℕ) (hkM : k + 1 ≤ M) (hℓ : ℓ ≤ M) :
    ∑ p : FixIdx M v B₀,
        (if p.1.1.val ≤ J then coeff (J - p.1.1.val)
          (leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.1.2) else 0) *
        (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k + ℓ then 1 else 0)
      = if M + τ ≤ ℓ + k ∧ ℓ + k - (M + τ) ≤ J then coeff (J - (ℓ + k - (M + τ)))
          (rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))
        else 0 := by
  classical
  by_cases hq : M + τ ≤ ℓ + k
  · by_cases hrow : ∃ i₀, B₀ i₀ = β
    · obtain ⟨i₀, hi₀⟩ := hrow
      have hq' : ℓ + k - (M + τ) < M + 1 := by omega
      set p₀ : FixIdx M v B₀ := ⟨(⟨ℓ + k - (M + τ), hq'⟩, i₀), Or.inl (by
        change ℓ + k - (M + τ) < M
        omega)⟩ with hp₀
      rw [Finset.sum_eq_single p₀]
      · have hrr : rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
            (β : ℤ) = leftRecord (alphabet H) r s (fun b => (B₀ b : ℤ))
              (fun c => (C₀ c : ℤ)) i₀ := by
          unfold rowRecordAt
          have hex : ∃ b, (B₀ b : ℤ) = (β : ℤ) := ⟨i₀, by rw [hi₀]⟩
          rw [dite_eq_left hex]
          have : hex.choose = i₀ := hBinj (by
            have h1 : (B₀ hex.choose : ℤ) = (β : ℤ) := hex.choose_spec
            have h2 : B₀ hex.choose = β := by exact_mod_cast h1
            rw [h2, hi₀])
          rw [this]
        have hc : B₀ p₀.1.2 = β ∧ p₀.1.1.val + M + τ = k + ℓ := ⟨hi₀, by simp only [hp₀]; omega⟩
        rw [ite_eq_left hc, mul_one, hrr]
        simp only [hp₀]
        by_cases hJ : ℓ + k - (M + τ) ≤ J
        · rw [ite_eq_left hJ, ite_eq_left ⟨hq, hJ⟩]
        · rw [ite_eq_right hJ, ite_eq_right (fun h => hJ h.2)]
      · intro p _ hne
        have hc : ¬ (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k + ℓ) := by
          rintro ⟨hb, hqq⟩
          apply hne
          have h1 : p.1.2 = i₀ := hBinj (hb.trans hi₀.symm)
          have h2 : p.1.1.val = ℓ + k - (M + τ) := by omega
          exact Subtype.ext (Prod.ext (Fin.ext h2) h1)
        rw [ite_eq_right hc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hrow
      rw [Finset.sum_eq_zero]
      · have : rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ)
            = 0 := by
          unfold rowRecordAt
          rw [dite_eq_right]
          rintro ⟨b, hb⟩
          have h2 : B₀ b = β := by
            have h3 : (B₀ b : ℤ) = (β : ℤ) := hb
            exact_mod_cast h3
          exact hrow b h2
        rw [this]
        simp
      · intro p _
        have hc : ¬ (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k + ℓ) := fun h => hrow _ h.1
        rw [ite_eq_right hc, mul_zero]
  · rw [Finset.sum_eq_zero, ite_eq_right (fun h => hq h.1)]
    intro p _
    have hc : ¬ (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = k + ℓ) := by
      rintro ⟨-, hqq⟩
      omega
    rw [ite_eq_right hc, mul_zero]


/-- **`ph:ordinary-baseline`, one entry.**  On the whole chart `P = P_n + z^s (R(z^r) - R_0)` the
compression entry `(j, k)` is minus the returned coefficients read against the row record `T = L_β`:
`(W K_Q U)_{j,k} = -∑_{ℓ = 1}^{M} R_ℓ T_{j + M + τ - k - ℓ}`, the terms with `0 ≤ k + ℓ - M - τ`
and `k + ℓ - M - τ ≤ j`.  The neutral numerator `P_n` vanishes at the coarse row and at every raised
fixed row the column record meets, and `β` is the phase of the returned row,
`Q + β = (M + τ) r + s`, `β ≠ s`. -/
theorem actualCompress_returned (H G Pn : K⟦X⟧) (R : ℕ → K) (M r v s t : ℕ)
    (B₀ C₀ : Fin k' → ℕ) (hr : 0 < r) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hGP : G * H = Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧))
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (hky : ∀ k, ky k + 1 ≤ M) (Q β τ : ℕ) (hβ : β < r) (hQβ : Q + β = (M + τ) * r + s)
    (hsβ : s ≠ β)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m)
    (hcoarse : ∀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r)
        (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧)) = 0)
    (hcn : ∀ j, ky k₀ * r ≤ Q + (jx j * r + s) → coeff (Q + (jx j * r + s) - ky k₀ * r) Pn = 0)
    (hfn : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) Pn = 0) (j : m) :
    actualCompress H M r v s t B₀ C₀ jx ky Q j k₀
      = -∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
          (if M + τ ≤ ℓ + ky k₀ ∧ ℓ + ky k₀ - (M + τ) ≤ jx j then
            coeff (jx j - (ℓ + ky k₀ - (M + τ)))
              (rowRecordAt (alphabet H) r s (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) (β : ℤ))
          else 0) := by
  classical
  rw [actualCompress_record_formula H G _ hGP M r v s t B₀ C₀ hB hC hs hvr hlo hDu hD jx ky hjx Q
    hinj k₀ hcoarse hY hnull j]
  have hcoef : ∀ e : ℕ, coeff e (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧))
      = coeff e Pn + ∑ ℓ ∈ Finset.Icc 1 M, if e = s + ℓ * r then R ℓ else 0 := fun e => by
    rw [map_add, Polynomial.coeff_coe, coeff_returnedShift]
  -- the coarse raised row
  have hcoarseZero : (if ky k₀ * r ≤ Q + (jx j * r + s) then
      coeff (Q + (jx j * r + s) - ky k₀ * r) (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧))
      else 0) = 0 := by
    split_ifs with h
    · rw [hcoef, hcn j h, zero_add]
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      refine ite_eq_right_iff.mpr fun he => ?_
      exfalso
      have : Q + (jx j * r + s) = ky k₀ * r + (s + ℓ * r) := by omega
      exact hsβ ((returned_meets_row hr hβ (by omega) hQβ).mp this).1
    · rfl
  rw [hcoarseZero, zero_sub]
  congr 1
  have hfix : ∀ p : FixIdx M v B₀, (if ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) then
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r)
        (Pn + ((returnedShift M r s R : Polynomial K) : K⟦X⟧)) else 0)
      = ∑ ℓ ∈ Finset.Icc 1 M, R ℓ *
          (if B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ then 1 else 0) := by
    intro p
    have hb := hB p.1.2
    have hiff : ∀ ℓ, (Q + (p.1.1.val * r + B₀ p.1.2) = ky k₀ * r + (s + ℓ * r)) ↔
        (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ) := fun ℓ =>
      returned_meets_row hr hβ hb hQβ
    by_cases h : ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2)
    · rw [ite_eq_left h, hcoef, hfn p h, zero_add]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases hc : B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ
      · rw [ite_eq_left hc, mul_one, ite_eq_left]
        have := (hiff ℓ).mpr hc
        omega
      · rw [ite_eq_right hc, mul_zero, ite_eq_right]
        intro he
        exact hc ((hiff ℓ).mp (by omega))
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun ℓ _ => ?_
      have hc : ¬ (B₀ p.1.2 = β ∧ p.1.1.val + M + τ = ky k₀ + ℓ) := fun hc => h (by
        have := (hiff ℓ).mpr hc
        omega)
      rw [ite_eq_right hc, mul_zero]
  simp only [hfix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓM := (Finset.mem_Icc.mp hℓ).2
  have := sum_fixed_returned H M r v s B₀ C₀ hBinj β τ (ky k₀) ℓ (jx j) (hky k₀) hℓM
  rw [mul_comm (R ℓ), ← this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring


/-! ### The fixed block of the whole chart is that of the neutral chart -/

/-- The actual fixed matrix is block lower triangular in the block index, and its diagonal blocks
read only the coefficients of `H` below `r`: two series agreeing below `r` have the same actual
fixed determinant. -/
theorem actualFixed_det_congr (H H' : K⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (hB : ∀ b, B₀ b < r) (hH : ∀ n, n < r → coeff n H = coeff n H') :
    (actualFixed H M r v B₀ C₀).det = (actualFixed H' M r v B₀ C₀).det := by
  classical
  have hbt : ∀ G : K⟦X⟧, Matrix.BlockTriangular (Matrix.transpose (actualFixed G M r v B₀ C₀))
      (fun p : FixIdx M v B₀ => p.1.1) := fun G i j hji => by
    rw [Matrix.transpose_apply]
    simp only [actualFixed, Matrix.of_apply, hEntry]
    refine ite_eq_right fun h => absurd h ?_
    have h1 : j.1.1.val * r + r ≤ i.1.1.val * r := by
      have := Nat.mul_le_mul_right r (show j.1.1.val + 1 ≤ i.1.1.val from hji)
      rwa [add_mul, one_mul] at this
    have := hB j.1.2
    omega
  rw [← Matrix.det_transpose, (hbt H).det, ← Matrix.det_transpose (actualFixed H' M r v B₀ C₀),
    (hbt H').det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext p q
  have hpq : p.1.1.1 = q.1.1.1 := p.2.trans q.2.symm
  have hb := hB q.1.1.2
  change hEntry H (q.1.1.1.val * r + B₀ q.1.1.2) (p.1.1.1.val * r + C₀ p.1.1.2)
    = hEntry H' (q.1.1.1.val * r + B₀ q.1.1.2) (p.1.1.1.val * r + C₀ p.1.1.2)
  rw [← hpq]
  simp only [hEntry]
  split_ifs with h
  · refine hH _ ?_
    omega
  · rfl


/-- The fixed block `D(u)` has a unit determinant exactly when its constant term does, and the
constant term reads the coefficients of `H` below `r` only. -/
theorem fixedBlock_isUnit_congr (H H' : K⟦X⟧) (r : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (hB : ∀ b, B₀ b < r) (hH : ∀ n, n < r → coeff n H = coeff n H')
    (h : IsUnit (fixedBlock (alphabet H') r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det) :
    IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det := by
  classical
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det] at h
  have e : ∀ G : K⟦X⟧, (PowerSeries.constantCoeff (R := K)).mapMatrix
      (fixedBlock (alphabet G) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))) =
      Matrix.of fun i j => alphabet G ((B₀ i : ℤ) - C₀ j) := fun G => by
    ext i j
    simp [fixedBlock, respSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [e] at h ⊢
  convert h using 3
  ext i j
  simp only [alphabet]
  split_ifs with h1
  · have := hB i
    exact hH _ (by omega)
  · rfl

/-- The returned part `z^s (R(z^r) - R_0)` has no coefficient below `s + r`. -/
theorem coeff_returnedShift_lt (M r s : ℕ) (R : ℕ → K) {n : ℕ} (hn : n < s + r) :
    ((returnedShift M r s R : Polynomial K) : K⟦X⟧).coeff n = 0 := by
  rw [Polynomial.coeff_coe]
  refine coeff_returnedShift_of_not M r s R fun j hj => ?_
  have := (Finset.mem_Icc.mp hj).1
  have : r ≤ j * r := Nat.le_mul_of_pos_left r this
  omega

/-- A series of order `≥ s + r` times anything has no coefficient below `s + r`. -/
theorem coeff_mul_lt_of_coeff_lt (A B : K⟦X⟧) {N n : ℕ} (hA : ∀ i, i < N → coeff i A = 0)
    (hn : n < N) : coeff n (A * B) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hA p.1 (by omega), zero_mul]

end SkewRibbonRecognition.Comparison
