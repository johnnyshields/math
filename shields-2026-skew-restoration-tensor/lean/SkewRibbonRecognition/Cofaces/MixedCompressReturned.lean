-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedCompressReturned.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedCompressReturned.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedCompressReturned.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.MixedCompressRecord
import SkewRibbonRecognition.Comparison.MixedReindex
import SkewRibbonRecognition.Cofaces.MixedF0Zero

/-!
# The mixed compression entry is the contact residual against the returned coefficients

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` and
`ph:ordinary-gradient`, at a mixed finer: the keyed compression entry `(j, k₀)` of the whole chart
is `∑_ℓ R_ℓ [ℓ + k₀ > M] [u^{J + M + τ - k₀ - ℓ}] Θ_β`, `J = jx j`, the sum over the returned
monomials beyond the source, with `Θ_β = ℓ ℋ_{B₀ - β}` the contact residual of the whole alphabet.

* `clipSeries`, `coeff_clipSeries_mul`.
* `mixedActualCompress_returned`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K]

/-- The returned monomials `R_ℓ z^{ℓ r + s}` that fall beyond the source of the column record
`k₀`: those with `ℓ + k₀ > M`. -/
noncomputable def clipSeries (R : ℕ → K) (M r s k₀ : ℕ) : K⟦X⟧ :=
  ∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + k₀),
    PowerSeries.C (R ℓ) * PowerSeries.X ^ (ℓ * r + s)

theorem coeff_clipSeries_mul (R : ℕ → K) (M r s k₀ : ℕ) (H : K⟦X⟧) (n : ℕ) :
    coeff n (clipSeries R M r s k₀ * H) =
      ∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + k₀), R ℓ * hEntry H n (ℓ * r + s) := by
  unfold clipSeries
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  unfold hEntry
  rfl

theorem coeff_clipSeries (R : ℕ → K) (M r s k₀ n : ℕ) :
    coeff n (clipSeries R M r s k₀) =
      ∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + k₀), if n = ℓ * r + s then R ℓ else 0 := by
  unfold clipSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [PowerSeries.coeff_C_mul_X_pow]

/-- **The clipped monomials never sit on a coarse column.** The coarse columns `k r + t` have
phase `t`, the returned monomials phase `s ≠ t`. -/
theorem shiftCoeff_clipSeries_coarse (R : ℕ → K) (M r s t k₀ c k : ℕ) (hs : s < r) (ht : t < r)
    (hts : t ≠ s) : shiftCoeff (clipSeries R M r s k₀) (c * r) (k * r + t) = 0 := by
  unfold shiftCoeff
  by_cases hle : c * r ≤ k * r + t
  · rw [if_pos hle, coeff_clipSeries]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [if_neg]
    intro h
    have hck : c ≤ k := by
      by_contra hh
      have : (k + 1) * r ≤ c * r := Nat.mul_le_mul_right r (by omega)
      rw [add_mul] at this
      omega
    obtain ⟨d, rfl⟩ : ∃ d, k = c + d := ⟨k - c, by omega⟩
    have e : (c + d) * r + t - c * r = d * r + t := by rw [add_mul]; omega
    rw [e] at h
    have h1 : d * r + t = ℓ * r + s := h
    have hdl : d = ℓ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : (d + 1) * r ≤ ℓ * r := Nat.mul_le_mul_right r (by omega)
        rw [add_mul] at this
        omega
      · have : (ℓ + 1) * r ≤ d * r := Nat.mul_le_mul_right r (by omega)
        rw [add_mul] at this
        omega
    subst hdl
    exact hts (by omega)
  · rw [if_neg hle]

variable {k' : ℕ}

/-- **One returned monomial against the row record.** -/
theorem inner_sum_returned (H : K⟦X⟧) (M r v s : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1)
    (hQβ : Q + β = (M + τ) * r + s) (k₀ ℓ J : ℕ) (hkℓ : M + τ ≤ ℓ + k₀) (hJ : J ≤ M)
    (hk : k₀ + 1 ≤ M)
    (hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0) :
    ∑ p : FixIdx M v B₀,
        (if p.1.1.val ≤ J then coeff (J - p.1.1.val)
          (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0) *
        hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - k₀ * r) (ℓ * r + s)
      = if k₀ + ℓ ≤ J + (M + τ) then coeff (J + (M + τ) - (k₀ + ℓ))
          (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
        else 0 := by
  classical
  set h := alphabet H with hh
  have hneg : ∀ m : ℤ, m < 0 → h m = 0 := fun m hm => alphabet_neg H hm
  set N : ℤ := (M : ℤ) + τ - k₀ - ℓ with hN
  have hN0 : N ≤ 0 := by omega
  have hQ' : (Q : ℤ) + β = ((M : ℤ) + τ) * r + s := by exact_mod_cast hQβ
  have hkr : ((k₀ : ℤ) + 1) * r ≤ M * r := by
    have : (k₀ : ℤ) + 1 ≤ M := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  -- the letters of block `b`
  set g : Fin k' → ℕ → K := fun b n => h ((n : ℤ) * r + ((B₀ b : ℤ) - β)) with hg
  set ell : Fin k' → PowerSeries K := fun b => mixedEll h r (fun b => (B₀ b : ℤ))
    (fun c => (C₀ c : ℤ)) σ b with hell
  -- one term
  have hterm : ∀ (j' : ℕ) (b : Fin k'),
      hEntry H (Q + (j' * r + B₀ b) - k₀ * r) (ℓ * r + s) = shiftedLetter (g b) (N + j') := by
    intro j' b
    have hle : k₀ * r ≤ Q + (j' * r + B₀ b) := by
      have h1 : ((k₀ : ℤ) * r) ≤ Q + ((j' : ℤ) * r + B₀ b) := by
        have : (0 : ℤ) ≤ (j' : ℤ) * r := by positivity
        have : (0 : ℤ) ≤ (B₀ b : ℤ) := by positivity
        have : (0 : ℤ) ≤ (τ : ℤ) * r := by positivity
        have : (β : ℤ) < r := by exact_mod_cast hβ
        nlinarith
      exact_mod_cast h1
    have key : (((Q + (j' * r + B₀ b) - k₀ * r : ℕ) : ℤ) - ((ℓ * r + s : ℕ) : ℤ)) =
        (N + j') * r + ((B₀ b : ℤ) - β) := by
      rw [Nat.cast_sub hle]
      push_cast
      rw [hN]
      nlinarith
    rw [hEntry_eq_alphabet, key]
    unfold shiftedLetter
    by_cases hnn : 0 ≤ N + (j' : ℤ)
    · rw [if_pos hnn, hg]
      simp only
      rw [Int.toNat_of_nonneg hnn]
    · rw [if_neg hnn]
      apply hneg
      have : N + (j' : ℤ) ≤ -1 := by omega
      have h2 : ((B₀ b : ℤ)) < r := by exact_mod_cast hB b
      have h3 : (0 : ℤ) ≤ β := by positivity
      nlinarith
  -- extend the sum over retained indices to all indices
  set T : ℕ → Fin k' → K := fun j' b =>
    (if j' ≤ J then coeff (J - j') (ell b) else 0) * shiftedLetter (g b) (N + j') with hT
  have hsum1 : (∑ p : FixIdx M v B₀,
        (if p.1.1.val ≤ J then coeff (J - p.1.1.val)
          (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0) *
        hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - k₀ * r) (ℓ * r + s))
      = ∑ q : Fin (M + 1) × Fin k', T q.1.val q.2 := by
    have hz : ∀ q : Fin (M + 1) × Fin k', ¬ Retained M v B₀ q → T q.1.val q.2 = 0 := by
      intro q hq
      simp only [Retained, not_or, not_lt, not_le] at hq
      obtain ⟨h1, h2⟩ := hq
      have hqM : q.1.val = M := by have := q.1.isLt; omega
      simp only [hT]
      by_cases hJq : q.1.val ≤ J
      · have : J - q.1.val = 0 := by omega
        rw [if_pos hJq, this, hell0 q.2 h2, zero_mul]
      · rw [if_neg hJq, zero_mul]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun q : Fin (M + 1) × Fin k' => Retained M v B₀ q)
      (fun q => T q.1.val q.2)]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {q : Fin (M + 1) × Fin k' // ¬ Retained M v B₀ q}))
      (fun q _ => hz q.1 q.2), add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hterm]
  rw [hsum1, Fintype.sum_prod_type]
  rw [show (∑ j' : Fin (M + 1), ∑ b : Fin k', T j'.val b) =
      ∑ j' ∈ Finset.range (M + 1), ∑ b : Fin k', T j' b from
    Fin.sum_univ_eq_sum_range (fun j' => ∑ b : Fin k', T j' b) (M + 1)]
  rw [Finset.sum_comm]
  have hblock : ∀ b : Fin k', ∑ j' ∈ Finset.range (M + 1), T j' b =
      if 0 ≤ (J : ℤ) + N then ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((J : ℤ) + N).toNat,
        coeff x.1 (ell b) * g b x.2 else 0 :=
    fun b => by
      rw [← block_sum_eq_antidiagonal (fun i => coeff i (ell b)) (g b) M J N hJ hN0]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [hT]
      split_ifs <;> simp
  simp only [hblock]
  have hcond : (0 ≤ (J : ℤ) + N) ↔ k₀ + ℓ ≤ J + (M + τ) := by omega
  by_cases hc : 0 ≤ (J : ℤ) + N
  · rw [if_pos (hcond.mp hc)]
    simp only [if_pos hc]
    unfold mixedTheta
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [PowerSeries.coeff_mul]
    have e : J + (M + τ) - (k₀ + ℓ) = ((J : ℤ) + N).toNat := by omega
    rw [e]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg, respSeries, coeff_mk, hell]
  · rw [if_neg (fun h' => hc (hcond.mpr h'))]
    simp only [if_neg hc]
    simp

/-- **The mixed baseline, one entry (`ph:ordinary-baseline`, mixed).** -/
theorem mixedActualCompress_returned {m : Type*} [Fintype m] [DecidableEq m]
    (H G P : K⟦X⟧) (R : ℕ → K) (hGP : G * H = P) (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (σ : Fin k') (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v) (hσB : B₀ σ ≤ v)
    (hvr : v < r) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M)
    (Q β τ : ℕ) (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (M + τ) * r + s)
    (hell0 : ∀ b, v < B₀ b → coeff 0 (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ)) σ b) = 0)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2))) (k₀ : m) (hk : ky k₀ + 1 ≤ M)
    (hcoarse : ∀ k, shiftCoeff (G + clipSeries R M r s (ky k₀)) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0)
    (hY : ∀ N m', ky k₀ * r + m' ≤ N → coeff m' (G + clipSeries R M r s (ky k₀)) ≠ 0 →
      ∃ z, colVal (fun k => ky k * r + t)
        (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hnull : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) (P + clipSeries R M r s (ky k₀) * H) = 0)
    (hP : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) →
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) P = 0) (j : m) :
    mixedActualCompress H M r v t B₀ C₀ σ jx ky Q j k₀
      = ∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          (if ky k₀ + ℓ ≤ jx j + (M + τ) then coeff (jx j + (M + τ) - (ky k₀ + ℓ))
            (mixedTheta (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β : ℤ))
          else 0) := by
  classical
  have hjxM := hjx j
  rw [mixedActualCompress_record H G (clipSeries R M r s (ky k₀)) P hGP M r v t B₀ C₀ σ hσB hD
    jx ky hjx Q hinj k₀ hcoarse hY hnull j]
  have hr0 : (0 : ℤ) < r := by exact_mod_cast (by omega : 0 < r)
  have hle : ∀ p : FixIdx M v B₀, ky k₀ * r ≤ Q + (p.1.1.val * r + B₀ p.1.2) := by
    intro p
    have hQ' : (Q : ℤ) + β = ((M : ℤ) + τ) * r + s := by exact_mod_cast hQβ
    have hkr : ((ky k₀ : ℤ) + 1) * r ≤ M * r := by
      have : (ky k₀ : ℤ) + 1 ≤ M := by exact_mod_cast hk
      exact mul_le_mul_of_nonneg_right this hr0.le
    have h1 : ((ky k₀ : ℤ) * r) ≤ Q + ((p.1.1.val : ℤ) * r + B₀ p.1.2) := by
      have : (0 : ℤ) ≤ (p.1.1.val : ℤ) * r := by positivity
      have : (0 : ℤ) ≤ (B₀ p.1.2 : ℤ) := by positivity
      have : (0 : ℤ) ≤ (τ : ℤ) * r := by positivity
      have : (β : ℤ) < r := by exact_mod_cast hβ
      nlinarith
    exact_mod_cast h1
  have hrowD : ∀ p : FixIdx M v B₀,
      (actualFixed H M r v B₀ C₀)⁻¹
        ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩ p =
      if p.1.1.val ≤ jx j then coeff (jx j - p.1.1.val)
        (mixedEll (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ p.1.2) else 0 := by
    intro p
    have h1 := mixed_rowRecord (K := K) H M r v B₀ C₀ σ hB hC hσ hlo hDu hD ⟨jx j, by omega⟩ p
    have h2 : (mixedCoarseRow (K := K) M v B₀ σ * (actualFixed H M r v B₀ C₀)⁻¹)
        ⟨jx j, by omega⟩ p = (actualFixed H M r v B₀ C₀)⁻¹
          ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩ p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨(⟨jx j, by omega⟩, σ), Or.inr hσB⟩]
      · simp [mixedCoarseRow]
      · intro q _ hq
        simp only [mixedCoarseRow, Matrix.of_apply]
        rw [if_neg (fun h => hq (Subtype.ext h)), zero_mul]
      · simp
    rw [← h2, h1]
    simp only [Fin.le_def]
  simp only [hrowD, if_pos (hle _)]
  have hS : ∀ p : FixIdx M v B₀,
      coeff (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (P + clipSeries R M r s (ky k₀) * H)
      = ∑ ℓ ∈ (Finset.Icc 1 M).filter (fun ℓ => M < ℓ + ky k₀), R ℓ *
          hEntry H (Q + (p.1.1.val * r + B₀ p.1.2) - ky k₀ * r) (ℓ * r + s) := by
    intro p
    rw [map_add, hP p (hle p), zero_add, coeff_clipSeries_mul]
  simp only [hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' := Finset.mem_filter.mp hℓ
  have hinner := inner_sum_returned H M r v s B₀ C₀ σ hB Q β τ hβ hτ hQβ (ky k₀) ℓ (jx j)
    (by omega) hjxM hk hell0
  rw [← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end SkewRibbonRecognition
