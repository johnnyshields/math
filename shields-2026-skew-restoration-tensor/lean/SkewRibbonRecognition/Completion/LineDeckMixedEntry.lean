-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckMixedEntry.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckMixedEntry.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckMixedEntry.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Waves
import SkewRibbonRecognition.Comparison.LandingMixed3Row

/-!
# The mixed compression entry against the compression of the square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (mixed case) and the
proof of `ph:finite-block` at a mixed finer: the rows of the mixed source are all fixed, the coarse
rows are the baseline columns `j r + s`, and the compression of the square baseline `D` against
the coarse columns `T` is `D⁻¹ (T_Q - D_Q D⁻¹ T)` (`mixedCompress`).

* `mixedEntry_eq_mixedCompress`: `mixedEntry` at the coarse block `jx j` and the coarse column
  `ky k` is the entry of `mixedCompress` at the baseline row `(jx j, σ)` and the column `k`, for a
  null column record `T p k + ∑_q D p q u_q = 0` with `u_q = [z^{y_q}] (z^c G)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {Kc : Type*} [CommRing Kc] [Algebra ℚ Kc] {k' : ℕ} {m : Type*} [Fintype m]
  [DecidableEq m]

/-- The coarse columns `T`: the source entries at the fixed rows and the coarse columns
`ky k · r + t`. -/
noncomputable def mixedCoarseCols (H : Kc⟦X⟧) (M r v t : ℕ) (B₀ : Fin k' → ℕ) (ky : m → ℕ) :
    Matrix (FixIdx M v B₀) m Kc :=
  Matrix.of fun p k => hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t)

/-- The raised coarse columns `T_Q`. -/
noncomputable def mixedCoarseColsQ (H : Kc⟦X⟧) (M r v t : ℕ) (B₀ : Fin k' → ℕ) (ky : m → ℕ)
    (Q : ℕ) : Matrix (FixIdx M v B₀) m Kc :=
  Matrix.of fun p k => hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (ky k * r + t)

/-- The raised fixed block `D_Q`. -/
noncomputable def mixedFixedQ (H : Kc⟦X⟧) (M r v : ℕ) (B₀ C₀ : Fin k' → ℕ) (Q : ℕ) :
    Matrix (FixIdx M v B₀) (FixIdx M v B₀) Kc :=
  Matrix.of fun p q =>
    hEntry H (Q + (p.1.1.val * r + B₀ p.1.2)) (q.1.1.val * r + C₀ q.1.2)

/-- **`mixedEntry` is the entry of the compression of the square baseline.**  Given the unit
hypotheses of `mixed_rowRecord` and a null column record `u` for each coarse column, the entry of
`mixedEntry` at the coarse block `jx j` is the entry of `D⁻¹ (T_Q - D_Q D⁻¹ T)` at the baseline row
`(jx j, σ)`. -/
theorem mixedEntry_eq_mixedCompress (H G : Kc⟦X⟧) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hσ : C₀ σ ≤ v)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hDu : IsUnit (fixedBlock (alphabet H) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hDp : IsUnit (actualFixed H M r v B₀ C₀).det) (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (Q : ℕ)
    (hnull : ∀ (p : FixIdx M v B₀) (k : m), hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t) +
      ∑ q : FixIdx M v B₀, actualFixed H M r v B₀ C₀ p q *
        shiftCoeff G (ky k * r) (q.1.1.val * r + C₀ q.1.2) = 0)
    (j k : m) :
    mixedEntry H G M r v t B₀ C₀ σ jx ky Q j k =
      mixedCompress (actualFixed H M r v B₀ C₀)⁻¹ (mixedFixedQ H M r v B₀ C₀ Q)
        (mixedCoarseCols H M r v t B₀ ky) (mixedCoarseColsQ H M r v t B₀ ky Q)
        ⟨(⟨jx j, Nat.lt_succ_of_le (hjx j)⟩, σ), Or.inr ((hlo σ).mpr hσ)⟩ k := by
  classical
  set a : FixIdx M v B₀ := ⟨(⟨jx j, Nat.lt_succ_of_le (hjx j)⟩, σ), Or.inr ((hlo σ).mpr hσ)⟩ with ha
  have hD : (actualFixed H M r v B₀ C₀)⁻¹ * actualFixed H M r v B₀ C₀ = 1 :=
    Matrix.nonsing_inv_mul _ hDp
  have hrec := mixedCompress_record (actualFixed H M r v B₀ C₀)
    (actualFixed H M r v B₀ C₀)⁻¹ (mixedFixedQ H M r v B₀ C₀ Q)
    (mixedCoarseCols H M r v t B₀ ky) (mixedCoarseColsQ H M r v t B₀ ky Q) hD k
    (fun q => shiftCoeff G (ky k * r) (q.1.1.val * r + C₀ q.1.2)) (fun p => hnull p k) a
  rw [hrec]
  unfold mixedEntry
  refine Finset.sum_congr rfl fun p _ => ?_
  have hrow := mixed_rowRecord H M r v B₀ C₀ σ hB hC hσ hlo hDu hDp
    ⟨jx j, Nat.lt_succ_of_le (hjx j)⟩ p
  have hsel : (mixedCoarseRow (K := Kc) M v B₀ σ * (actualFixed H M r v B₀ C₀)⁻¹)
      ⟨jx j, Nat.lt_succ_of_le (hjx j)⟩ p = (actualFixed H M r v B₀ C₀)⁻¹ a p := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [mixedCoarseRow, ha]
    · intro q _ hq
      simp only [mixedCoarseRow, Matrix.of_apply]
      rw [if_neg (fun h => hq (Subtype.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [← hsel, hrow]
  congr 1

/-- **The null column record of the mixed chart**, from the support facts of the wave chart.  If
`G H = P`, the coarse columns are pointed (`hcoarse`), the support of `G` shifted by the record
lies in the source columns (`hY`), the source columns are distinct, and `P` has no coefficient at
the fixed rows shifted by the record (`hfix`), then the column record annihilates the fixed rows. -/
theorem mixed_hnull (H G P : Kc⟦X⟧) (hGP : G * H = P) (M r v t : ℕ) (B₀ C₀ : Fin k' → ℕ)
    (ky : m → ℕ)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hcoarse : ∀ k₀ k, shiftCoeff G (ky k₀ * r) (ky k * r + t) = if k = k₀ then 1 else 0)
    (hY : ∀ k₀ m', coeff m' G ≠ 0 → ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + m')
    (hfix : ∀ k₀ (p : FixIdx M v B₀), ky k₀ * r ≤ p.1.1.val * r + B₀ p.1.2 →
      coeff (p.1.1.val * r + B₀ p.1.2 - ky k₀ * r) P = 0)
    (p : FixIdx M v B₀) (k : m) :
    hEntry H (p.1.1.val * r + B₀ p.1.2) (ky k * r + t) +
      ∑ q : FixIdx M v B₀, actualFixed H M r v B₀ C₀ p q *
        shiftCoeff G (ky k * r) (q.1.1.val * r + C₀ q.1.2) = 0 := by
  have h := ev_rawRaised_zero (RingHom.id Kc) G H P hGP (fun k => ky k * r + t)
    (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) hinj (ky k * r) k (hcoarse k)
    (fun m' hm => by
      rw [PowerSeries.map_id] at hm
      exact hY k m' hm) (p.1.1.val * r + B₀ p.1.2)
    (fun hle => by rw [RingHom.id_apply]; exact hfix k p hle)
  rw [RingHom.id_apply] at h
  exact h

end SkewRibbonRecognition.Comparison
