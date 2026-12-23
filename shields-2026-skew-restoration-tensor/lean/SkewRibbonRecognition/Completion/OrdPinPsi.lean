-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinPsi.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinPsi.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinPsi.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# Specializing the letters of `Λ` to a normalized alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the left coframe is
invariant under a common nonzero scaling of the alphabet, so an alphabet with `h_0 ≠ 0` has the
coframe of its normalization `h_n / h_0`, which is the image of the letters of `Λ` under a ring map.

* `alphaPsi`, `alphaPsi_hh`, `cofaceGK_smul`, `cfK_smul`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Psi

variable {K : Type*} [Field K] [CharZero K]

/-- The ring map `Λ → K` sending `h_n` to `hk n / hk 0`. -/
noncomputable def alphaPsi (hk : ℤ → K) : Lambda →+* K :=
  (MvPolynomial.aeval (fun n : ℕ+ => hk (n : ℕ) / hk 0)).toRingHom

theorem alphaPsi_hh (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0) (h0 : hk 0 ≠ 0) (m : ℤ) :
    alphaPsi hk (hh m) = hk m / hk 0 := by
  by_cases hm : m < 0
  · simp [hh, hm, hneg m hm]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hm)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hh_zero, h0]
    · have hn0 : ¬ ((n : ℤ) < 0) := by omega
      simp only [hh, hn0, if_false, Int.toNat_natCast, hPos, dif_pos hn, alphaPsi]
      exact MvPolynomial.aeval_X (fun n : ℕ+ => hk (n : ℕ) / hk 0) ⟨n, hn⟩

omit [CharZero K] in
theorem jtK_smul (hk : ℤ → K) (c : K) {k : ℕ} (ξ ζ : Fin k → ℤ) :
    jtK (fun m => c * hk m) ξ ζ = c • jtK hk ξ ζ := by
  ext i j; simp [jtK]

theorem cofaceGK_smul (hk : ℤ → K) (c : K) (hc : c ≠ 0) {n : ℕ} (Q : Profile n) (j : Fin n) :
    cofaceGK (fun m => c * hk m) Q j = cofaceGK hk Q j := by
  unfold cofaceGK
  rw [jtK_smul]
  congr 1
  by_cases hu : IsUnit (jtK hk (properRows Q) (properCols Q)).det
  · letI : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul _ _ hu]
    have hv : (fun i => (fun m => c * hk m) (properRows Q i)) = c • fun i => hk (properRows Q i) := by
      ext i; simp
    rw [hv, Matrix.smul_mulVec, Matrix.mulVec_smul]
    simp [smul_smul, hc]
  · have hu0 : (jtK hk (properRows Q) (properCols Q)).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hu
    have hu' : ¬ IsUnit (c • jtK hk (properRows Q) (properCols Q)).det := by
      rw [Matrix.det_smul, hu0, mul_zero]; simp
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu']
    simp

theorem cfK_smul (hk : ℤ → K) (c : K) (hc : c ≠ 0) {n : ℕ} (P : Profile n) (x : ℤ) :
    cfK (fun m => c * hk m) P x = cfK hk P x := by
  unfold cfK
  simp only [cofaceGK_smul hk c hc]

/-- **The coframe of an alphabet is the coframe of the letters of `Λ` under `alphaPsi`.** -/
theorem cfK_eq_psi (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0) (h0 : hk 0 ≠ 0) {n : ℕ}
    (P : Profile n) (x : ℤ) :
    cfK (fun m => alphaPsi hk (hh m)) P x = cfK hk P x := by
  have : (fun m => alphaPsi hk (hh m)) = fun m => (hk 0)⁻¹ * hk m := by
    funext m; rw [alphaPsi_hh hk hneg h0, div_eq_inv_mul]
  rw [this]
  exact cfK_smul hk _ (inv_ne_zero h0) P x

end Psi

end SkewRibbonRecognition
