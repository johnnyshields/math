/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/StripMixed.lean (neutral strip)
import SkewRestorationClock.Domino.MixedMod
import SkewRestorationClock.Domino.SkewOrder

/-!
# The mixed identity for the four strip projections

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `eq:mixed`).

`motMat` is linear over `K`, additive, and `motMat P (z^p f) = t · motMat P f`.  For four strips of
Schur-equal profiles the sum `Σ ± motMat P_k f` has all entries divisible by `t²` for `f = z^l`,
`1 ≤ l`, by differentiating the period-sum identity in the direction `∂𝓗 = 𝓗 z^l`
(`cycProj_matD_motion`), for `f = 1` because each `P_k 1` is a scalar and `P_k` is idempotent, and
hence for every `f`.  With `mixed_mod` this gives the mixed identity modulo `t²`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {K : Type*} [Field K] {p : ℕ}

theorem phaseMat_X_pow_mul (g : K⟦X⟧) :
    phaseMat p ((X : K⟦X⟧) ^ p * g) = (X : K⟦X⟧) • phaseMat p g := by
  ext j i n
  simp only [Matrix.smul_apply, smul_eq_mul, coeff_phaseMat, coeff_X_pow_mul']
  have hj := j.2
  cases n with
  | zero =>
    simp only [coeff_zero_X_mul]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
  | succ m =>
    rw [coeff_succ_X_mul, coeff_phaseMat, Nat.succ_mul]
    by_cases h : (i : ℕ) ≤ m * p + j
    · have h1 : (i : ℕ) ≤ m * p + p + j := by omega
      have h2 : p ≤ m * p + p + j - i := by omega
      have e : m * p + p + j - i - p = m * p + j - i := by omega
      simp only [h1, h2, h, ite_true, e]
    · have h2 : ¬ p ≤ m * p + p + j - i := by omega
      simp only [h, h2, ite_false, ite_self]

theorem phaseMat_C_mul (c : K) (g : K⟦X⟧) :
    phaseMat p (C c * g) = (C c : K⟦X⟧) • phaseMat p g := by
  ext j i n
  simp only [Matrix.smul_apply, smul_eq_mul, coeff_phaseMat, coeff_C_mul]
  split_ifs <;> simp

theorem phaseVec_C_mul (c : K) (f : K⟦X⟧) :
    phaseVec p (C c * f) = (C c : K⟦X⟧) • phaseVec p f := by
  funext i
  ext n
  simp [phaseVec, coeff_phase, coeff_C_mul]

theorem ofPhases_C_smul (c : K) (v : Fin p → K⟦X⟧) :
    ofPhases p ((C c : K⟦X⟧) • v) = C c * ofPhases p v := by
  ext d
  simp only [ofPhases, coeff_mk, coeff_C_mul]
  split_ifs <;> simp

theorem cycApply_C_mul (P : Matrix (Fin p) (Fin p) K⟦X⟧) (c : K) (f : K⟦X⟧) :
    cycApply P (C c * f) = C c * cycApply P f := by
  unfold cycApply
  rw [phaseVec_C_mul, Matrix.mulVec_smul, ofPhases_C_smul]

theorem motMat_add (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f g : K⟦X⟧) :
    motMat P (f + g) = motMat P f + motMat P g := by
  unfold motMat
  rw [cycApply_arg_add, phaseMat_add, phaseMat_add]
  noncomm_ring

theorem motMat_zero (P : Matrix (Fin p) (Fin p) K⟦X⟧) : motMat P 0 = 0 := by
  have := motMat_add P 0 0
  rw [add_zero] at this
  simpa using this

theorem motMat_C_mul (P : Matrix (Fin p) (Fin p) K⟦X⟧) (c : K) (f : K⟦X⟧) :
    motMat P (C c * f) = (C c : K⟦X⟧) • motMat P f := by
  unfold motMat
  rw [cycApply_C_mul, phaseMat_C_mul, phaseMat_C_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]

theorem motMat_X_pow_mul (hp : 0 < p) (P : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    motMat P (X ^ p * f) = (X : K⟦X⟧) • motMat P f := by
  unfold motMat
  rw [cycApply_X_pow_mul hp, phaseMat_X_pow_mul, phaseMat_X_pow_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]

theorem Dvd2.smul_X {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) : Dvd2 ((X : K⟦X⟧) • M) :=
  fun j i => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_left (hM j i) _

theorem Dvd2.smul_C {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) (c : K) :
    Dvd2 ((C c : K⟦X⟧) • M) := fun j i => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact Dvd.dvd.mul_left (hM j i) _

/-- The motion sum for four matrices. -/
noncomputable def motSum (P1 P2 P3 P4 : Matrix (Fin p) (Fin p) K⟦X⟧) (f : K⟦X⟧) :
    Matrix (Fin p) (Fin p) K⟦X⟧ :=
  (motMat P1 f + motMat P2 f) - (motMat P3 f + motMat P4 f)

section Extension

variable (hp : 0 < p) (P1 P2 P3 P4 : Matrix (Fin p) (Fin p) K⟦X⟧)

include hp

omit hp in
theorem motSum_add (f g : K⟦X⟧) :
    motSum P1 P2 P3 P4 (f + g) = motSum P1 P2 P3 P4 f + motSum P1 P2 P3 P4 g := by
  unfold motSum
  simp only [motMat_add]
  abel

omit hp in
theorem motSum_C_mul (c : K) (f : K⟦X⟧) :
    motSum P1 P2 P3 P4 (C c * f) = (C c : K⟦X⟧) • motSum P1 P2 P3 P4 f := by
  unfold motSum
  simp only [motMat_C_mul, smul_sub, smul_add]

theorem motSum_X_pow_mul (f : K⟦X⟧) :
    motSum P1 P2 P3 P4 (X ^ p * f) = (X : K⟦X⟧) • motSum P1 P2 P3 P4 f := by
  unfold motSum
  simp only [motMat_X_pow_mul hp, smul_sub, smul_add]

omit hp in
theorem motSum_zero : motSum P1 P2 P3 P4 0 = 0 := by
  unfold motSum
  simp only [motMat_zero]
  simp

/-- **Extension from the monomials `z^l`, `l < p`, to every `f`.** -/
theorem motSum_dvd2_of_basis
    (hbase : ∀ l, l < p → Dvd2 (motSum P1 P2 P3 P4 (X ^ l))) (f : K⟦X⟧) :
    Dvd2 (motSum P1 P2 P3 P4 f) := by
  have hmono : ∀ m, m < 2 * p → Dvd2 (motSum P1 P2 P3 P4 (X ^ m)) := by
    intro m hm
    by_cases h : m < p
    · exact hbase m h
    · have e : (X : K⟦X⟧) ^ m = X ^ p * X ^ (m - p) := by
        rw [← pow_add]; congr 1; omega
      rw [e, motSum_X_pow_mul hp]
      exact (Dvd2.smul_X (by
        have : m - p < p := by omega
        exact hbase _ this))
  have hhigh : ∀ g : K⟦X⟧, Dvd2 (motSum P1 P2 P3 P4 (X ^ (2 * p) * g)) := by
    intro g
    rw [show (X : K⟦X⟧) ^ (2 * p) * g = X ^ p * (X ^ p * g) by ring, motSum_X_pow_mul hp,
      motSum_X_pow_mul hp]
    intro j i
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_two]
    exact dvd_mul_right _ _
  have hpoly : ∀ N, N ≤ 2 * p →
      Dvd2 (motSum P1 P2 P3 P4 (∑ m ∈ Finset.range N, C (coeff m f) * X ^ m)) := by
    intro N
    induction N with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, motSum_zero]
      exact Dvd2.zero
    | succ N ih =>
      intro hN
      rw [Finset.sum_range_succ, motSum_add, motSum_C_mul]
      exact (ih (by omega)).add ((hmono N (by omega)).smul_C _)
  have hdec : ∃ g : K⟦X⟧,
      f = (∑ m ∈ Finset.range (2 * p), C (coeff m f) * X ^ m) + X ^ (2 * p) * g := by
    have : (X : K⟦X⟧) ^ (2 * p) ∣ f - ∑ m ∈ Finset.range (2 * p), C (coeff m f) * X ^ m := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [map_sub, map_sum]
      simp only [coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hn'; exfalso; exact hn' (Finset.mem_range.mpr hn)
    obtain ⟨g, hg⟩ := this
    exact ⟨g, by rw [← hg]; ring⟩
  obtain ⟨g, hg⟩ := hdec
  rw [hg, motSum_add]
  exact (hpoly _ le_rfl).add (hhigh g)

end Extension

theorem motMat_one {P : Matrix (Fin p) (Fin p) K⟦X⟧} (hP : P * P = P)
    (h1 : cycApply P 1 = 0 ∨ cycApply P 1 = 1) : motMat P 1 = 0 := by
  unfold motMat
  rw [phaseMat_one]
  rcases h1 with h | h
  · rw [h]
    have : phaseMat p (0 : K⟦X⟧) = 0 := by ext j i n; simp [coeff_phaseMat]
    rw [this]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, zero_add, Matrix.mul_one, Matrix.mul_sub]
    rw [hP]; simp
  · rw [h, phaseMat_one]
    simp only [Matrix.one_mul, Matrix.mul_one, sub_self, zero_add, Matrix.mul_sub]
    rw [hP]; simp

theorem dvd2_serD (D : Derivation ℤ K K) {a : K⟦X⟧} (h : (X : K⟦X⟧) ^ 2 ∣ a) :
    (X : K⟦X⟧) ^ 2 ∣ serD D a := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro n hn
  rw [coeff_serD, h n hn, map_zero]

theorem Dvd2.matD {M : Matrix (Fin p) (Fin p) K⟦X⟧} (hM : Dvd2 M) (D : Derivation ℤ K K) :
    Dvd2 (matD (serDer D) M) := fun j i => by
  rw [matD_apply, serDer_apply]
  exact dvd2_serD D (hM j i)

/-- **The motion sum is `0` modulo `t²` for four strips of Schur-equal profiles.** -/
theorem strip_motSum_dvd2 {r : ℕ} (PF PH : SkewGluing.Profile (r + 1))
    (hS : PF.schur = PH.schur) {p : ℕ} (hp : 0 < p) (hspan : 2 * p ≤ Prof.span PF + 1)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hU : ∃ hm : Prof.span PH = Prof.span PF,
      S₁.U = unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries ∧
      S₂.U = unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries ∧
      S₃.U = unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries ∧
      S₄.U = unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
    (f : LambdaField⟦X⟧) :
    Dvd2 (motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
      (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) f) := by
  have hΔ : Dvd2 ((cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û) -
      (cycProj S₃.L jtSeries S₃.û + cycProj S₄.L jtSeries S₄.û)) :=
    fun a i => defect_entries_dvd PF PH hS hp hspan S₁ S₂ S₃ S₄ hU a i
  have hidem : ∀ S : AnyStrip LambdaField p jtSeries,
      cycProj S.L jtSeries S.û * cycProj S.L jtSeries S.û = cycProj S.L jtSeries S.û := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_idem hL (S.û_const_ne hp)
  have hmot : ∀ (S : AnyStrip LambdaField p jtSeries)
      (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
      (l : ℕ), IsVariation D (2 * p) jtSeries ((X : LambdaField⟦X⟧) ^ l) →
      ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, Dvd2 Err ∧
        matD (serDer D) (cycProj S.L jtSeries S.û) =
          motMat (cycProj S.L jtSeries S.û) (X ^ l) + Err := by
    intro S D l hD
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    exact cycProj_matD_motion hp D hL S.isCycSignal (S.û_const_ne hp) hD
  refine motSum_dvd2_of_basis hp _ _ _ _ (fun l hl => ?_) f
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · rw [pow_zero]
    unfold motSum
    rw [motMat_one (hidem S₁) (by
        rw [S₁.cycApply_one hp]; by_cases h : S₁.isInp <;> simp [h]),
      motMat_one (hidem S₂) (by
        rw [S₂.cycApply_one hp]; by_cases h : S₂.isInp <;> simp [h]),
      motMat_one (hidem S₃) (by
        rw [S₃.cycApply_one hp]; by_cases h : S₃.isInp <;> simp [h]),
      motMat_one (hidem S₄) (by
        rw [S₄.cycApply_one hp]; by_cases h : S₄.isInp <;> simp [h])]
    simp only [add_zero, sub_zero]
    exact Dvd2.zero
  · obtain ⟨D, hD⟩ := hder_jtSeries p l hl0
    obtain ⟨E1, hE1, h1⟩ := hmot S₁ D l hD
    obtain ⟨E2, hE2, h2⟩ := hmot S₂ D l hD
    obtain ⟨E3, hE3, h3⟩ := hmot S₃ D l hD
    obtain ⟨E4, hE4, h4⟩ := hmot S₄ D l hD
    have hd := hΔ.matD D
    rw [matD_sub, matD_add, matD_add, h1, h2, h3, h4] at hd
    have e : motSum (cycProj S₁.L jtSeries S₁.û) (cycProj S₂.L jtSeries S₂.û)
        (cycProj S₃.L jtSeries S₃.û) (cycProj S₄.L jtSeries S₄.û) (X ^ l) =
        ((motMat (cycProj S₁.L jtSeries S₁.û) (X ^ l) + E1 +
          (motMat (cycProj S₂.L jtSeries S₂.û) (X ^ l) + E2)) -
        (motMat (cycProj S₃.L jtSeries S₃.û) (X ^ l) + E3 +
          (motMat (cycProj S₄.L jtSeries S₄.û) (X ^ l) + E4))) -
        ((E1 + E2) - (E3 + E4)) := by
      unfold motSum; abel
    rw [e]
    exact hd.sub ((hE1.add hE2).sub (hE3.add hE4))

end SkewRestorationClock.Domino
