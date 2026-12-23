/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymSourceWindowsTurned
import SkewRestorationBash.Exit.RibbonLiveCapTensor

/-!
# The zero band minus the live band is a row-zero rank-one matrix

With the normalized pivot column a multiple of the gauge's first column, the difference of the zero
and live bands is `vecMulVec e₀` of a row.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Rank

variable {s : Type*} [Fintype s] [DecidableEq s] {w : ℕ}

/-- The gauge-normalized embedding of a rank-one matrix. -/
theorem normalized_embedded_vecMulVec (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (rows cols : s ↪ Fin (w + 1)) (u v : s → CohField) :
    normalizedInverse G (embeddedNegativeInverse rows cols (Matrix.vecMulVec u v)) =
      -Matrix.vecMulVec ((↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ
          fun a => ∑ j, if cols j = a then u j else 0)
        (Matrix.vecMul (fun b => ∑ i, if rows i = b then v i else 0)
          (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) := by
  rw [embed_vecMulVec]
  simp only [normalizedInverse, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]

/-- The zero band minus the live band, when the live pivot column is a multiple of the gauge's
first column. -/
theorem zero_minus_live_e0 (a : ℕ → CohField) (h₀ : a 0 = 1)
    (rows cols : s ↪ Fin (w + 1)) (V : Matrix s s CohField) (bot t : s) (hne : V bot t ≠ 0)
    (κ : CohField)
    (huh : (fun b => ∑ j, if cols j = b then V j t / V bot t else 0) =
      fun x : Fin (w + 1) => κ * a x.val) :
    normalizedInverse (toeplitzGaugeUnit (w + 1) h₀)
        (embeddedNegativeInverse (rowsWithout rows t) (colsWithout cols bot)
          (minorInverse V t bot)) -
      normalizedInverse (toeplitzGaugeUnit (w + 1) h₀) (embeddedNegativeInverse rows cols V) =
    Matrix.vecMulVec (Pi.single (0 : Fin (w + 1)) (1 : CohField))
      (κ • Matrix.vecMul (fun b => ∑ i, if rows i = b then V bot i else 0)
        (Shields.toeplitzLower a (w + 1))) := by
  rw [normalized_zero_minus_live_closed (toeplitzGaugeUnit (w + 1) h₀) rows cols V bot t hne,
    normalized_embedded_vecMulVec]
  set G := toeplitzGaugeUnit (w + 1) h₀ with hG
  have hGv : (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
      Shields.toeplitzLower a (w + 1) := rfl
  -- the pushed-forward column is `-κ` times the first column of the gauge
  have hu : (fun a' => ∑ j, if cols j = a' then -((V bot t)⁻¹ * V j t) else 0) =
      -κ • ((↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1) := by
    funext b
    have h1 := congrFun huh b
    have h2 : (∑ j, if cols j = b then -((V bot t)⁻¹ * V j t) else 0) =
        -∑ j, if cols j = b then V j t / V bot t else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [div_eq_inv_mul]
      · simp
    rw [h2, h1]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hGv,
      Shields.toeplitzLower_apply]
    rw [Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hu, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, hGv]
  ext i j
  simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  ring

end Rank

section Source

/-- Forward source: the live band is the zero band minus a row-zero rank-one matrix. -/
theorem source_band_diff_forward {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit χ.D k₁ = true) (hzero : ordinarySourceLiveBit χ.D k₀ = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width k₀ -
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  obtain ⟨-, h₀, S, r, c, V, t, bot, ht, hb, hne, hcre, h1, h0⟩ :=
    source_zero_live_window hχ hW hHH hI hph hF hNF hk₁ hk₁M hk₀ hk₀M hlive hzero
  have hd := zero_minus_live_e0 (w := χ.ω.width) _ h₀ r c V bot t hne 1
    (hcre.symm.trans (funext fun x => (one_mul _).symm))
  obtain ⟨y, hy⟩ : ∃ y, _ = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y :=
    ⟨_, hd⟩
  rw [← h1, ← h0] at hy
  refine ⟨y, ?_⟩
  rw [← hy]
  abel

/-- Turned source: the live band is the zero band minus a row-zero rank-one matrix. -/
theorem source_band_diff_turned {χ : Chart} {N : ℕ} {s : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s 0)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hXs : Xw χ.ω.W s = 1)
    {k₁ k₀ : ℕ} (hk₁ : 0 < k₁) (hk₁M : k₁ < span χ.D) (hk₀ : 0 < k₀) (hk₀M : k₀ < span χ.D)
    (hlive : ordinarySourceLiveBit (rotate χ.D) k₁ = true)
    (hzero : ordinarySourceLiveBit (rotate χ.D) k₀ = false) :
    ∃ y : Fin (χ.ω.width + 1) → CohField,
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₁ =
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width k₀ -
        Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y := by
  obtain ⟨h₀, S, r, c, V, t, bot, ht, hb, hne, ⟨κ, hκ⟩, h1, h0⟩ :=
    source_zero_live_window_turned hχ hW hHH hI hph hF hNF hXs hk₁ hk₁M hk₀ hk₀M hlive hzero
  have hd := zero_minus_live_e0 (w := χ.ω.width) _ h₀ r c V bot t hne κ hκ
  obtain ⟨y, hy⟩ : ∃ y, _ = Matrix.vecMulVec (Pi.single (0 : Fin (χ.ω.width + 1)) (1 : CohField)) y :=
    ⟨_, hd⟩
  rw [← h1, ← h0] at hy
  refine ⟨y, ?_⟩
  rw [← hy]
  abel

end Source

end SkewRestorationBash
