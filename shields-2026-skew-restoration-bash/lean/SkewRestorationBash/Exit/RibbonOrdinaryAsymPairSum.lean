/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart
import SkewRestorationBash.OrdinaryPinchRows
import SkewRestorationBash.SelfRotation
import SkewRestorationBash.OrdinaryBalancedCalibration
import SkewRestorationBash.OrdinaryOneTailPhysicalReference

/-!
# The linear parts of the paired cap product over the coherent field

The centers and slopes of the four actual caps, taken over the lower field, satisfy the polynomial
product identity of the original whole.  Its two linear parts, mapped to the coherent field,
are the inputs of the live reference sum.
-/

open scoped Matrix BigOperators Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The two linear parts of the paired cap product, as series over the coherent field. -/
theorem cap_product_linear_parts_cohfield {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1)
    (α : markedCapLowerField w) :
    let ι : markedCapLowerField w →+* CohField :=
      positiveRawEmbedding.comp (algebraMap (markedCapLowerField w) PhysicalCoframeField)
    let c := fun D : Diagram => PowerSeries.map ι
      (directedMarkedCapCenter D w α : PowerSeries (markedCapLowerField w))
    let s := fun D : Diagram => PowerSeries.map ι
      (directedMarkedCapSlope D w : PowerSeries (markedCapLowerField w))
    (∀ k ≤ w, PowerSeries.coeff k (c F * c (rotate F)) =
      PowerSeries.coeff k (c H * c (rotate H))) ∧
    (∀ k ≤ w, PowerSeries.coeff k (c (rotate F) * s F + c F * s (rotate F)) =
      PowerSeries.coeff k (c (rotate H) * s H + c H * s (rotate H))) := by
  intro ι c s
  have hp := ordinary_asymmetric_actual_centered_product hF hH hwhole hw₀ hw hFl hFr hHl hHr α
  dsimp only at hp
  obtain ⟨h₀, h₁⟩ := ordinary_affine_product_linear_parts hp
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [c, ← map_mul, PowerSeries.coeff_map]
    exact congrArg ι (h₀ k hk)
  · simp only [c, s, ← map_mul, ← map_add, PowerSeries.coeff_map]
    exact congrArg ι (h₁ k hk)

section Sum

variable {K : Type*} [Field K] {w : ℕ}

theorem tensor_eq_of_coeff {p q : PowerSeries K}
    (h : ∀ k ≤ w, PowerSeries.coeff k p = PowerSeries.coeff k q) :
    coframeTensor w 1 p = coframeTensor w 1 q := by
  apply Matrix.ext
  intro i j
  unfold coframeTensor coframeRow coframeColumn
  rw [Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
    h j.rev.val (Nat.lt_succ_iff.mp j.rev.isLt)]

private theorem tensor_add (p q : PowerSeries K) :
    coframeTensor w 1 (p + q) = coframeTensor w 1 p + coframeTensor w 1 q := by
  apply Matrix.ext
  intro i j
  simp only [coframeTensor, Matrix.vecMulVec_apply, Matrix.add_apply, coframeRow,
    coframeColumn, map_add, mul_add]

/-- The live reference sum, from the two linear parts of the paired product. -/
theorem live_reference_sum_of_linear_parts (χ : K) (hχ : χ ≠ 0)
    {g h R S d e g' h' R' S' d' e' : PowerSeries K}
    (hg : g = R + PowerSeries.C χ * d) (hh : h = S + PowerSeries.C χ * e)
    (hg' : g' = R' + PowerSeries.C χ * d') (hh' : h' = S' + PowerSeries.C χ * e')
    (h₀ : ∀ k ≤ w, PowerSeries.coeff k (R * S) = PowerSeries.coeff k (R' * S'))
    (h₁ : ∀ k ≤ w, PowerSeries.coeff k (S * d + R * e) =
      PowerSeries.coeff k (S' * d' + R' * e'))
    {I J I' J' V W V' W' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} (hcap : I + J = I' + J')
    (hV : χ • V = χ • I - coframeTensor w 1 (S * g))
    (hW : χ • W = χ • J - coframeTensor w 1 (R * h))
    (hV' : χ • V' = χ • I' - coframeTensor w 1 (S' * g'))
    (hW' : χ • W' = χ • J' - coframeTensor w 1 (R' * h')) : V + W = V' + W' := by
  have hc (g h R S d e : PowerSeries K) (hg : g = R + PowerSeries.C χ * d)
      (hh : h = S + PowerSeries.C χ * e) :
      S * g + R * h = R * S + R * S + PowerSeries.C χ * (S * d + R * e) := by
    rw [hg, hh]
    ring
  have hb : ∀ n ≤ w, PowerSeries.coeff n (S * g + R * h) =
      PowerSeries.coeff n (S' * g' + R' * h') := by
    intro n hn
    rw [hc _ _ _ _ _ _ hg hh, hc _ _ _ _ _ _ hg' hh']
    simp only [map_add, PowerSeries.coeff_C_mul, h₀ n hn, h₁ n hn]
  have ht := tensor_eq_of_coeff hb
  rw [tensor_add, tensor_add] at ht
  have he : χ • (V + W) = χ • (V' + W') := by
    rw [smul_add, smul_add, hV, hW, hV', hW']
    calc
      _ = χ • (I + J) - (coframeTensor w 1 (S * g) + coframeTensor w 1 (R * h)) := by
        rw [smul_add]; abel
      _ = _ := by rw [hcap, ht, smul_add]; abel
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ hχ
  exact congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) K => M i j) he

end Sum

section Pair

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The embedding of the lower field into the coherent field. -/
noncomputable def lowerToCoh (w : ℕ) : markedCapLowerField w →+* CohField :=
  positiveRawEmbedding.comp (algebraMap (markedCapLowerField w) PhysicalCoframeField)

/-- The center of a cap as a series over the coherent field. -/
noncomputable def capCenterCoh (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    PowerSeries CohField :=
  PowerSeries.map (lowerToCoh w)
    (directedMarkedCapCenter D w α : PowerSeries (markedCapLowerField w))

/-- The slope of a cap as a series over the coherent field. -/
noncomputable def capSlopeCoh (D : Diagram) (w : ℕ) : PowerSeries CohField :=
  PowerSeries.map (lowerToCoh w)
    (directedMarkedCapSlope D w : PowerSeries (markedCapLowerField w))

/-- The coframe tensor sees only the coefficients through `w` of the first factor. -/
theorem coframeTensor_mul_congr {K : Type*} [Field K] {w : ℕ} {a a' g : PowerSeries K}
    (h : ∀ i ≤ w, PowerSeries.coeff i a = PowerSeries.coeff i a') :
    coframeTensor w 1 (a * g) = coframeTensor w 1 (a' * g) := by
  apply tensor_eq_of_coeff
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  rw [h x.1 (by omega)]

theorem map_ordinaryMappedCapCenter (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    PowerSeries.map positiveRawEmbedding (ordinaryMappedCapCenter D w α) =
      capCenterCoh D w α := by
  ext n
  simp [ordinaryMappedCapCenter, capCenterCoh, PowerSeries.coeff_map, Polynomial.coeff_coe,
    lowerToCoh]

/-- The cap is affine in the shifted raw `χ`, over the coherent field. -/
theorem cap_affine_cohfield (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    PowerSeries.map positiveRawEmbedding (directedMarkedCap D w : PowerSeries PhysicalCoframeField) =
      capCenterCoh D w α +
        PowerSeries.C (positiveRawEmbedding (ordinaryBalancedRaw w α)) * capSlopeCoh D w := by
  have h := congrArg (PowerSeries.map positiveRawEmbedding) (ordinary_actual_cap_affine_series D w α)
  rw [h, map_add, map_mul, PowerSeries.map_C]
  have e1 := map_ordinaryMappedCapCenter D w α
  have e2 : PowerSeries.map positiveRawEmbedding (ordinaryMappedCapSlope D w) =
      capSlopeCoh D w := by
    ext n
    simp [ordinaryMappedCapSlope, capSlopeCoh, PowerSeries.coeff_map, Polynomial.coeff_coe,
      lowerToCoh]
  rw [e1, e2]
  congr 2

/-- **The live reference sum of the mate against the source.**  Each reading's cleared live
identity has its left coframe agreeing through degree `w` with the center of the other reading's
cap; the sum of the two live matrices of the mate is that of the source. -/
theorem live_pair_sum_cohfield {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1)
    (α : markedCapLowerField w)
    (hχ : positiveRawEmbedding (ordinaryBalancedRaw w α) ≠ 0)
    {Lf Lt Lf' Lt' : PowerSeries PhysicalCoframeField}
    (hLf : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lf) =
      PowerSeries.coeff i (capCenterCoh (rotate H) w α))
    (hLt : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lt) =
      PowerSeries.coeff i (capCenterCoh H w α))
    (hLf' : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lf') =
      PowerSeries.coeff i (capCenterCoh (rotate F) w α))
    (hLt' : ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding Lt') =
      PowerSeries.coeff i (capCenterCoh F w α))
    {I J I' J' V W V' W' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField} (hcap : I + J = I' + J')
    (hV : positiveRawEmbedding (ordinaryBalancedRaw w α) • V =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • I - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lf * (directedMarkedCap H w : PowerSeries PhysicalCoframeField))))
    (hW : positiveRawEmbedding (ordinaryBalancedRaw w α) • W =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • J - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lt * (directedMarkedCap (rotate H) w : PowerSeries PhysicalCoframeField))))
    (hV' : positiveRawEmbedding (ordinaryBalancedRaw w α) • V' =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • I' - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lf' * (directedMarkedCap F w : PowerSeries PhysicalCoframeField))))
    (hW' : positiveRawEmbedding (ordinaryBalancedRaw w α) • W' =
      positiveRawEmbedding (ordinaryBalancedRaw w α) • J' - coframeTensor w 1
        (PowerSeries.map positiveRawEmbedding
          (Lt' * (directedMarkedCap (rotate F) w : PowerSeries PhysicalCoframeField)))) :
    V + W = V' + W' := by
  obtain ⟨h₀, h₁⟩ := cap_product_linear_parts_cohfield hF hH hwhole hw₀ hw hFl hFr hHl hHr α
  have conv : ∀ {L g : PowerSeries PhysicalCoframeField} {c' : PowerSeries CohField},
      (∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding L) =
        PowerSeries.coeff i c') →
      coframeTensor w 1 (PowerSeries.map positiveRawEmbedding (L * g)) =
        coframeTensor w 1 (c' * PowerSeries.map positiveRawEmbedding g) := by
    intro L g c' h
    rw [map_mul]
    exact coframeTensor_mul_congr h
  rw [conv hLf] at hV
  rw [conv hLt] at hW
  rw [conv hLf'] at hV'
  rw [conv hLt'] at hW'
  refine live_reference_sum_of_linear_parts (positiveRawEmbedding (ordinaryBalancedRaw w α)) hχ
    (cap_affine_cohfield H w α) (cap_affine_cohfield (rotate H) w α)
    (cap_affine_cohfield F w α) (cap_affine_cohfield (rotate F) w α)
    (fun k hk => (h₀ k hk).symm) (fun k hk => (h₁ k hk).symm) hcap hV hW hV' hW'

/-- The center of a cap, over the coherent field, has the coefficients of the intrinsic coframe of
its own live occurrence through `w`. -/
theorem capCenterCoh_coeff {D U : Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (hU : IsConnectedSkew U) (hUw : span U = w) (α : markedCapLowerField w)
    (hα : noTailTopEval w (Polynomial.X - Polynomial.C α) =
      noTailPanelMonic (cellProfile U).2)
    (I : OneTailClosedFlags U w) (s : Fin (w + 1)) (hI : I.OmitsRow A.physicalBoard s) :
    ∀ i ≤ w, PowerSeries.coeff i (PowerSeries.map positiveRawEmbedding
        (cellPhysicalCoframe U : PowerSeries PhysicalCoframeField)) =
      PowerSeries.coeff i (capCenterCoh D w α) := by
  intro i hi
  have h := ordinary_one_tail_reference_center A hU hUw α hα I s hI ⟨i, by omega⟩
  rw [← map_ordinaryMappedCapCenter, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact congrArg positiveRawEmbedding h.symm

/-- The unit of the actual cap series has the cap series as its value. -/
theorem ordinaryMarkedCapUnit_val (D : Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) :
    (ordinaryMarkedCapUnit D w hc : PowerSeries PhysicalCoframeField) =
      (directedMarkedCap D w : PowerSeries PhysicalCoframeField) := rfl

end Pair

end SkewRestorationBash
