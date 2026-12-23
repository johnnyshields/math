/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemotePoleValues
import SkewRestorationBash.OrdinaryZeroGap

/-!
# Specialization of a regular original weak board

Both actual inverse laws are transferred to polynomial equations on the
same retained lists, then evaluated using a denominator nonzero at the
selected root. The complete inverse keeps the same two original flags.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial

variable {L K : Type*} [Field L] [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S

/-- A regular value of the actual embedded inverse is the actual negative
inverse on the same two flags after specialization. Both specialized raw
inverse laws are obtained by evaluating the two original laws separately. -/
theorem ordinary_remote_specialized_weak_board (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (H : Mat (L[X])) (B : OrdinaryGapBoard (H.map e)) (P₀ : Mat L)
    (hP : RemoteMatrixValue (w := w) e α B.physicalInverse P₀) :
    ∃ B₀ : OrdinaryGapBoard (H.map (evalRingHom α)),
      B₀.rows = B.rows ∧ B₀.cols = B.cols ∧ P₀ = B₀.physicalInverse := by
  obtain ⟨N, d, hd, heN, hαN⟩ := hP
  let r : ↥B.rows ↪ Seat := Function.Embedding.subtype (· ∈ B.rows)
  let c : ↥B.cols ↪ Seat := Function.Embedding.subtype (· ∈ B.cols)
  let v := evalRingHom α
  let A := H.submatrix r c
  let M := -(N.submatrix c r)
  have hM : M.map e = e d • B.inverse := by
    apply Matrix.ext
    intro i j
    have hn := congrArg (fun Q : Mat K => Q (c i) (r j)) heN
    change e (N (c i) (r j)) = e d * B.physicalInverse (c i) (r j) at hn
    have hb : B.physicalInverse (c i) (r j) = -B.inverse i j :=
      embedded_entry_at_flags r c B.inverse i j
    change e (-N (c i) (r j)) = e d * B.inverse i j
    rw [map_neg, hn, hb, mul_neg, neg_neg]
  have hAM : A * M = d • (1 : Matrix (↥B.rows) (↥B.rows) (L[X])) := by
    have hmap : (A * M).map e = (d • (1 : Matrix (↥B.rows) (↥B.rows) (L[X]))).map e := by
      rw [Matrix.map_mul, hM, Matrix.mul_smul]
      have h := B.raw_mul_inverse
      change A.map e * B.inverse = 1 at h
      rw [h, Matrix.map_smul' e d _ (map_mul e), Matrix.map_one e (map_zero e) (map_one e)]
    apply Matrix.ext
    intro i j
    exact he (congrArg (fun Q : Matrix (↥B.rows) (↥B.rows) K => Q i j) hmap)
  have hMA : M * A = d • (1 : Matrix (↥B.cols) (↥B.cols) (L[X])) := by
    have hmap : (M * A).map e = (d • (1 : Matrix (↥B.cols) (↥B.cols) (L[X]))).map e := by
      rw [Matrix.map_mul, hM, Matrix.smul_mul]
      have h := B.inverse_mul_raw
      change B.inverse * A.map e = 1 at h
      rw [h, Matrix.map_smul' e d _ (map_mul e), Matrix.map_one e (map_zero e) (map_one e)]
    apply Matrix.ext
    intro i j
    exact he (congrArg (fun Q : Matrix (↥B.cols) (↥B.cols) K => Q i j) hmap)
  let Bv := (d.eval α)⁻¹ • M.map v
  have hAB : A.map v * Bv = 1 := by
    change A.map v * ((d.eval α)⁻¹ • M.map v) = 1
    rw [Matrix.mul_smul, ← Matrix.map_mul, hAM, Matrix.map_smul' v d _ (map_mul v),
      Matrix.map_one v (map_zero v) (map_one v)]
    change (d.eval α)⁻¹ • (d.eval α • (1 : Matrix (↥B.rows) (↥B.rows) L)) = 1
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hBA : Bv * A.map v = 1 := by
    change ((d.eval α)⁻¹ • M.map v) * A.map v = 1
    rw [Matrix.smul_mul, ← Matrix.map_mul, hMA, Matrix.map_smul' v d _ (map_mul v),
      Matrix.map_one v (map_zero v) (map_one v)]
    change (d.eval α)⁻¹ • (d.eval α • (1 : Matrix (↥B.cols) (↥B.cols) L)) = 1
    rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
  let B₀ : OrdinaryGapBoard (H.map v) := ⟨B.rows, B.cols, Bv, hAB, hBA⟩
  refine ⟨B₀, rfl, rfl, ?_⟩
  have hValue (i j : Seat) : (N i j).eval α = d.eval α * P₀ i j :=
    congrArg (fun Q : Mat L => Q i j) hαN
  have hZero (i j : Seat) (hz : B.physicalInverse i j = 0) : P₀ i j = 0 := by
    have h := congrArg (fun Q : Mat K => Q i j) heN
    change e (N i j) = e d * B.physicalInverse i j at h
    rw [hz, mul_zero] at h
    have hn : N i j = 0 := he (h.trans (map_zero e).symm)
    have hv := hValue i j
    rw [hn, eval_zero] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left hd
  apply Matrix.ext
  intro i j
  by_cases hi : i ∈ B.cols
  · by_cases hj : j ∈ B.rows
    · let ci : ↥B.cols := ⟨i, hi⟩
      let rj : ↥B.rows := ⟨j, hj⟩
      have hp : B₀.physicalInverse i j = -Bv ci rj :=
        embedded_entry_at_flags r c Bv ci rj
      have hv : Bv ci rj = -P₀ i j := by
        change (d.eval α)⁻¹ * (-N i j).eval α = -P₀ i j
        rw [eval_neg, hValue, mul_neg, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      rw [hp, hv, neg_neg]
    · rw [hZero i j (B.input_absent hj), B₀.input_absent (show j ∉ B₀.rows from hj)]
  · rw [hZero i j (B.output_absent hi), B₀.output_absent (show i ∉ B₀.cols from hi)]

private theorem remote_undo_gauge {S : Type*} [Field S] (G : (Mat S)ˣ) (P : Mat S) :
    normalizedInverse G⁻¹ (normalizedInverse G P) = P := by
  change (G : Mat S) * ((↑G⁻¹ : Mat S) * P * (G : Mat S)) * (↑G⁻¹ : Mat S) = P
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
    Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Undo the original cap gauge by its polynomial unit and specialize the
complete inverse numerator. Reapplying the evaluated gauge gives the prescribed
normalized value on the same two actual retained flag lists. -/
theorem ordinary_remote_specialized_normalized_board (e : L[X] →+* K)
    (he : Function.Injective e) (α : L) (H : Mat (L[X]))
    (g : (PowerSeries L[X])ˣ) (B : OrdinaryGapBoard (H.map e)) (V : Mat L)
    (hV : RemoteMatrixValue (w := w) e α
      (normalizedInverse (liveGauge w e g) B.physicalInverse) V) :
    ∃ B₀ : OrdinaryGapBoard (H.map (evalRingHom α)),
      B₀.rows = B.rows ∧ B₀.cols = B.cols ∧
        V = normalizedInverse (liveGauge w (evalRingHom α) g) B₀.physicalInverse := by
  let G := liveGauge w e g
  let G₀ := liveGauge w (evalRingHom α) g
  let P := powerSeriesToeplitz w (g : PowerSeries L[X])
  let Q := powerSeriesToeplitz w (↑g⁻¹ : PowerSeries L[X])
  let W := normalizedInverse G₀⁻¹ V
  have hG : RemoteMatrixValue (w := w) e α (G : Mat K) (G₀ : Mat L) :=
    RemoteMatrixValue.of_exact P rfl rfl
  have hGi : RemoteMatrixValue (w := w) e α (↑G⁻¹ : Mat K) (↑G₀⁻¹ : Mat L) :=
    RemoteMatrixValue.of_exact Q rfl rfl
  have hW : RemoteMatrixValue (w := w) e α B.physicalInverse W := by
    have h := RemoteMatrixValue.mul (RemoteMatrixValue.mul hG hV) hGi
    change RemoteMatrixValue (w := w) e α
      (normalizedInverse G⁻¹ (normalizedInverse G B.physicalInverse)) W at h
    rw [remote_undo_gauge] at h
    exact h
  obtain ⟨B₀, hr, hc, hb⟩ := ordinary_remote_specialized_weak_board e he α H B W hW
  refine ⟨B₀, hr, hc, ?_⟩
  have h := congrArg (normalizedInverse G₀) hb
  change normalizedInverse G₀ (normalizedInverse G₀⁻¹ V) = _ at h
  have hW := remote_undo_gauge G₀⁻¹ V
  rw [inv_inv] at hW
  exact hW.symm.trans h

end SkewRestorationBash
