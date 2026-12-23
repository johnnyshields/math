/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryRemoteOriginalCaller
import SkewRestorationBash.OrdinaryRemoteSpecializedWeakBoard
import SkewRestorationBash.OrdinaryRegularMarkedWindow

/-!
# Actual weak boards in the remote zero graph

At an unknown site the two original cuts give the entire retained square.
The nonspanning reference and the defect have zero northeast corner, so
that original square is regular at the selected pole. Specialization keeps
both actual flag lists, including flags shared by the two lists.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open SkewAreaInduction (PhysicalCoframeField)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" S => Matrix Seat Seat S
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "Hpoly" => affineHeadRaw w (livePhysicalLowerLetters w)
local notation "e" => noTailTopEval w
local notation "inc" => positiveRawEmbedding

private theorem remote_raw_inclusion :
    (rawBeforePole w).map inc = (Hpoly).map e :=
  (one_tail_raw_before_pole_map w).trans (no_tail_full_eval w).symm

private noncomputable def remoteOriginalBoard (B : OrdinaryGapBoard (rawBeforePole w)) :
    OrdinaryGapBoard ((Hpoly).map e) where
  rows := B.rows
  cols := B.cols
  inverse := B.inverse.map inc
  raw_mul_inverse := by
    rw [← remote_raw_inclusion]
    have h := congrArg (fun Q : Matrix (↥B.rows) (↥B.rows) Kphys => Q.map inc) B.raw_mul_inverse
    rw [Matrix.map_mul, Matrix.map_one inc (map_zero inc) (map_one inc)] at h
    exact h
  inverse_mul_raw := by
    rw [← remote_raw_inclusion]
    have h := congrArg (fun Q : Matrix (↥B.cols) (↥B.cols) Kphys => Q.map inc) B.inverse_mul_raw
    rw [Matrix.map_mul, Matrix.map_one inc (map_zero inc) (map_one inc)] at h
    exact h

private theorem remote_original_board_normalized {D : Diagram} (A : OneTailActualCap D w)
    (B : OrdinaryGapBoard (rawBeforePole w)) :
    (normalizedInverse (originalPhysicalMarkedGauge A) B.physicalInverse).map inc =
      normalizedInverse
        (liveGauge w e (liveCapPolynomialGauge (livePhysicalLowerLetters w)
          A.lowerInverse A.no_zero)) (remoteOriginalBoard B).physicalInverse := by
  let g := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  let P := powerSeriesToeplitz w (g : PowerSeries Low[X])
  let Q := powerSeriesToeplitz w (↑g⁻¹ : PowerSeries Low[X])
  let f := markedCapRawEval w
  have hB : B.physicalInverse.map inc = (remoteOriginalBoard B).physicalInverse :=
    live_cap_embedded_map inc (capFlag B.rows) (capFlag B.cols) B.inverse
  change (Q.map f * B.physicalInverse * P.map f).map inc =
    Q.map e * (remoteOriginalBoard B).physicalInverse * P.map e
  rw [Matrix.map_mul, Matrix.map_mul, hB]
  rfl

private theorem remote_actual_reference_corner {D : Diagram} (A : OneTailActualCap D w)
    (Z : OrdinaryGapBoard (rawBeforePole w))
    (hZ : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    ((normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse).map inc)
      0 (Fin.last w) = 0 := by
  have hLower : (rawBeforePole w).IsLowerTriangular := by
    intro i j hij
    rw [rawBeforePole, Shields.toeplitzLower_apply,
      ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  change inc (normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse
    0 (Fin.last w)) = 0
  unfold originalPhysicalMarkedGauge
  rw [normalized_live_corner _ _ (polynomial_cap_gauge_one A),
    ordinary_weak_zero_raw_corner Z hLower hZ, map_zero]

/-- Produce the exact original graph receipt and the values of the whole
regular defects from one actual reading. The reference is the nonspanning
candidate in that reading's own cap gauge, not a reference with substituted
row or column lists. A site already returned by a live side has zero defect
and contributes no new local board condition. -/
theorem ordinary_remote_actual_weak_lift {N M p : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) (A : OneTailActualCap D.diagram w)
    (α : Low) (Z : OrdinaryGapBoard (rawBeforePole w))
    (hZ : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut)
    (known : ℕ → Prop) (X : ℕ → Mat CohField) (Z₀ : Mat Low)
    (hKnown : ∀ k, 0 < k → k < M → known k → X k = 0)
    (hCorner : ∀ k, 0 < k → k < M → X k 0 (Fin.last w) = 0)
    (hZero : RemoteMatrixValue (w := w) e α
      ((normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse).map inc) Z₀)
    (hUnknown : ∀ k, 0 < k → k < M → ¬ known k → oneTailBand D p w k =
      (normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse).map inc + X k) :
    ∃ X₀ : ℕ → Mat Low,
      (∀ k, 0 < k → k < M → RemoteMatrixValue (w := w) e α (X k) (X₀ k)) ∧
      Nonempty (RemoteOriginalWeakLift (w := w) M known X₀ X) := by
  classical
  let g := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  let G := liveGauge w e g
  let G₀ := liveGauge w (evalRingHom α) g
  let Z' := remoteOriginalBoard Z
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hχ : e (Polynomial.X - C α) ≠ 0 :=
    (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  have hZcorner := remote_actual_reference_corner A Z hZ
  have hZvalue : RemoteMatrixValue (w := w) e α (normalizedInverse G Z'.physicalInverse) Z₀ := by
    rw [← remote_original_board_normalized A Z]
    exact hZero
  obtain ⟨ZAt, hrZ, hcZ, hvZ⟩ :=
    ordinary_remote_specialized_normalized_board e he α Hpoly g Z' Z₀ hZvalue
  have hSite (k : ℕ) : ∃ (B : OrdinaryGapBoard ((Hpoly).map e))
      (B₀ : OrdinaryGapBoard ((Hpoly).map (evalRingHom α))) (V : Mat Low),
      0 < k → k < M →
        RemoteMatrixValue (w := w) e α (X k) V ∧
        (known k → X k = 0 ∧ V = 0) ∧
        (¬ known k → (B.rows = B₀.rows ∧ B.cols = B₀.cols) ∧
          X k = normalizedInverse G B.physicalInverse - normalizedInverse G Z'.physicalInverse ∧
          V = normalizedInverse G₀ B₀.physicalInverse - normalizedInverse G₀ ZAt.physicalInverse) := by
    by_cases hk : 0 < k ∧ k < M
    · by_cases hknown : known k
      · have hX := hKnown k hk.1 hk.2 hknown
        refine ⟨Z', ZAt, 0, fun _ _ => ⟨?_, fun _ => ⟨hX, rfl⟩, fun h => (h hknown).elim⟩⟩
        rw [hX]
        exact RemoteMatrixValue.of_exact (0 : Mat (Low[X])) (by simp) (by simp)
      · have hBand := hUnknown k hk.1 hk.2 hknown
        have hBandCorner : oneTailBand D p w k 0 (Fin.last w) = 0 := by
          rw [hBand, Matrix.add_apply, hZcorner, hCorner k hk.1 hk.2, add_zero]
        obtain ⟨P, hP, ⟨obs⟩⟩ := ordinary_second_pole_actual_window D hN hw hp cuts hk.1 hk.2 A α
        have hOther : oneTailBand D p w k 0 (Fin.last w) ≠ -(e (Polynomial.X - C α))⁻¹ := by
          rw [hBandCorner]
          exact (neg_ne_zero.mpr (inv_ne_zero hχ)).symm
        obtain ⟨⟨U, d, hd, hU⟩, _⟩ := ordinary_second_pole_regular_of_other_corner hw obs hOther
        have hBound : k * p + (w + 1) ≤ N + 1 := by
          have hkp := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk.2)
          change (k + 1) * p ≤ M * p at hkp
          rw [Nat.add_mul, one_mul] at hkp
          omega
        obtain ⟨B, _, hB⟩ := ordinary_actual_physical_weak_marked_window D hN hp cuts
          hk.1 hk.2 A P hP hBound
        have hOrig : oneTailBand D p w k =
            normalizedInverse G (remoteOriginalBoard B).physicalInverse :=
          hP.symm.trans ((congrArg (fun Q : Mat Kphys => Q.map inc) hB).trans
            (remote_original_board_normalized A B))
        let Y := (d.eval α)⁻¹ • U.map (evalRingHom α)
        have hvBand : RemoteMatrixValue (w := w) e α (oneTailBand D p w k) Y := by
          refine ⟨U, d, hd, hU, ?_⟩
          change U.map (evalRingHom α) = d.eval α • ((d.eval α)⁻¹ • U.map (evalRingHom α))
          rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
        obtain ⟨B₀, hr, hc, hv⟩ := ordinary_remote_specialized_normalized_board e he α Hpoly g
          (remoteOriginalBoard B) Y (hOrig ▸ hvBand)
        have hX : X k = normalizedInverse G (remoteOriginalBoard B).physicalInverse -
            normalizedInverse G Z'.physicalInverse := by
          rw [← hOrig, ← remote_original_board_normalized A Z, hBand]
          abel
        have hVal : RemoteMatrixValue (w := w) e α (X k) (Y - Z₀) := by
          rw [hX, ← hOrig, ← remote_original_board_normalized A Z]
          exact RemoteMatrixValue.sub hχ hvBand hZero
        refine ⟨remoteOriginalBoard B, B₀, Y - Z₀, fun _ _ =>
          ⟨hVal, fun h => (hknown h).elim, fun _ => ⟨⟨hr.symm, hc.symm⟩, hX, ?_⟩⟩⟩
        exact congrArg₂ (· - ·) hv hvZ
    · exact ⟨Z', ZAt, 0, fun hk₁ hk₂ => (hk ⟨hk₁, hk₂⟩).elim⟩
  choose head headAt X₀ hSite using hSite
  refine ⟨X₀, fun k hk hkM => (hSite k hk hkM).1, ⟨{
    raw := (Hpoly).map e
    rawAt := (Hpoly).map (evalRingHom α)
    head := head
    headAt := headAt
    zero := Z'
    zeroAt := ZAt
    gauge := G
    gaugeAt := G₀
    known_zero := fun k hk hkM => (hSite k hk hkM).2.1
    head_flags := fun k hk hkM h => ((hSite k hk hkM).2.2 h).1
    zero_flags := ⟨hrZ.symm, hcZ.symm⟩
    original_defect := fun k hk hkM h => ((hSite k hk hkM).2.2 h).2.1
    specialized_defect := fun k hk hkM h => ((hSite k hk hkM).2.2 h).2.2 }⟩⟩

end SkewRestorationBash
