/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ActualWeakBoard
import SkewRestorationBash.OrdinaryAsymmetricMarkedPackets
import SkewRestorationBash.OrdinaryAsymmetricDriver

/-!
# The actual weak board at a regular original head

A regular occurrence still has two complete retained lists. Its inverse is
formed in the original physical field before clearing at any pole. The two
inverse laws and the unchanged own cap gauge permit the original singly
live packet to read the other board without an occupied atlas receipt.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewRibbonPeriod (betaX betaY)
open Polynomial

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Kphys" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w
local notation "Mat" => Matrix Seat Seat Kphys
local notation "lowLetter" => livePhysicalLowerLetters w

/-- The complete unspecialized cap gauge of an actual first cut in the
physical rational field. -/
noncomputable def originalPhysicalMarkedGauge {D : Diagram} (A : OneTailActualCap D w) : Matˣ :=
  liveGauge w (markedCapRawEval w) (liveCapPolynomialGauge lowLetter A.lowerInverse A.no_zero)

/-- Reindex the actual given weak square into its retained finite-set flags.
The inverse is the nonsingular inverse at the original raw; its two laws
are proved before the gauge is applied. -/
theorem ordinary_physical_weak_head_of_bias_board {m : ℕ} (B : BiasBoard w m)
    (g : (PowerSeries (Polynomial Low))ˣ) :
    ∃ W : OrdinaryGapBoard (rawBeforePole w),
      (∀ x : Seat, (x ∈ W.rows ↔ x ∈ Set.range B.rows) ∧
        (x ∈ W.cols ↔ x ∈ Set.range B.cols)) ∧
      normalizedInverse (liveGauge w (markedCapRawEval w) g) W.physicalInverse =
        secondPoleHead B (markedCapRawEval w) g := by
  let R : Fin m ↪ Seat := ⟨B.rows, B.rows_strict.injective⟩
  let C : Fin m ↪ Seat := ⟨B.cols, B.cols_strict.injective⟩
  let e := markedCapRawEval w
  let J := (affineHeadRaw w lowLetter).submatrix R C
  let X := J.map e
  have hX : (rawBeforePole w).submatrix R C = X := by
    apply Matrix.ext
    intro i j
    exact (congrArg (fun A : Mat => A (R i) (C j)) (affine_head_raw_maps_to_physical w)).symm
  have hdet : IsUnit X.det := by
    change IsUnit (J.map e).det
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact physical_head_det_at_original_raw B
  have hAB : (rawBeforePole w).submatrix R C * X⁻¹ = 1 := by
    rw [hX]
    exact Matrix.mul_nonsing_inv X hdet
  have hBA : X⁻¹ * (rawBeforePole w).submatrix R C = 1 := by
    rw [hX]
    exact Matrix.nonsing_inv_mul X hdet
  let W := gapBoardOfFlags (rawBeforePole w) R C X⁻¹ hAB hBA
  refine ⟨W, ?_, ?_⟩
  · intro x
    change (x ∈ Finset.univ.map R ↔ x ∈ Set.range B.rows) ∧
      (x ∈ Finset.univ.map C ↔ x ∈ Set.range B.cols)
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range, R, C,
      Function.Embedding.coeFn_mk]
  · exact congrArg (normalizedInverse (liveGauge w e g))
      (gap_board_of_flags_inverse (rawBeforePole w) R C X⁻¹ hAB hBA)

/-- Read the actual original head on the two cut lists in its own physical
cap gauge. This applies to a regular head, including a split board at the
live pole. No specialization or pole factor is used to recover the board. -/
theorem ordinary_actual_physical_weak_marked_window {N M p j : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p) (cuts : OrdinaryRibbonGridCuts D.diagram M p w)
    (hj : 0 < j) (hjM : j < M) (A : OneTailActualCap D.diagram w)
    (P : Mat) (hP : P.map positiveRawEmbedding = oneTailBand D p w j)
    (hJ : j * p + (w + 1) ≤ N + 1) :
    ∃ W : OrdinaryGapBoard (rawBeforePole w),
      (∀ x : Seat,
        (x ∈ W.rows ↔ ((j * p + x.val : ℕ) : ℤ) ∈ betaX D.diagram) ∧
        (x ∈ W.cols ↔ ((j * p + x.val : ℕ) : ℤ) ∈ betaY D.diagram)) ∧
      P = normalizedInverse (originalPhysicalMarkedGauge A) W.physicalInverse := by
  obtain ⟨_, _, L, hCap, hHead, hWhole⟩ := ordinary_one_tail_actual_local_read D hN hp cuts hj hjM
  let g := liveCapPolynomialGauge lowLetter A.lowerInverse A.no_zero
  obtain ⟨W, hLists, hMat⟩ := ordinary_physical_weak_head_of_bias_board L.head g
  have h0 : 0 + (w + 1) ≤ N + 1 := by
    have hle := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    rw [one_mul] at hle
    omega
  have hcut : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cuts.2 0 (by omega)
  have hCapActual := one_tail_original_cap_flag_ranges D A hcut h0
  have hr : Set.range L.cap.rows = Set.range (capFlag A.rows) := by
    ext x
    exact ((hCap x).1.symm.trans (hCapActual x).1).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hc : Set.range L.cap.cols = Set.range (capFlag A.cols) := by
    ext x
    exact ((hCap x).2.symm.trans (hCapActual x).2).trans
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.property⟩
  have hEval : (normalizedInverse (originalPhysicalMarkedGauge A) W.physicalInverse).map
      positiveRawEmbedding = oneTailBand D p w j := by
    change (normalizedInverse (liveGauge w (markedCapRawEval w) g) W.physicalInverse).map
      positiveRawEmbedding = _
    rw [hMat, second_pole_head_maps]
    exact (second_pole_original_head_read A L hr hc).trans hWhole.symm
  refine ⟨W, ?_, ?_⟩
  · intro x
    have hpos : 0 < (strideWindow hJ x).val := by
      have hjp := Nat.mul_pos hj (show 0 < p by omega)
      change 0 < j * p + x.val
      omega
    have hh := driver_proper_flags D (strideWindow hJ x) hpos
    exact ⟨((hLists x).1.trans (hHead x).1.symm).trans hh.1,
      ((hLists x).2.trans (hHead x).2.symm).trans hh.2⟩
  · apply Matrix.ext
    intro i j
    apply positiveRawEmbedding.injective
    exact congrArg (fun X => X i j) (hP.trans hEval.symm)

/-- At the singly live original pair the observed other member is an actual
weak board, even when it is nonspanning and regular at the live pole. Its
complete original closed flags are those of the literal candidate zero;
the actual source and candidate gap scalars consequently agree. -/
theorem ordinary_original_singly_live_weak_flags {N M p j : ℕ} (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p) (cuts : OrdinaryRibbonGridCuts D.diagram M p w)
    (hj : 0 < j) (hjM : j < M) (A : OneTailActualCap D.diagram w)
    (P : Mat) (hP : P.map positiveRawEmbedding = oneTailBand D p w j)
    (hJ : j * p + (w + 1) ≤ N + 1)
    (Z V : OrdinaryGapBoard (rawBeforePole w))
    (Vo : OrdinaryGapBoard (rawBeforePole w)) (Go : Matˣ)
    (S : Mat) (B : PowerSeries Kphys) (hB : PowerSeries.constantCoeff B = 1)
    (cF cU : Kphys) (hF : cF ≠ 0) (hU : cU ≠ 0)
    (hGap : normalizedInverse (originalPhysicalMarkedGauge A) V.physicalInverse -
        normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse =
      cU • coframeTensor w 1 B)
    (hSource : S = (normalizedInverse Go Vo.physicalInverse +
        normalizedInverse (originalPhysicalMarkedGauge A) V.physicalInverse) -
      cF • coframeTensor w 1 B)
    (hPair : S = normalizedInverse Go Vo.physicalInverse + P) :
    cF = cU ∧ P = normalizedInverse (originalPhysicalMarkedGauge A) Z.physicalInverse ∧
      ∀ x : Seat,
        (((j * p + x.val : ℕ) : ℤ) ∈ betaX D.diagram ↔ x ∈ Z.rows) ∧
        (((j * p + x.val : ℕ) : ℤ) ∈ betaY D.diagram ↔ x ∈ Z.cols) := by
  obtain ⟨W, hFlags, hP⟩ := ordinary_actual_physical_weak_marked_window D hN hp cuts
    hj hjM A P hP hJ
  rw [hP] at hPair
  obtain ⟨hr, hc, hEq, hNorm, _⟩ := ordinary_singly_live_marked_packet Z V W Vo Vo
    (originalPhysicalMarkedGauge A) Go S B hB cF cU hF hU hGap hSource hPair rfl rfl
  refine ⟨hEq, hP.trans hNorm, ?_⟩
  intro x
  exact ⟨(hr ▸ (hFlags x).1).symm, (hc ▸ (hFlags x).2).symm⟩

end SkewRestorationBash
