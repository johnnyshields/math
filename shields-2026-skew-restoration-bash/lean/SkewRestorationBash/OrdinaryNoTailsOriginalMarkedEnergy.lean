/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsNativeRegularFamily

/-!
# Original marked regular energy through both actual initial caps

A true cap has no pole, while an actual internal regular square carries
its already returned full pole or the original zero alternative. The
source constant is its literal proper native square. The stationarity
comparison therefore includes the true cap in each original reading.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)
local notation "Mat" K => Matrix Seat Seat K
local notation "Kphys" => PhysicalCoframeField

/-- At an actual positive proper position, flag vacancy gives zero values
of both closed words. The removed whole extrema are not included. -/
theorem ordinary_no_tail_vacant_closed_words {N a : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (haN : a < N + 1)
    (hV : NoTailVacant D.diagram a) : Xw D.diagram (a : ℤ) = 0 ∧ Yw D.diagram (a : ℤ) = 0 := by
  let P := (cellProfile D.diagram).2
  let B := profileBetaDiagram P
  have hSpan : (span D.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hN : (a : ℤ) < span D.diagram := by rw [hSpan]; exact_mod_cast haN
  have h₀ : (0 : ℤ) ≤ a := by positivity
  have hBeta := native_beta_words hD h₀ hN.le
  constructor
  · rcases Xw_bit hD h₀ hN.le with hz | hz
    · exact hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hBeta.1.mpr hz)
    revert hi
    refine Fin.cases ?_ (fun j hj => ?_) i
    · intro h
      change P.xi 0 = (a : ℤ) at h
      rw [D.top] at h
      exact ((ne_of_gt hN) (hSpan.trans h)).elim
    · have hx := rowPos_cast B j
      change (rowPos B j : ℤ) = P.xi j.succ - P.zeta (Fin.last _) at hx
      change P.xi j.succ = (a : ℤ) at hj
      rw [P.zeta_last, sub_zero, hj] at hx
      exact (hV.1 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Int.ofNat_inj.mp hx⟩)).elim
  · rcases Yw_bit hD h₀ hN.le with hz | hz
    · exact hz
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hBeta.2.mpr hz)
    revert hi
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · intro h
      change P.zeta (Fin.last _) = (a : ℤ) at h
      rw [P.zeta_last] at h
      have hp : (0 : ℤ) < a := by exact_mod_cast ha
      exact ((ne_of_gt hp) h.symm).elim
    · have hx := colPos_cast B j
      change (colPos B j : ℤ) = P.zeta j.castSucc - P.zeta (Fin.last _) at hx
      change P.zeta j.castSucc = (a : ℤ) at hj
      rw [P.zeta_last, sub_zero, hj] at hx
      exact (hV.2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Int.ofNat_inj.mp hx⟩)).elim

private theorem no_tail_original_initial_cap_part {N p : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hw : 0 < w) (hN : w < N + 1)
    (c : HasPhysicalSquareCutBefore D.diagram (w + 1)) (v : NoTailVacant D.diagram w) (α : Low) :
    ∃ B : Mat Low, oneTailBand D p w 0 = B.map (noTailLowerEmbedding w) ∧
      (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0 := by
  have h : 0 + (w + 1) ≤ N + 1 := by omega
  have c₀ : HasPhysicalSquareCutBefore D.diagram 0 := by
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have c₁ : HasPhysicalSquareCutBefore D.diagram (0 + (w + 1)) := by rwa [Nat.zero_add]
  have hx := (ordinary_no_tail_vacant_closed_words D hD hw hN v).1
  obtain ⟨B, hB, hr, hc⟩ := ordinary_no_tail_weak_regular_window D hD h c₀ c₁ c v
    (fun h => (Nat.not_lt_zero _ h).elim) (by simpa only [Nat.zero_add] using hx) α
  have e : ∀ a (ha : a + (w + 1) ≤ N + 1), a = 0 →
      D.Q.submatrix (strideWindow ha) (strideWindow ha) = B.map (noTailLowerEmbedding w) := by
    rintro a ha rfl
    exact hB
  refine ⟨B, ?_, hr, hc⟩
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  simp only [oneTailBand, noTailWindow, dite_eq_left h0]
  exact e _ _ (Nat.zero_mul p)

set_option maxHeartbeats 1000000 in
-- The original two source and mate gauges are retained throughout the finite-index assembly.
open scoped Classical in
/-- The unchanged original mate has a regular proper matrix on each actual
marked grid, including its true cap. Its entire regular upper part is
constant in each direction. The pole is exactly the original allocated
corner response; no individual source/mate cap equality is supplied. -/
theorem ordinary_no_tail_original_marked_energy {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hD₂ : 2 ≤ D.card) (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let h := oneTailOriginalRead H hH hNH
    let p := ω.period.toNat
    let w := ω.width
    let L := markedCapLowerField w
    let E := coframeTensor w 1 (P.right * P.left)
    let χ := noTailTopEval w (X - C α)
    ∃ B : Bool → Fin (span D) → Matrix (Fin (w + 1)) (Fin (w + 1)) L,
      (∀ σ j, let Q := oneTailBand (h σ) p w j.val
        Q = (B σ j).map (noTailLowerEmbedding w) - χ⁻¹ •
          (if j.val = 0 ∨ Q 0 (Fin.last w) = 0 then 0 else E).map (noTailLowerEmbedding w)) ∧
      (∀ σ j q, B σ j 0 q = 0) ∧ (∀ σ j i, B σ j i (Fin.last w) = 0) ∧
      (∀ σ j (i k : Fin (w + 1)), i ≤ k →
        B σ j i k = B σ ⟨0, by have := span_pos hD; omega⟩ i k) := by
  classical
  intro h p w L E χ
  let M := span D
  let F := ω.compose D
  let hF := hω.1.isConnectedSkew_compose hD
  let f := oneTailOriginalRead F hF hNF
  let inc := noTailLowerEmbedding w
  have hM : 2 ≤ M := two_le_span_of_two_le_card hD hD₂
  have hw : 0 < w := by exact_mod_cast (show (0 : ℤ) < w from hω.width_pos)
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hWbound : w < N + 1 := by
    have he : 0 < M * p := Nat.mul_pos (by omega) (by omega)
    change N + 1 = M * p + w at hN
    omega
  obtain ⟨hGeom, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hGeom hwp cf cfr
  obtain ⟨vH, vHr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  obtain ⟨S, hS₀, hS⟩ := ordinary_no_tail_original_native_regular_family hω ha hp hph hD hI
    hNF hN α hα
  have mapZero : (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) L).map inc = 0 :=
    inc.mapMatrix.map_zero
  have mapNeg (B : Matrix (Fin (w + 1)) (Fin (w + 1)) L) :
      (-B).map inc = -(B.map inc) := inc.mapMatrix.map_neg B
  have source (σ : Bool) (j : Fin M) : ∃ V : Matrix (Fin (w + 1)) (Fin (w + 1)) L,
      oneTailBand (f σ) p w j.val = (S σ).map inc + χ⁻¹ • V.map inc := by
    by_cases hj : j.val = 0
    · refine ⟨0, ?_⟩
      rw [hj, mapZero, smul_zero, add_zero]
      exact hS₀ σ
    · exact hS σ j.val (Nat.pos_of_ne_zero hj) j.isLt
  choose V hV using source
  have readBand (σ : Bool) (j : Fin M) :
      ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) L,
        let Q := oneTailBand (h σ) p w j.val
        Q = B.map inc - χ⁻¹ • (if j.val = 0 ∨ Q 0 (Fin.last w) = 0 then 0 else E).map inc ∧
        (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0 := by
    by_cases hJ : j.val = 0
    · have hc (τ : Bool) : ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) L,
          oneTailBand (h τ) p w 0 = B.map inc ∧ (∀ q, B 0 q = 0) ∧ ∀ i, B i (Fin.last w) = 0 := by
        cases τ
        · exact no_tail_original_initial_cap_part (h false) hH hw hWbound vH.2.2 vH.1 α
        · exact no_tail_original_initial_cap_part (h true) (isConnectedSkew_rotate hH)
            hw hWbound vHr.2.2 vHr.1 α
      obtain ⟨B, hB, hr, hc⟩ := hc σ
      refine ⟨B, ?_, hr, hc⟩
      simpa only [hJ, true_or, ite_true, mapZero, smul_zero, sub_zero] using hB
    · have hB := ordinary_no_tail_original_regular_windows hω ha hp hph hD hI hH hWhole
        hNF hNH hN P hα j.val (Nat.pos_of_ne_zero hJ) j.isLt σ
      obtain ⟨B, hB, hr, hc, _⟩ := hB
      exact ⟨B, by simpa only [hJ, false_or] using hB, hr, hc⟩
  choose B hB using readBand
  let C (σ : Bool) (j : ℕ) := if hJ : j < M then B σ ⟨j, hJ⟩ else 0
  let Sp (σ : Bool) (j : ℕ) := if hJ : j < M then V σ ⟨j, hJ⟩ else 0
  let Hp (σ : Bool) (j : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) L :=
    -(if j = 0 ∨ oneTailBand (h σ) p w j 0 (Fin.last w) = 0 then 0 else E)
  have hFirst (σ : Bool) (j : ℕ) (_ : 0 < j) (hJ : j < M) (q : Fin (w + 1)) : C σ j 0 q = 0 := by
    dsimp only [C]
    rw [dite_eq_left hJ]
    exact (hB σ ⟨j, hJ⟩).2.1 q
  have hSplit (σ : Bool) (j : ℕ) (hJ : j < M) :
      oneTailBand (h σ) p w j = (C σ j).map inc + χ⁻¹ • (Hp σ j).map inc := by
    dsimp only [C, Hp]
    rw [dite_eq_left hJ, mapNeg, smul_neg, ← sub_eq_add_neg]
    exact (hB σ ⟨j, hJ⟩).1
  have hSource (σ : Bool) (j : ℕ) (hJ : j < M) :
      oneTailBand (f σ) p w j = (S σ).map inc + χ⁻¹ • (Sp σ j).map inc := by
    dsimp only [Sp]
    rw [dite_eq_left hJ]
    exact hV σ ⟨j, hJ⟩
  have hUpper := ordinary_no_tail_regular_stationarity hF hH hWhole hNF hNH hN hw hwp hM
    cf cfr ch chr α C S Hp Sp hFirst hSplit hSource
  refine ⟨B, fun σ j => (hB σ j).1, fun σ j => (hB σ j).2.1,
    fun σ j => (hB σ j).2.2, fun σ j i k hik => ?_⟩
  have hz : 0 < M := by have := span_pos hD; change 0 < span D; omega
  have ht := hUpper σ j.val j.isLt i k hik
  have hj : (j : ℕ) < M := j.isLt
  simpa only [C, dif_pos hj, dif_pos hz, Fin.eta] using ht

end SkewRestorationBash
