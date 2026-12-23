/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsPrivateLive

/-!
# Regular marked panels of the original live mate

A zero panel is compared to its genuinely reflected complementary grid
before its final flag is removed. Both original direction gauges are then
lower-field units, and the displayed regular part is the full actual
proper marked inverse.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

local notation "Kphys" => PhysicalCoframeField

private theorem no_tail_regular_grid_bound {N M p w j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

private theorem no_tail_regular_grid_band {N p w j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

open scoped Classical in
/-- Every original interior marked window has its actual lower proper part;
its full pole is either absent or is the same normalized live tensor. There
is no extra flag premise on a split zero before the original comparison. -/
theorem ordinary_no_tail_original_regular_windows {ω : MarkedInner} {D H : Diagram} {N : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hNF : span (ω.compose D) = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = span D * ω.period.toNat + ω.width)
    {α : markedCapLowerField ω.width} {g : (PowerSeries (markedCapLowerField ω.width))ˣ}
    {A : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile ω.W).2) g α A)
    (hα : noTailTopEval ω.width (X - C α) = noTailPanelMonic (cellProfile ω.W).2) :
    let h := oneTailOriginalRead H hH hNH
    let p := ω.period.toNat
    let w := ω.width
    let T := coframeTensor w 1 (P.right * P.left)
    ∀ j, 0 < j → j < span D → ∀ σ,
      let R := oneTailBand (h σ) p w j
      ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) (markedCapLowerField w),
        R = B.map (noTailLowerEmbedding w) - (noTailTopEval w (X - C α))⁻¹ •
          (if R 0 (Fin.last w) = 0 then 0 else T).map (noTailLowerEmbedding w) ∧
        (∀ q, B 0 q = 0) ∧ (∀ i, B i (Fin.last w) = 0) ∧
        (R 0 (Fin.last w) = 0 → Yw (h σ).diagram ((j * p : ℕ) : ℤ) = 0 ∧
          Xw (h σ).diagram ((j * p + w : ℕ) : ℤ) = 0) := by
  classical
  intro h p w T j hj hjM σ R
  let F := ω.compose D
  let M := span D
  let k := M - j
  have hF := hω.1.isConnectedSkew_compose hD
  have hwp : w < p := by
    exact_mod_cast (show (w : ℤ) < p by
      rw [hω.1.period_toNat_cast]; exact hω.width_lt_period)
  have hp₀ : 0 < p := by omega
  have hp₁ : 0 < j * p := Nat.mul_pos hj hp₀
  have hk : 0 < k := by dsimp only [k, M]; omega
  have hkM : k < M := by dsimp only [k]; omega
  have hp₂ : 0 < k * p := Nat.mul_pos hk hp₀
  have hSize : j * p + k * p + w = N + 1 := by
    rw [← Nat.add_mul, show j + k = M by dsimp only [k]; omega, ← hN]
  have h₁ := no_tail_regular_grid_bound hN hwp hjM
  have h₂ := no_tail_regular_grid_bound hN hwp hkM
  obtain ⟨hs, cf, cfr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨ch, chr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hs hwp cf cfr
  obtain ⟨hv, hvr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hWhole
  have rowRead (i : ℕ) (hi : 0 < i) (hiM : i < M) (τ : Bool)
      (b : i * p + (w + 1) ≤ N + 1) (q : Fin (w + 1)) :
      (h τ).Q (strideWindow b 0) (strideWindow b q) =
        if (h τ).Q (strideWindow b 0) (strideWindow b (Fin.last w)) = 0 then 0 else
          noTailLiveRow w α (P.right * P.left) q := by
    have hh := (ordinary_no_tail_original_mate_rows hω ha hp hph hD hI
      hH hWhole hNF hNH hN hi hiM P hα).1 τ q
    rw [no_tail_regular_grid_band (h τ) b] at hh
    exact hh
  have c (τ : Bool) (i : ℕ) (hi : 0 < i) (hiM : i < M) :
      HasPhysicalSquareCutBefore (h τ).diagram (i * p) ∧
        HasPhysicalSquareCutBefore (h τ).diagram (i * p + (w + 1)) := by
    cases τ
    · exact ⟨ch.1 i hi hiM.le, by have c := ch.2 i hiM; rw [Nat.add_assoc] at c; exact c⟩
    · exact ⟨chr.1 i hi hiM.le, by have c := chr.2 i hiM; rw [Nat.add_assoc] at c; exact c⟩
  have hzFlags (R S : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (hS : S.diagram = rotate R.diagram) (hRsize : span R.diagram = N + 1)
      (cR₀ : HasPhysicalSquareCutBefore R.diagram (j * p))
      (cR₁ : HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)))
      (cS₀ : HasPhysicalSquareCutBefore S.diagram (k * p))
      (cS₁ : HasPhysicalSquareCutBefore S.diagram (k * p + (w + 1)))
      (hZ : R.Q (strideWindow h₁ 0) (strideWindow h₁ (Fin.last w)) = 0)
      (hRrow : ∀ q, R.Q (strideWindow h₁ 0) (strideWindow h₁ q) = 0)
      (hSrow : S.Q (strideWindow h₂ 0) (strideWindow h₂ (Fin.last w)) = 0 →
        ∀ q, S.Q (strideWindow h₂ 0) (strideWindow h₂ q) = 0) :
      Yw R.diagram ((j * p : ℕ) : ℤ) = 0 ∧ Xw R.diagram ((j * p + w : ℕ) : ℤ) = 0 := by
    have he := ordinary_no_tail_marked_corner_turn R S hR hS h₁ h₂ hp₁ hp₂ hSize
      cR₀ cR₁ cS₀ cS₁
    exact ordinary_no_tail_zero_end_flags R S hR hS hRsize hp₁ hp₂ h₁ h₂ hSize
      cR₀ cR₁ cS₀ cS₁ hRrow (hSrow (he.trans hZ))
  have hVacant (τ : Bool) (hZ : oneTailBand (h τ) p w j 0 (Fin.last w) = 0) :
      Yw (h τ).diagram ((j * p : ℕ) : ℤ) = 0 ∧ Xw (h τ).diagram ((j * p + w : ℕ) : ℤ) = 0 := by
    rw [no_tail_regular_grid_band (h τ) h₁] at hZ
    have hRrow q := (rowRead j hj hjM τ h₁ q).trans (ite_eq_left hZ)
    cases τ
    · exact hzFlags (h false) (h true) hH rfl hNH
        (c false j hj hjM).1 (c false j hj hjM).2 (c true k hk hkM).1 (c true k hk hkM).2
        hZ hRrow (fun hh q => (rowRead k hk hkM true h₂ q).trans (ite_eq_left hh))
    · exact hzFlags (h true) (h false) (isConnectedSkew_rotate hH) SkewGluing.rotate_rotate.symm
        (span_rotate.trans hNH) (c true j hj hjM).1 (c true j hj hjM).2
        (c false k hk hkM).1 (c false k hk hkM).2 hZ hRrow
        (fun hh q => (rowRead k hk hkM false h₂ q).trans (ite_eq_left hh))
  by_cases hZ : R 0 (Fin.last w) = 0
  · have hZf := hVacant σ hZ
    have cv := c σ j hj hjM
    have hc (τ : Bool) : IsConnectedSkew (h τ).diagram := by
      cases τ
      · exact hH
      · exact isConnectedSkew_rotate hH
    have hCap (τ : Bool) : HasPhysicalSquareCutBefore (h τ).diagram (w + 1) ∧
        NoTailVacant (h τ).diagram w := by
      cases τ
      · exact ⟨hv.2.2, hv.1⟩
      · exact ⟨hvr.2.2, hvr.1⟩
    obtain ⟨B, hB, h0, h1⟩ := ordinary_no_tail_weak_regular_window (h σ) (hc σ) h₁ cv.1 cv.2
      (hCap σ).1 (hCap σ).2 (fun _ => hZf.1) hZf.2 α
    refine ⟨B, ?_, h0, h1, fun _ => hZf⟩
    change oneTailBand (h σ) p w j = _
    rw [ite_eq_left hZ, Matrix.map_zero _ (map_zero _), smul_zero, sub_zero]
    rw [no_tail_regular_grid_band (h σ) h₁]
    exact hB
  · obtain ⟨B, hB, h0, h1⟩ := (ordinary_no_tail_original_mate_rows hω ha hp hph hD hI
      hH hWhole hNF hNH hN hj hjM P hα).2 σ hZ
    refine ⟨B, ?_, h0, h1, fun h => (hZ h).elim⟩
    simpa only [ite_eq_right hZ] using hB

end SkewRestorationBash
