/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralLowDiagonal
import SkewRestorationClock.CentralOriginalR2Data

/-!
# Original adjacent physical R2 readout

The two original central boards supply low diagonals; the real exceptional
row and full incoming response are paid by the grid data. The shift is the
single tied positive physical raw at this offset.
-/

open scoped Matrix

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior)
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)

/-- The regular reduction of one full derivative, with both moving
connection terms retained and the same actual matrices on both sides. -/
structure CentralR2Reduction (S : ℕ) {d : ℕ}
    (T W A B D : Matrix (Fin d) (Fin d) CohField) : Prop where
  leftRegular : ∀ i j, centralInfinity S (A i j) ≤ 1
  rightRegular : ∀ i j, centralInfinity S (B i j) ≤ 1
  shiftRegular : ∀ i j, centralInfinity S (T i j) ≤ 1
  movingRegular : ∀ i j, centralInfinity S (W i j) ≤ 1
  derivativeRegular : ∀ i j, centralInfinity S (D i j) ≤ 1
  projection :
    let v := centralInfinity S
    let ρ := IsLocalRing.residue v.valuationSubring
    (regularMatrix v D derivativeRegular).map ρ =
      pathEdge ((regularMatrix v T shiftRegular).map ρ) ((regularMatrix v W movingRegular).map ρ)
        ((regularMatrix v A leftRegular).map ρ) ((regularMatrix v B rightRegular).map ρ)

/-- The exact original R2 observation at arbitrary consecutive central
windows. Both diagonal boards are those obtained from their real cuts. -/
theorem central_original_adjacent_r2 {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty) (hD : IsConnectedSkew D)
    (hwhole : cellSchur D = cellSchur (η.compose C)) {n d c : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : η.period.toNat = η.width + 1 + (d + 1)) (q : Fin (d + 1))
    (ha : c + (η.width + 1) + (d + 1) ≤ n + 1)
    (hb : c + (η.width + 1) + η.period.toNat + (d + 1) ≤ n + 1)
    (hBig : c + 2 * η.period.toNat ≤ n + 1)
    (ht : η.period.toNat + q.val < n + 1)
    (A : CentralReadingBoard hTop ha) (B : CentralReadingBoard hTop hb)
    (hFirst : GridBoundaryReturn D η.period.toNat (η.period.toNat + η.width) η.period.toNat)
    (hLeft : GridBoundaryReturn D c (η.period.toNat + η.width) (η.width + 1))
    (hPrivate : GridBoundaryReturn D c (η.period.toNat + η.width) η.period.toNat)
    (hRight : GridBoundaryReturn D (c + η.period.toNat)
      (η.period.toNat + η.width) η.period.toNat) :
    let p := η.period.toNat
    let S := p + η.width
    let t : Fin (n + 1) := ⟨p + q.val, ht⟩
    let Q := (wholePhysicalCoframeCap (cellProfile D).2 hTop).normalized
    let coeff := columnCoefficients (Q *ᵥ Pi.single t 1)
    let W := Shields.toeplitzLower (fun r => coeff (p + r)) (d + 1)
    let T := ordinaryStrideShift CohField (d + 1) q.val
    let D₀ := (matrixDerivative (rawLetterDerivation t.val) Q).submatrix
      (strideWindow hb) (strideWindow ha)
    CentralR2Reduction S T W (Q.submatrix (strideWindow ha) (strideWindow ha))
      (Q.submatrix (strideWindow hb) (strideWindow hb)) D₀ := by
  let p := η.period.toNat
  let w := η.width
  let S := p + w
  let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  have hp' : p = w + 1 + (d + 1) := hp
  change c + 2 * p ≤ n + 1 at hBig
  have hp₁ : 0 < p := by omega
  let v : Fin (n + 1) := ⟨c, by omega⟩
  let t : Fin (n + 1) := ⟨p + q.val, ht⟩
  let u : Fin (n + 1) := ⟨c + t.val, by
    have hq := q.isLt
    change c + (p + q.val) < n + 1
    omega⟩
  have hSmall : c + (S + 1) ≤ n + 1 := by dsimp only [S]; omega
  obtain ⟨hLow, hShape, γ, hγ, hχ⟩ := central_original_first_band hη hq hC hC₂ hd hne hD
    hwhole hTop hFirst
  have hb' : c + p + (w + 1) + (d + 1) ≤ n + 1 := by omega
  have hw' : strideWindow hb = strideWindow hb' := by
    funext i
    apply Fin.ext
    change c + (w + 1) + p + i.val = c + p + (w + 1) + i.val
    omega
  obtain ⟨hLeft', hRight', hRow, hHigh⟩ := central_original_adjacent_grid_geometry hη hq hC hC₂ hd
    hne hD hwhole v hTop hp ha hb' hSmall hLeft hPrivate hRight
  have hUpper (i : Fin (d + 1)) (k : Fin (n + 1))
      (hk : c + (w + 1) + p + (d + 1) ≤ k.val) : G.normalized (strideWindow hb i) k = 0 := by
    rw [hw']
    exact hRight' i k (by change c + η.period.toNat + η.period.toNat ≤ k.val; omega)
  have hAlow := CentralReadingBoard.diagonal_low hTop ha A (show d + 1 ≤ p by omega) hLow
  have hBlow := CentralReadingBoard.diagonal_low hTop hb B (show d + 1 ≤ p by omega) hLow
  obtain ⟨hAr, hBr, hTr, hWr, hDr, he⟩ := physical_central_r2_of_original_bands
    G q t v u (by rfl) ha hb (by change c + (w + 1) = c + w + 1; omega)
    hp rfl (by rfl) hBig hSmall χ γ hχ hγ hLow hShape hLeft' hUpper hAlow hBlow hRow
    (fun _ => hHigh)
  exact ⟨hAr, hBr, hTr, hWr, hDr, he⟩

end SkewRestorationClock
