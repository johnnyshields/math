/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# The offset-\(d\) diagonal of an adjacent change, at the selected prime

For a connected prime \(\pi\) of span \(d\) and two windows of an actual reading at positive
starts, the offset-\(d\) entries of the normalized change between the windows, at a greatest
diagonal, are the raw differences.  Cleared by the monic \(\delta\) of the prime, each such entry
lies in the local ring of the prime, with residue the signed difference of the placed-prime
indicators of its two corners.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
/-- The placed-prime indicator at a pair of seats. -/
noncomputable def placedBit {N : ℕ} (H : NoTailRead N) (i j : Fin (N + 1)) (π : Lambda) : ℤ :=
  if OrdinaryPlacedPrivatePrime H i j π then 1 else 0

/-- The change of two raw offset-\(d\) entries, cleared by the monic of the prime, is regular with
residue the negative change of the placed-prime indicators. -/
theorem raw_pair_residue {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N : ℕ} (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (i₁ j₁ i₂ j₂ : Fin (N + 1)) (h₁ : 0 < i₁.val) (h₂ : 0 < i₂.val)
    (e₁ : j₁.val = i₁.val + CornerGluing.span D) (e₂ : j₂.val = i₂.val + CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) *
          (ordinaryPrivateRaw H i₂ j₂ - ordinaryPrivateRaw H i₁ j₁) ∧
      c.regularResidue z =
        -(((placedBit H i₂ j₂ (CornerGluing.cellSchur D hD.1) -
          placedBit H i₁ j₁ (CornerGluing.cellSchur D hD.1) : ℤ)) :
            OtherField c.top) := by
  classical
  obtain ⟨z₁, hz₁, hr₁⟩ := ordinary_private_raw_span_residue c H hH i₁ j₁ h₁ e₁
  obtain ⟨z₂, hz₂, hr₂⟩ := ordinary_private_raw_span_residue c H hH i₂ j₂ h₂ e₂
  refine ⟨z₂ - z₁, ?_, ?_⟩
  · rw [map_sub, hz₁, hz₂, mul_sub]
  · rw [map_sub, hr₁, hr₂]
    unfold placedBit
    by_cases a : OrdinaryPlacedPrivatePrime H i₁ j₁ (CornerGluing.cellSchur D hD.1) <;>
      by_cases b : OrdinaryPlacedPrivatePrime H i₂ j₂ (CornerGluing.cellSchur D hD.1) <;>
      simp [a, b]

/-- **The residue of the offset-\(d\) diagonal of a window change.**  At a greatest displacement
\(d\) of the change between the windows of an actual reading at positive starts \(a,b\) with genuine
cuts, each entry on the offset-\(d\) diagonal, cleared by the monic, is regular at the prime with
residue the negative change of the placed-prime indicators of its corners. -/
theorem window_diag_residue {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N : ℕ} (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    {w a b : ℕ} (ha : a + (w + 1) ≤ N + 1) (hb : b + (w + 1) ≤ N + 1) (ha0 : 0 < a) (hb0 : 0 < b)
    (a₀ : HasPhysicalSquareCutBefore H.diagram a)
    (a₁ : HasPhysicalSquareCutBefore H.diagram (a + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore H.diagram b)
    (b₁ : HasPhysicalSquareCutBefore H.diagram (b + (w + 1)))
    (hcut : BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow H b (w + 1) - noTailWindow H a (w + 1)))
    (i j : Fin (w + 1)) (hij : j.val = i.val + CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) *
          (noTailWindow H b (w + 1) - noTailWindow H a (w + 1)) i j ∧
      c.regularResidue z =
        -(((placedBit H (strideWindow hb i) (strideWindow hb j) (CornerGluing.cellSchur D hD.1) -
          placedBit H (strideWindow ha i) (strideWindow ha j) (CornerGluing.cellSchur D hD.1) :
            ℤ)) : OtherField c.top) := by
  obtain ⟨-, hd⟩ := ordinary_balanced_actual_raw_diagonal H ha hb a₀ a₁ b₀ b₁ hcut
  rw [hd i j hij]
  exact raw_pair_residue c H hH (strideWindow ha i) (strideWindow ha j) (strideWindow hb i)
    (strideWindow hb j) (by change 0 < a + i.val; omega) (by change 0 < b + i.val; omega)
    (by change a + j.val = a + i.val + _; omega) (by change b + j.val = b + i.val + _; omega)
  |>.imp fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩

end SkewRestorationBash
