/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerBits

/-!
# Corner reflection and the value of an occupied corner

The statements still needed to discharge the reflection and corner inputs of the one-tail chain,
in terms of the top corners of the marked bands.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- The top corner of the band of the turned reading at the pin \(k\) is that of the forward
reading at the reflected pin \(M-k\). -/
def OrdinaryCornerReflection {N : ℕ} (read : Bool → NoTailRead N) (p w M : ℕ) : Prop :=
  ∀ k, 0 < k → k < M →
    oneTailBand (read true) p w k 0 (Fin.last w) =
      oneTailBand (read false) p w (M - k) 0 (Fin.last w)

/-- Reflection of the top corners gives reflection of the corner bits. -/
theorem cornerBits_reflect_of_cornerReflection {N : ℕ} {read : Bool → NoTailRead N}
    {p w M : ℕ} (h : OrdinaryCornerReflection read p w M) :
    ∀ k, 0 < k → k < M →
      readingCornerBits read p w true k = readingCornerBits read p w false (M - k) := by
  intro k hk hkM
  unfold readingCornerBits cornerBit
  rw [h k hk hkM]

/-- An occupied top corner of a band has the exact value \(-\chi^{-1}\). -/
def OrdinaryLiveCornerValue {N : ℕ} (read : Bool → NoTailRead N) (p w M : ℕ) (χ : CohField) :
    Prop :=
  ∀ σ k, 0 < k → k < M → oneTailBand (read σ) p w k 0 (Fin.last w) ≠ 0 →
    oneTailBand (read σ) p w k 0 (Fin.last w) = -χ⁻¹

/-- With the exact corner value, an occupied corner has the value the calibrated tensor
requires, and the defect corner vanishes there. -/
theorem defect_corner_zero_of_live {c Zc U χ : CohField} (hc : c = -χ⁻¹)
    (hZ : Zc = 0) (hU : U = χ⁻¹) : c - Zc + U = 0 := by
  rw [hc, hZ, hU]
  ring

end SkewRestorationBash
