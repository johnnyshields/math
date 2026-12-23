/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerProps
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSectorSp
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailLiveCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpanningCalibration
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits

/-!
TODO-COPIED: mechanical TwoTail copy of `Exit/RibbonOrdinaryAsymCornerProps.lean` in the nonspanning-zero two-tail sector
(phases `(s,t)` with `s < w`, `0 < t`, bundled as `TwoTailSectorSp`); declarations are renamed with a
`tt_` prefix.
-/

/-!
# Corner reflection and the value of an occupied corner

The statements still needed to discharge the reflection and corner inputs of the one-tail chain,
in terms of the top corners of the marked bands.
-/

open scoped Matrix

namespace SkewRestorationBash

variable (W : SkewGluing.Diagram)
include W

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

/-- Reflection of the top corners gives reflection of the corner bits. -/
theorem tts_cornerBits_reflect_of_cornerReflection {N : ℕ} {read : Bool → NoTailRead N}
    {p w M : ℕ} (h : OrdinaryCornerReflection read p w M) :
    ∀ k, 0 < k → k < M →
      ttReadingCornerBits W read p w true k = ttReadingCornerBits W read p w false (M - k) := by
  intro k hk hkM
  unfold ttReadingCornerBits ttCornerBit
  rw [h k hk hkM]

/-- The corner of a band whose live-pole corner bit is set has the exact value \(-\chi^{-1}\), for
the live-pole root. -/
def tts_OrdinaryLiveCornerValue {N : ℕ} (read : Bool → NoTailRead N) (p w M : ℕ)
    (χ : CohField) : Prop :=
  ∀ σ k, 0 < k → k < M → ttCornerBit W (read σ) p w k = true →
    oneTailBand (read σ) p w k 0 (Fin.last w) = -χ⁻¹

end SkewRestorationBash
