-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/ClassTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/ClassTransport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/ClassTransport.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.ProfileBridge

/-!
# Class transport on actual zero-free diagrams

Supports `prop:core-full` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`profile_class_transport` restates the exact transport of zero-free classes
(`SkewClassInflation.zeroFree_class_transport`) on actual connected skew diagrams: every connected
diagram with the function of a zero-free non-line profile `Q` is, up to translation, the cell
inflation of the cell diagram of a profile in the class of the erosion of `Q`
(`erodedProfile`); conversely the inflation of every profile in that class is zero-free and has
the function of `Q`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative

theorem profile_class_transport {n : ℕ} (Q : SkewClassInflation.Profile n) (hz : Q.ZeroFree)
    (hl : ¬ Q.IsLine) :
    ∃ h : Profile.CanDeflate 1 Q,
      (∀ H : Diagram, IsConnectedSkew H → cellSchur H = profileSchur Q →
        ∃ (m : ℕ) (R : SkewClassInflation.Profile m) (u : ℤ × ℤ),
          H = translate u (profileCells (Profile.inflate 1 R)) ∧
            profileSchur R = profileSchur (Profile.deflate 1 Q h)) ∧
      (∀ (m : ℕ) (R : SkewClassInflation.Profile m),
        profileSchur R = profileSchur (Profile.deflate 1 Q h) →
          (Profile.inflate 1 R).ZeroFree ∧ profileSchur (Profile.inflate 1 R) = profileSchur Q) := by
  obtain ⟨h, hbij, hall⟩ := zeroFree_class_transport Q hz hl
  refine ⟨h, fun H hH hS => ?_, fun m R hR => ?_⟩
  · obtain ⟨m, R', u, hu⟩ := exists_profile_cells hH
    have hR' : profileSchur R' = profileSchur Q := by
      rw [← cellSchur_profileCells R' u, ← hu]; exact hS
    obtain ⟨hc, hmem, hinf, -⟩ := hall ⟨m, R'⟩ hR'
    refine ⟨m, Profile.deflate 1 R' hc, u, ?_, hmem⟩
    rw [Profile.inflate_deflate]; exact hu
  · have hmem : (⟨m, R⟩ : ConnectedProfile) ∈
        ConnectedProfile.schurClass ⟨n, Profile.deflate 1 Q h⟩ := hR
    have himg := hbij.1 hmem
    obtain ⟨-, -, -, hzf⟩ := hall _ himg
    exact ⟨hzf, himg⟩

end SkewRibbonPeriod
