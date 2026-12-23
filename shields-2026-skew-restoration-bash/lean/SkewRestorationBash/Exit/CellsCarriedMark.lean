/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsData

/-!
# The carried mark with its overlap and attachment

`cells_exit_mark` returns a legal mark on the mate's child with the source's period and width.  The
mark it comes from is the original mark carried to the child: its lower copy is a translate of the
source's lower copy and its attachment case and displacement are the source's, or, when the carried
inner is the half-turn of the child, those of the half-turn (attachment case exchanging (c) and
(d), lower copy the half-turn of the translated upper copy).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

theorem cells_exit_mark_carried {n : ℕ} (hJ : JointPackage n) {F H Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hY : Y ∈ edgeComponents (interior H)) (hYs : cellSchur Y = cellSchur χ.ω.E) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.E = Y ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
      ∃ a b : ℤ × ℤ,
        (ω.W = SkewGluing.translate a (SkewGluing.translate b χ.ω.W) ∧ ω.case = χ.ω.case ∧
          ω.v = χ.ω.v) ∨
        (ω.W = SkewGluing.rotate (SkewGluing.translate χ.ω.v
            (SkewGluing.translate a (SkewGluing.translate b χ.ω.W))) ∧
          ω.case = χ.ω.case.rotate ∧ ω.v = χ.ω.v) := by
  have hYc : IsConnectedSkew Y := isConnectedSkew_component
    (CornerGluing.IsSkew.interior hH.1) hY
  obtain ⟨Z, hZ, hω, hE, hper, hwid, hcase, hv, -⟩ :=
    uniform_original_mark_admission hJ hχ hn hYc hYs.symm
  rcases hZ with rfl | rfl
  · exact ⟨_, hω, hE, hper, hwid, sw Z, -(sw χ.ω.E), Or.inl ⟨rfl, hcase, hv⟩⟩
  · refine ⟨MarkedInner.rotate _, MarkedInner.isLegal_rotate hω, ?_, ?_, ?_, sw (SkewGluing.rotate Y), -(sw χ.ω.E),
      Or.inr ⟨?_, ?_, ?_⟩⟩
    · change SkewGluing.rotate _ = Y
      rw [hE, SkewGluing.rotate_rotate]
    · rw [MarkedInner.period_rotate]; exact hper
    · rw [MarkedInner.width_rotate]; exact hwid
    · rfl
    · exact congrArg AttachCase.rotate hcase
    · exact hv

end SkewRestorationBash
