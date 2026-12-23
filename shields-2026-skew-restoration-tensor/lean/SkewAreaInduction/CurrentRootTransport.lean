-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/CurrentRootTransport.lean (imported by the absorbed window-exit modules)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/CurrentRootTransport.lean (dependency closure of the cell admission)
import SkewAreaInduction.KeyAssembly
import SkewAreaInduction.RootTransport

/-!
# Current-area fiber membership after restoration

The current-area key theorem compares already rooted mates. A chart of the specified mate is
an explicit input, not a conclusion of the key comparison.
-/

namespace SkewAreaInduction

open SkewGluing

/-- Any proper chart of the specified current-area mate suffices for the prescribed fiber. -/
theorem mem_fiber_of_current_rooted_mate {n : ℕ} (hJ : JointPackage n)
    {F H : Diagram} {χ : Chart}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hχ : χ.IsSourceMinimal F) (hroot : HasProperChart H) :
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨ψ, hψ⟩ := exists_isSourceMinimal_of_rooted hroot
  exact mem_fiber_of_equal_key hψ
    (keyInvarianceAt_succ hJ F H hF hH hs hn ⟨χ, hχ.1, hχ.2.1⟩ hroot χ ψ hχ hψ)

end SkewAreaInduction
