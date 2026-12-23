-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/RootTransport.lean (imported by the absorbed window-exit modules)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/RootTransport.lean (dependency closure of the cell admission)
import SkewGluing.Lines
import SkewAreaInduction.ChildKeys
import SkewAreaInduction.OwnerPartition

/-!
# Original and lower rootedness transport

The key theorem compares already rooted mates.  At a smaller area the joint package can also
supply rootedness; at the current area the caller must construct an actual chart.
-/

namespace SkewAreaInduction

open SkewGluing

variable {F H : Diagram} {χ : Chart} {n : ℕ}

/-- Equal keys transport a source-minimal chart to the specified mate's actual fiber. -/
theorem mem_fiber_of_equal_key {ψ : Chart} (hψ : ψ.IsSourceMinimal H)
    (hkey : χ.key = ψ.key) : H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  rw [fiberClass_eq_of_key_eq hkey]
  exact hψ.1.mem_fiberClass_parent hψ.2.1

/-- The lower key package suffices when both actual operands are already rooted. -/
theorem mem_fiber_of_lower_rooted_mate (hK : KeyInvarianceLE n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card ≤ n) (hχ : χ.IsSourceMinimal F) (hroot : HasProperChart H) :
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨ψ, hψ⟩ := exists_isSourceMinimal_of_rooted hroot
  exact mem_fiber_of_equal_key hψ (hK F H hF hH hs hn ⟨χ, hχ.1, hχ.2.1⟩ hroot χ ψ hχ hψ)

/-- At an original of area `n + 1`, the joint package supplies a chart only below it. -/
theorem mem_fiber_of_strict_lower_mate (hJ : JointPackage n)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card < n + 1) (hχ : χ.IsSourceMinimal F) :
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hbelow : F.card ≤ n := Nat.lt_succ_iff.mp hn
  have hR := ((terminalRigidityLE_iff n).mp hJ.1).1
  exact mem_fiber_of_lower_rooted_mate hJ.2 hF hH hs hbelow hχ
    (hR F H hF hH hs hbelow ⟨χ, hχ.1, hχ.2.1⟩)

/-- Restoration on a specified mate of an actual proper line-inner chart. -/
theorem has_proper_chart_of_line_inner_mate (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F)
    (hline : LineInner χ.ω) (hH : IsSkew H) (hs : cellSchur F = cellSchur H) : HasProperChart H := by
  have hparent : cellSchur χ.parent = cellSchur F := cellSchur_parent_eq hchart
  obtain ⟨ψ, hlegal, _, _, hψ⟩ := hχ.exists_chart_of_line hline hH (hs.symm.trans hparent.symm)
  exact ⟨ψ, hlegal, hψ⟩

/-- An actual whole-equal proper composite witnesses existence, even if it is neither input. -/
theorem exists_rooted_witness_of_chart {G : Diagram} {ψ : Chart} (hG : IsConnectedSkew G)
    (hs : cellSchur G = cellSchur F) (hproper : ψ.IsProperLegal) (hchart : ψ.IsChartOf G) :
    ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = cellSchur F ∧ HasProperChart X :=
  ⟨G, hG, hs, ψ, hproper, hchart⟩

/-- The historical chartless-original handlers imply the two exact current-area obligations. -/
theorem restore_exists_of_owner_handlers
    (hA : ∀ F H : Diagram, OwnerPureDiagonal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → F.card = n → ¬ HasProperChart F → RotationMates F H)
    (hC : ∀ F H : Diagram, OwnerStrictBelowDiagonal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → F.card = n → ¬ HasProperChart F → RotationMates F H)
    (hE : ∀ F H : Diagram, OwnerOffDiagonalTie F → IsConnectedSkew H →
      cellSchur F = cellSchur H → F.card = n → ¬ HasProperChart F → RotationMates F H) :
    RestoreAt n ∧ ExistsAt n := by
  apply (terminalRigidityAt_iff n).mp
  intro F H hF hH hs hn hroot
  rcases (owner_partition hF).1 with ha | hc | he
  · exact hA F H ha hH hs hn hroot
  · exact hC F H hc hH hs hn hroot
  · exact hE F H he hH hs hn hroot

end SkewAreaInduction
