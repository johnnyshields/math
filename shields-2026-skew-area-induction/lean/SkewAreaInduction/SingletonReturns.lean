import SkewAreaInduction.CurrentRootTransport
import SkewAreaInduction.StrictSingleton

/-!
# Original-root consumers of an aligned singleton packet

A supplied coherent frame on the actual cofaces of the specified mate produces its chart.
The already established parent equality then permits either an existence witness or, with the
lower joint package and source minimum, a prescribed-fiber return.
-/

namespace SkewAreaInduction

open SkewGluing MarkedInner

variable {F H : Diagram} {G : SingletonGeometry F} {G' : SingletonGeometry H}
variable {ω : MarkedInner} {s t : ℤ} {A B : Diagram}

/-- The aligned chart on the actual mate is a rooted representative of the original whole.
The weak pivot and unordered coface equalities are not substituted for the parent equality. -/
theorem SingletonFullPacket.root_witness_of_aligned_mate (P : SingletonFullPacket G G')
    (hω : ω.IsLegal) (hf : 2 ≤ ω.period) (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hL : (⟨A, ω⟩ : Chart).IsChartOf G'.L) (hR : (⟨B, ω⟩ : Chart).IsChartOf G'.R)
    (hp : ω.period ∣ (span G'.P : ℤ)) (ht : ω.period ∣ (span G'.T : ℤ))
    (hx : G'.x % ω.period ∈ holesB ω.case s t) (hb : G'.b % ω.period ∈ holesA ω.case s t) :
    ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = cellSchur F ∧ HasProperChart X :=
  ⟨H, G'.connectedF, P.original.symm,
    G'.rooted_of_aligned_cofaces hω hf hph hA hB hL hR hp ht hx hb⟩

/-- The supplied common-frame constructor roots the specified mate before the current-area
key theorem is called. No rootedness of that mate is assumed. -/
theorem SingletonFullPacket.mem_fiber_of_aligned_mate (P : SingletonFullPacket G G')
    {n : ℕ} (hJ : JointPackage n) (hn : F.card = n + 1) {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hω : ω.IsLegal) (hf : 2 ≤ ω.period) (hph : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hL : (⟨A, ω⟩ : Chart).IsChartOf G'.L) (hR : (⟨B, ω⟩ : Chart).IsChartOf G'.R)
    (hp : ω.period ∣ (span G'.P : ℤ)) (ht : ω.period ∣ (span G'.T : ℤ))
    (hx : G'.x % ω.period ∈ holesB ω.case s t) (hb : G'.b % ω.period ∈ holesA ω.case s t) :
    H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  mem_fiber_of_current_rooted_mate hJ G.connectedF G'.connectedF P.original hn hχ
    (G'.rooted_of_aligned_cofaces hω hf hph hA hB hL hR hp ht hx hb)

end SkewAreaInduction
