/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveCorner
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerProps
import SkewRestorationBash.LiveCapAssembly

/-!
# The exact live corner value from literal live boards

If every occupied corner of a band window carries the words of the whole diagram \(U\) (the
conclusion of the live-cap lemma, read at each pin), then every occupied corner has the exact
value \(-\chi^{-1}\) with \(\chi\) the monic of \(U\).
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The conclusion of the live-cap assembly, as a proposition: the true caps of both directions
have exactly the proper columns of \(U\) and all but one of its full rows. -/
def OrdinaryLiveCapConclusion {w r : ℕ} (D : Bool → SkewCofactorIndependence.BetaDiagram (r + 1))
    (rows cols : Bool → Finset (Fin (w + 1))) : Prop :=
  ∀ σ, (cols σ).map Fin.valEmbedding = SkewCoframeRigidity.Coframe.colSet (D σ) ∧
    ∃ s ∈ insert w (SkewCoframeRigidity.Coframe.rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
      (rows σ).map Fin.valEmbedding = (insert w (SkewCoframeRigidity.Coframe.rowSet (D σ))).erase s

/-- Literal live boards at every interior pin give the exact occupied corner value. -/
theorem ordinaryLiveCornerValue_of_plain {N : ℕ} (read : Bool → NoTailRead N) (p w M : ℕ) (hp : 0 < p)
    (hD : ∀ σ, IsConnectedSkew (read σ).diagram) {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w)
    (hcut₀ : ∀ σ k, 0 < k → k < M → HasPhysicalSquareCutBefore (read σ).diagram (k * p))
    (hcut₁ : ∀ σ k, 0 < k → k < M →
      HasPhysicalSquareCutBefore (read σ).diagram (k * p + (w + 1)))
    (hfit : ∀ k, k < M → k * p + (w + 1) ≤ N + 1)
    (hplain : ∀ σ k, 0 < k → k < M → OccupiedCornerIsPlain (read σ) p w k U) :
    OrdinaryLiveCornerValue read p w M (noTailPanelMonic (cellProfile U).2) := by
  intro σ k hk hkM hne
  have hh := hfit k hkM
  have hband : oneTailBand (read σ) p w k = (read σ).Q.submatrix (strideWindow hh)
      (strideWindow hh) := dite_eq_left hh
  have hne' := hne
  have hplain' := hplain σ k hk hkM hne
  have := live_window_corner (read σ) (hD σ) (a := k * p) (w := w)
    (Nat.mul_pos hk hp) hh (hcut₀ σ k hk hkM) (hcut₁ σ k hk hkM) hU hUw hplain'
  rw [hband]
  exact this.1

end SkewRestorationBash
