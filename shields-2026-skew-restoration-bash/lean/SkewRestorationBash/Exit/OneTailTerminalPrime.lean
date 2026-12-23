/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailTerminalPlaced
import SkewRestorationBash.OrdinaryBalancedPrivateResidues

/-!
# The connected terminal component of the source cap

The last square component of the source cap, starting at \(c\) and ending at \(w\), is a connected
skew shape \(U\) of span \(w-c\), and its corner at the seats \((c,w)\) is a placed copy of its
Schur function \(\pi=s_U\) in the source reading.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

namespace BlockCorner

theorem source_terminal_prime {F : Diagram} (hF : IsConnectedSkew F) {N w : ℕ}
    (hNF : span F = N + 1) (hcut : HasPhysicalSquareCutBefore F (w + 1)) {c : Fin (w + 1)}
    (hs : ReaderStart (OneTailActualCap.ofCut F w hcut) c) :
    ∃ (U : Diagram) (hU : IsConnectedSkew U) (hc : c.val < N + 1) (hw : w < N + 1),
      span U = w - c.val ∧
        OrdinaryPlacedPrivatePrime (oneTailOriginalRead F hF hNF false) ⟨c.val, hc⟩ ⟨w, hw⟩
          (cellSchur U) := by
  have hpl := readerStart_placed (OneTailActualCap.ofCut F w hcut) hcut hs
  obtain ⟨U, hU, hspan, hb, cL, cR, hwords⟩ :=
    ordinary_placed_private_words (oneTailOriginalRead F hF hNF false) hF hs.pos hpl
  refine ⟨U, hU, by omega, hb, hspan, ?_⟩
  exact ⟨U, hU, rfl, by simp; omega, cL, cR, fun k hk => hwords k (by omega)⟩

end BlockCorner

end SkewRestorationBash
