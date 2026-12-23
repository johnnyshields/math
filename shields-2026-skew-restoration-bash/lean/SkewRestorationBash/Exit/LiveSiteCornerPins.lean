/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.LiveSiteCore
import SkewRestorationBash.Exit.LiveSiteCorner

/-!
# The top corner of the mate at every pin

At each interior pin the pair of top-corner entries of the mate is the pair of the source, in the
same or the opposite order.  When the source windows are the zero references minus a common
multiple of the pole tensor, with zero top corners, the mate's corner entry is that multiple of the
inverse pole, whichever order.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Pins

variable {w : ℕ} {n : ℕ}

/-- **The mate's top corner at every pin.** -/
theorem live_site_corner_pins {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) {M p : ℕ}
    (hNF : span F = n + 1) (hNH : span H = n + 1)
    (hFTop : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHTop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = M * p + w) (hp : w < p) (hw0 : 0 < w)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (c : CohField) (ZS ZS' Ucor : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hZS : ZS 0 (Fin.last w) = 0) (hZS' : ZS' 0 (Fin.last w) = 0)
    (hU : Ucor 0 (Fin.last w) = c)
    (ε : ℕ → CohField)
    (hSrc : ∀ j, 0 < j → j < M →
      padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j =
          ZS - ε j • Ucor ∧
        padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
            ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j =
          ZS' - ε j • Ucor)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) :
    padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j 0
        (Fin.last w) = -(ε j * c) ∧
      padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
        ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j 0
        (Fin.last w) = -(ε j * c) := by
  have hmp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have hfit : j * p + (w + 1) ≤ n + 1 := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  obtain ⟨hf, hf'⟩ := hSrc j hj hjM
  have hFc : padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j 0
      (Fin.last w) = -(ε j * c) := by
    rw [hf, Matrix.sub_apply, Matrix.smul_apply, hZS, hU, smul_eq_mul]
    ring
  have hFc' : padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
      ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j 0
      (Fin.last w) = -(ε j * c) := by
    rw [hf', Matrix.sub_apply, Matrix.smul_apply, hZS', hU, smul_eq_mul]
    ring
  have hbF : padPath (paddedWholeCoframeCap (cellProfile F).2 hFTop).normalized p (w + 1) j =
      oneTailBand (oneTailOriginalRead F hF hNF false) p w j :=
    padWin_eq_band_false hF hNF hFTop hfit
  have hbF' : padPath (paddedWholeCoframeCap (cellProfile F).2.rotate
      ((profile_rotate_top (cellProfile F).2).trans hFTop)).normalized p (w + 1) j =
      oneTailBand (oneTailOriginalRead F hF hNF true) p w j :=
    padWin_eq_band_true hF hNF hFTop hfit
  have hbH : padPath (paddedWholeCoframeCap (cellProfile H).2 hHTop).normalized p (w + 1) j =
      oneTailBand (oneTailOriginalRead H hH hNH false) p w j :=
    padWin_eq_band_false hH hNH hHTop hfit
  have hbH' : padPath (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHTop)).normalized p (w + 1) j =
      oneTailBand (oneTailOriginalRead H hH hNH true) p w j :=
    padWin_eq_band_true hH hNH hHTop hfit
  rw [hbH, hbH']
  rw [hbF] at hFc
  rw [hbF'] at hFc'
  have hinv := ordinary_one_tail_original_top_inventory hF hH hs hNF hNH hN hw0 hp cF cFr cH cHr
    hj hjM
  dsimp only at hinv
  rcases hinv with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]; exact ⟨hFc, hFc'⟩
  · rw [h0, h1]; exact ⟨hFc', hFc⟩

end Pins

end SkewRestorationBash
