/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2ThinEquiv.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2InclDiff
import SkewRestorationClock.Grid.ThinCuts
import SkewRestorationClock.Grid.ThinHeights
import SkewRestorationClock.Probes.Split

/-!
# `NonribbonThinIncl` implies `NonribbonThinLower`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:enter`, `lem:include`): at a thin head the inclusion of the support pair in the initial one
gives the strict lower triangularity of the deviation of `lem:enter`.

`nonribbonThinLower_of_thinIncl`: with `Probes.nonribbonThinIncl_of_lower` this makes the two
statements equivalent.  The proof applies `enterDeviationLower_of_incl` at the window `j p` of the
plain board and at the window `(M' + 1 - j) p` of its turn, with the cuts of `thin_cuts` and the
span of `thin_heights`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock
  SkewRestorationClock.Compensation

theorem nonribbonThinLower_of_thinIncl (h : NonribbonThinIncl) : NonribbonThinLower := by
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  obtain ⟨PF, u, hm, hFeq, -, hcuts⟩ := Grid.thin_cuts hχ hF hH hS PH v hHeq hM' hj1 hjM hth
  obtain ⟨hspan, -⟩ := Grid.thin_heights hχ hF PF u hFeq hM' hj1 hjM hth
  have hspH : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [← hm]; exact hspan
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hs1 : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have : j * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hs2 : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have : (M' + 1 - j) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨hIn1, hIn2⟩ := h F χ p hχ hF hD H hH hS PH v hHeq hM' hw0 j hj1 hjM hth
  have hL := Prof.isPaddedInverse_properPaddedInverse PH
  have h0 := Prof.properPadded_zero_notMem PH
  have hlast := Prof.properPadded_last_notMem PH
  have hL' := Windows.isPaddedInverse_antiT (H := jtSeries) hL
  have h0' : (0 : Fin (Prof.span PH + 1)) ∉
      (Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding := by
    intro hmem
    obtain ⟨y, hy, hy0⟩ := Finset.mem_map.mp hmem
    have : y = Fin.last _ := by
      have := congrArg Fin.rev hy0
      simpa using this
    exact hlast (this ▸ hy)
  have c1 := hcuts (j * p) (Or.inl rfl)
  have c2 := hcuts (j * p + (χ.ω.width + 1)) (Or.inr (Or.inl rfl))
  have c3 := hcuts ((M' + 1 - j) * p) (Or.inr (Or.inr (Or.inl rfl)))
  have c4 := hcuts ((M' + 1 - j) * p + (χ.ω.width + 1)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have c0 := hcuts (χ.ω.width + 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  exact ⟨enterDeviationLower_of_incl hL h0 hw0 hs1 c0.2.2.1 c1.2.2.1 c2.2.2.1 (hIn1 hs1),
    enterDeviationLower_of_incl hL' h0' hw0 hs2 c0.2.2.2 c3.2.2.2 c4.2.2.2 (hIn2 hs2)⟩

/-- **`NonribbonThinLower` and `NonribbonThinIncl` are equivalent.** -/
theorem nonribbonThinLower_iff_thinIncl : NonribbonThinLower ↔ NonribbonThinIncl :=
  ⟨nonribbonThinIncl_of_lower, nonribbonThinLower_of_thinIncl⟩

end SkewRestorationClock.Ribbon
