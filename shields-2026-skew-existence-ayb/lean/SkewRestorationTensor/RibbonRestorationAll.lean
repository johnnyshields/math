/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonRestorationAll.lean (cited tensor)
import SkewRestorationTensor.RibbonSpanDichotomy
import SkewRestorationTensor.RibbonRestoration
import SkewRestorationTensor.RestorationExit

/-!
# `lem:ribbon` for every ribbon outer, from the spanning case

Assembles `lem:ribbon` at every overlap width.  At width zero the actual empty-overlap theorem
applies.  At positive width the private words repeat at every length
(`ribbon_mate_private_repeat`), the nonspanning case of the head inclusions is
`ribbon_mate_head_inclusions_of_nonspanning`, and the case in which some internal source pair has a
spanning member enters as the hypothesis `hsp`.  The two directed head inclusions then give the
two-slot bound, and `restore_of_at_most_two_slots` gives restoration.

The hypothesis `hsp` is not produced by this module: it is the spanning case of the head
inclusions.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Operators

/-- **Two slots for every connected Schur mate of a ribbon-outer chart, given the spanning case of
the head inclusions.** -/
theorem ribbon_mate_two_slots_of_spanning_case {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hsp : 0 < χ.ω.width →
      (∃ t, 1 ≤ t ∧ t < span χ.D ∧
        (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
          ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0
            (Fin.last χ.ω.width) ≠ 0)) →
      (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
        support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
      (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
        support (wordX (rotate H)) (wordY (rotate H)) l k ≤
          support (wordX (rotate H)) (wordY (rotate H)) l (k % p))) :
    (diagramVariesSet H p).card ≤ 2 := by
  by_cases hw : χ.ω.width = 0
  · exact (restore_empty_overlap_ribbon hF hH hS hχ hch hp hw ribbon).1.le
  have hwpos : 0 < χ.ω.width := Nat.pos_of_ne_zero hw
  obtain ⟨head, headR⟩ := ribbon_mate_head_inclusions hF hH hS hχ hch hp ribbon hwpos (hsp hwpos)
  exact ribbon_mate_two_slots_of_head_inclusions hF hH hS hχ hch hp ribbon head headR

/-- **Restoration on every connected Schur mate of a ribbon-outer chart, given the spanning case of
the head inclusions.** -/
theorem restore_ribbon_of_spanning_case {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (hsp : 0 < χ.ω.width →
      (∃ t, 1 ≤ t ∧ t < span χ.D ∧
        (ribbonActualHead (cellProfile F).2 p χ.ω.width t 0 (Fin.last χ.ω.width) ≠ 0 ∨
          ribbonActualHead (cellProfile (rotate F)).2 p χ.ω.width t 0
            (Fin.last χ.ω.width) ≠ 0)) →
      (∀ l k, k ≤ span H → k % p ≤ χ.ω.width →
        support (wordX H) (wordY H) l k ≤ support (wordX H) (wordY H) l (k % p)) ∧
      (∀ l k, k ≤ span (rotate H) → k % p ≤ χ.ω.width →
        support (wordX (rotate H)) (wordY (rotate H)) l k ≤
          support (wordX (rotate H)) (wordY (rotate H)) l (k % p))) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card :=
  restore_of_at_most_two_slots hχ hp hch hH hS.symm
    (ribbon_mate_two_slots_of_spanning_case hF hH hS hχ hch hp ribbon hsp)

end SkewRestorationTensor
