/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCalibration

/-!
# An actual one-tail cap is determined by its diagram

The rows and columns of an actual cap are the positions of the diagram's beta lists, and the
equivalences are determined by those positions.  So any two actual caps of one diagram and width
are equal.
-/

namespace SkewRestorationBash

open SkewGluing

variable {w : ℕ}

/-- Two actual caps of one diagram and width are equal. -/
theorem OneTailActualCap.ext_of_diagram {D : Diagram} (A B : OneTailActualCap D w) : A = B := by
  obtain ⟨ra, ca, rea, cea, hra, hca⟩ := A
  obtain ⟨rb, cb, reb, ceb, hrb, hcb⟩ := B
  have key : ∀ {r r' : Finset (Fin (w + 1))} (e : MarkedCapSeat D w ≃ ↥r)
      (e' : MarkedCapSeat D w ≃ ↥r') (f : MarkedCapSeat D w → ℕ)
      (h : ∀ i, ((e i).val : Fin (w + 1)).val = f i) (h' : ∀ i, ((e' i).val : Fin (w + 1)).val = f i),
      r = r' := by
    intro r r' e e' f h h'
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hv : ((e i).val : Fin (w + 1)).val = x.val := by rw [hi]
      have : (e' i).val = x := Fin.ext ((h' i).trans ((h i).symm.trans hv))
      exact this ▸ (e' i).property
    · intro hx
      obtain ⟨i, hi⟩ := e'.surjective ⟨x, hx⟩
      have hv : ((e' i).val : Fin (w + 1)).val = x.val := by rw [hi]
      have : (e i).val = x := Fin.ext ((h i).trans ((h' i).symm.trans hv))
      exact this ▸ (e i).property
  have hr : ra = rb := key rea reb _ hra hrb
  have hc : ca = cb := key cea ceb _ hca hcb
  subst hr hc
  have he1 : rea = reb := Equiv.ext fun i => Subtype.ext (Fin.ext ((hra i).trans (hrb i).symm))
  have he2 : cea = ceb := Equiv.ext fun i => Subtype.ext (Fin.ext ((hca i).trans (hcb i).symm))
  subst he1 he2
  rfl

/-- The gauge residue of any actual cap of `D` is that of the canonical cap. -/
theorem liveCapGaugeResidue_ofCut_eq {D : Diagram} (A : OneTailActualCap D w)
    (hcap : HasPhysicalSquareCutBefore D (w + 1)) (α : markedCapLowerField w) :
    liveCapGaugeResidue α A.lowerInverse A.no_zero =
      liveCapGaugeResidue α (OneTailActualCap.ofCut D w hcap).lowerInverse
        (OneTailActualCap.ofCut D w hcap).no_zero := by
  rw [OneTailActualCap.ext_of_diagram A (OneTailActualCap.ofCut D w hcap)]

end SkewRestorationBash
