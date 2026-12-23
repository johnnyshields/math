/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailCapFlags
import SkewRestorationBash.Exit.OneTailLastComponentBoard

/-!
# The last square component of the source forward cap

At a source with phases \((s,0)\), \(s<w\), the forward cap of the source deletes the actual row
\(s\) and the exterior column of the mark, keeps the terminal row \(w\), and has no column at
\(w\).  Its last square component therefore starts at a column \(c\) with \(0<c<w\), and the
terminal span \(d=w-c\) is positive.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner

/-- The last square component of the source forward cap. -/
theorem ordinary_one_tail_source_last_component {N : ℕ} {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (hHH : ω.case = .a) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    {s : ℤ} (hph : ω.IsPhases s 0) (hshort : s < ω.widthZ)
    (hsize : span (ω.compose D) = N + 1)
    (A : OneTailActualCap (ω.compose D) ω.width)
    (B : OneTailActualCap (rotate (ω.compose D)) ω.width) :
    ∃ c : Fin (ω.width + 1), 0 < c.val ∧ c.val < ω.width ∧ c ∈ A.physicalBoard.cols ∧
      c ∉ A.physicalBoard.rows ∧
      LastComponent.bal (A.physicalBoard.rows.map Fin.valEmbedding)
        (A.physicalBoard.cols.map Fin.valEmbedding) c.val = 0 ∧
      ∀ k, c.val < k → k ≤ ω.width →
        0 < LastComponent.bal (A.physicalBoard.rows.map Fin.valEmbedding)
          (A.physicalBoard.cols.map Fin.valEmbedding) k := by
  obtain ⟨a, ha, hA, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp hD hph hsize A B
  have hlt : a.val < ω.width := by
    have h1 : (ω.widthZ : ℤ) = (ω.width : ℤ) := by simp [MarkedInner.widthZ]
    omega
  exact hA.exists_last_component hω.nonemptyMark.2.1 rfl hlt

end SkewRestorationBash
