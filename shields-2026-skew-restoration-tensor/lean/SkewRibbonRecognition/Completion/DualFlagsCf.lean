-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/DualFlagsCf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/DualFlagsCf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/DualFlagsCf.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.DualFlagsLanding
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The dual flags for the left coframe of the antitranspose profile

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`.  With
`dualCf hW s t = cfK (dualAlphabet hW s t) (cellProfile (L.anti hW).μ.E).2` the left coframe of the
antitranspose profile at the neutral dual alphabet, the input `hcfY` of
`dualLeftRecordFlags_of_landing` is `cfK_relation_det`, given the nonvanishing of the Jacobi-Trudi
determinant of the rotated proper corner at that alphabet.  The remaining inputs are exactly

* `hdetT`: that determinant is nonzero, and
* `hcf0`: `dualCf (r + t) ≠ 0`.

* `dualCf`, `dualLeftRecordFlags_cfK`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- The left coframe of the antitranspose profile at the neutral dual alphabet. -/
noncomputable def dualCf (hW : L.μ.W.Nonempty) (s t : ℕ) :
    ℤ → CoordField (LandingCoords (L.anti hW)) :=
  cfK (dualAlphabet hW s t) (cellProfile (L.anti hW).μ.E).2

theorem dualLeftRecordFlags_cfK (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) {s t : ℕ}
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hdetT : (jtK (dualAlphabet hW s t)
      (properRows (cellProfile (L.anti hW).μ.E).2.rotate)
      (properCols (cellProfile (L.anti hW).μ.E).2.rotate)).det ≠ 0)
    (hcf0 : dualCf hW s t ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t) ≠ 0) :
    DualLeftRecordFlags (dualAlphabet hW s t) (L.anti hW).μ.period.toNat (t : ℤ)
      ((L.anti hW).μ.width : ℤ) (fun b => ((natRows (L.anti hW) b : ℕ) : ℤ))
      (fun c => ((natCols (L.anti hW) s c : ℕ) : ℤ)) (dualCf hW s t)
      (insert (t : ℤ) ((Finset.univ.image fun b => ((natRows (L.anti hW) b : ℕ) : ℤ)).filter
        (fun w => w ≤ ((L.anti hW).μ.width : ℤ))))
      (-1 / dualCf hW s t ((((L.anti hW).μ.period.toNat : ℕ) : ℤ) + t)) := by
  refine dualLeftRecordFlags_of_landing hW hca hph (dualCf hW s t) ?_ hcf0
  intro y hy hy0
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
  have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
  obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
  have := cfK_relation_det (dualAlphabet hW s t) (cellProfile (L.anti hW).μ.E).2 hdetT k''
  exact this

end SkewRibbonRecognition
