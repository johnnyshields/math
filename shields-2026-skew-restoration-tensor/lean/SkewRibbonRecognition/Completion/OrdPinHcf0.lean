-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinHcf0.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinHcf0.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinHcf0.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinEntry2

/-!
# `hcf0` is a statement about the numerator of the rotation of `J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the dual coframe value
`cf†_{r+t}` is nonzero iff the numerator coefficient `P^rot_{v-t}` of the rotation of `J`, read at the
neutral alphabet, is nonzero.  So no construction on `L.anti` is needed.

* `dualCf_ne_zero_of_cofacePK`, `cofacePK_ne_zero_of_dualCf`.

Hypotheses: `hR`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {L : LandingData}

theorem dualCf_iff_cofacePK (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hR : neutralPsi L s t (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0)
    (x : ℤ) (hx0 : 0 < x) (hx : x ≤ (span L.μ.E : ℤ)) :
    dualCf hW s t x ≠ 0 ↔
      cofacePK (fun m => neutralPsi L s t (hh m))
        (cellProfile (SkewGluing.rotate L.μ.E)).2 (((span L.μ.E : ℤ) - x).toNat : ℤ) ≠ 0 := by
  have h := phi_dualCf hW hca hph hR x hx0 hx
  constructor
  · intro hne hz
    apply hne
    apply (phiAnti hW s t).injective
    rw [h, hz, mul_zero, map_zero]
  · intro hne hz
    apply hne
    have h2 : (-1 : CoordField (LandingCoords L)) ^ (((span L.μ.E : ℤ) - x).toNat) *
        cofacePK (fun m => neutralPsi L s t (hh m))
          (cellProfile (SkewGluing.rotate L.μ.E)).2 (((span L.μ.E : ℤ) - x).toNat : ℤ) = 0 := by
      rw [← h, hz, map_zero]
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

theorem hcf0_iff_cofacePK (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (hR : neutralPsi L s t (SkewGluing.jtMatrix
      (properRows (cellProfile (SkewGluing.rotate L.μ.E)).2)
      (properCols (cellProfile (SkewGluing.rotate L.μ.E)).2)).det ≠ 0) :
    dualCf hW s t (((((L.anti hW).μ.period.toNat : ℕ) : ℤ)) + t) ≠ 0 ↔
      cofacePK (fun m => neutralPsi L s t (hh m))
        (cellProfile (SkewGluing.rotate L.μ.E)).2 (((L.μ.width - t : ℕ) : ℤ)) ≠ 0 := by
  have hl := L.legal
  obtain ⟨hr1, hsp⟩ := period_span hl
  obtain ⟨-, -, ht0, htv, -⟩ := ordWords hl hW hca hph
  have hper : (L.anti hW).μ.period = L.μ.period := MarkedInner.period_anti L.μ
  have hrz : (((L.anti hW).μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    rw [hper]; exact Int.toNat_of_nonneg (by omega)
  rw [hrz]
  have := dualCf_iff_cofacePK hW hca hph hR ((L.μ.period : ℤ) + t) (by omega) (by omega)
  have e : (((span L.μ.E : ℤ) - ((L.μ.period : ℤ) + t)).toNat : ℤ) = ((L.μ.width - t : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; omega
  rw [e] at this
  exact this

end SkewRibbonRecognition
