-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairNormalizerEq.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairNormalizerEq.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairNormalizerEq.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveStar
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinearD

/-!
# The normalizers of an active ordinary pair: two named hypotheses and their consequence

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`, `ph:transpose`.  The pair
identity of the paper, `G*'_{j+ε} = σ G'_j`, is stated in the own-field coordinates normalized by
`g_t` and `g_t*`; the unnormalized identity `cofaceG(rot) = σ cofaceG(E)` with `σ ∈ ℚ` of
`OrdinaryPairRat` holds exactly when `g_t* = g_t`.  Two statements are recorded as hypotheses.

* `OrdinaryPairNormalizerEq` (Φ): a pure-`PG` skew first matrix with a nonzero `PG` entry has
  `s + t = v`, that is `ε = 0`.  Evidence by exact enumeration and sampled Jacobians
  (`scripts/check_pair_shape_diag.py`, `check_skew_eps.py`, `check_pair_closure.py`): up to 12
  cells no nonzero pure-`PG` skew `PG` entry occurs at `ε ≠ 0` (3734 at `ε = 0`).  Not proved; the
  weights give no second relation (`fineWeight_fineA` is symmetric in its two inputs).
* `OrdinaryMarkCofactorEq` (Ψ): for a legal ordinary mark with `s + t = v`,
  `A_{s,0}(W) = A_{v,t}(W)`.  Evidence: `scripts/check_pinch_ratio.py` and
  `check_ordinary_normalizers.py` (ratio letter-free, equal to `1`, in 103 of 104 classes with
  `s + t = v` at at most 10 cells; the equality fails for arbitrary flag pairs, so it uses the
  legality of the mark).  Via `diagramAdj_rotate`, `A_{v,t}(W) = A_{s,0}(W*)` when `s + t = v`, so
  Ψ is `A_{s,0}(W) = A_{s,0}(W*)`; it is trivial at `(s, t) = (v, 0)`.

* `normalizers_eq_of_cofactorEq`: under Ψ the two normalizers coincide, `g_t* = g_t`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **Φ.**  An active pair of a pure-`PG` skew first matrix has `ε = 0`. -/
def OrdinaryPairNormalizerEq (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  OrdinaryShape L s t σ →
    ∀ (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width),
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0 →
        (s : ℤ) + t = L.μ.width

/-- **Ψ.**  For a legal ordinary mark with `s + t = v`, `A_{s,0}(W) = A_{v,t}(W)`. -/
def OrdinaryMarkCofactorEq : Prop :=
  ∀ (μ : MarkedInner) (s t : ℤ), μ.IsLegal → μ.case = .a → μ.IsPhases s t → μ.W.Nonempty →
    s + t = μ.width → markCofactor μ.W s 0 = markCofactor μ.W μ.width t

/-- **Under Ψ the normalizers coincide:** the coordinate of `J*` at its column `v − s` equals the
coordinate of `J` at its column `t`. -/
theorem normalizers_eq_of_cofactorEq {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
    {s t : ℤ} (hph : μ.IsPhases s t) (hW : μ.W.Nonempty)
    (hΨ : markCofactor μ.W s 0 = markCofactor μ.W μ.width t) :
    mixedGt μ.rotate.E (μ.widthZ - s) = mixedGt μ.E t := by
  obtain ⟨-, hlow, -⟩ := ordinary_mark_solve hl hc hph hW
  obtain ⟨-, hup⟩ := ordinary_mark_solve_star hl hc hph hW
  rw [hup, hlow]
  unfold upperNormalizer lowerNormalizer
  rw [hΨ]

end SkewRibbonRecognition
