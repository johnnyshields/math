-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairIndex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairIndex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairIndex.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveProducers

/-!
# The position conjuncts of `OrdinaryPairRat` from an active `PG` entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`, the position data of
the active pair: the outside positions `p` (a missing row of `J` above the width) and `g` (a
present column above the width) of a `PG` entry satisfy the first-side position conditions of
`OrdinaryPairRat`, and `g` is the position of a proper column of the profile.

* `ordinary_active_index`: `0 < p`, `p ∉ X_J`, `p < N_J`, `v < p`, and a proper column `jk` with
  `properCols jk = g` and `v < g`.

The weight relation `i + g = (q + v) + δ - ε` and the coface equalities of `OrdinaryPairRat` are
not position facts and are not obtained here.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem ordinary_active_index (L : LandingData) (hW : L.μ.W.Nonempty) (p : OutsideP L.μ.E L.μ.width)
    (g : OutsideG L.μ.E L.μ.width) :
    0 < p.val ∧ (∀ x, (cellProfile L.μ.E).2.xi x ≠ p.val) ∧
      p.val < (cellProfile L.μ.E).2.xi 0 ∧ (L.μ.width : ℤ) < p.val ∧
      ∃ jk : Fin (cellProfile L.μ.E).1,
        properCols (cellProfile L.μ.E).2 jk = g.val ∧ (L.μ.width : ℤ) < g.val := by
  obtain ⟨hp, hpX⟩ := Finset.mem_filter.mp p.2
  obtain ⟨hg, hgY⟩ := Finset.mem_filter.mp g.2
  rw [Finset.mem_Ioo] at hp hg
  have hJ : IsConnectedSkew L.μ.E := (show L.μ.IsLegalNonempty from ⟨L.legal, hW⟩).isConnectedSkew_E
  have hN : (span L.μ.E : ℤ) = (cellProfile L.μ.E).2.xi 0 := span_eq_xi_zero hJ
  have hw : (0 : ℤ) ≤ L.μ.width := by positivity
  refine ⟨by omega, fun x hx => hpX ?_, by omega, hp.1, ?_⟩
  · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hgY
    have hne : c ≠ Fin.last _ := by
      rintro rfl
      rw [Profile.zeta_last] at hc
      omega
    obtain ⟨jk, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact ⟨jk, hc, hg.1⟩

end SkewRibbonRecognition
