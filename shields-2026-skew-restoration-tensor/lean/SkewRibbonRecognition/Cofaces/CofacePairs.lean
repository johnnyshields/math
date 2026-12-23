-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofacePairs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofacePairs.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofacePairs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChildEquality
import SkewRibbonRecognition.Cofaces.CofaceP

/-!
# Whole connected-child equalities from coface comparisons

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:ordinary-pair`, `ph:CF0`): "They give both
whole connected-child equalities and both complete denominator-product equalities."

A rational multiple relation between two coface coordinates of `ph:coface-data` (`G_k` or `P_a`, on
two possibly different profiles) yields two actual connected strict children with equal functions,
equal complete component products of the two denominators, and forces the rational constant to be
the product of the two sorting signs.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing

/-- The conclusion: two connected children of strictly smaller area with equal functions, and
equal complete denominator products. -/
def ChildPair {n n' : ℕ} (P : Profile n) (P' : Profile n') : Prop :=
  ∃ (m m' : ℕ) (S : Profile m) (S' : Profile m') (D D' : Diagram),
    IsConnectedSkew S.cells ∧ IsConnectedSkew S'.cells ∧
    S.cells.card < P.cells.card ∧ S'.cells.card < P'.cells.card ∧
    cellSchur S.cells = cellSchur S'.cells ∧ cellSchur D = cellSchur D'

/-- **`G` against `G`.** -/
theorem childPair_GG {n n' : ℕ} (P : Profile n) (P' : Profile n') (k : Fin n) (k' : Fin n')
    {c : ℚ} (h : cofaceG P' k' = (c : FractionRing Lambda) * cofaceG P k) : ChildPair P' P := by
  obtain ⟨m, S, D, hS, hSa, hDs, hDk, hG⟩ := coface_G_actual P k
  obtain ⟨m', S', D', hS', hSa', hDs', hDk', hG'⟩ := coface_G_actual P' k'
  rw [hG, hG'] at h
  obtain ⟨h1, h2, -⟩ := child_equality_signed hS' hS hDk' hDk hDs' hDs _ _ h
  exact ⟨m', m, S', S, D', D, hS', hS, hSa', hSa, h1, h2⟩

/-- **`P` against `P`.** -/
theorem childPair_PP {n n' : ℕ} (P : Profile n) (P' : Profile n') {a a' : ℤ} (ha0 : 0 < a)
    (hne : ∀ i, P.xi i ≠ a) (haN : a < P.xi 0) (ha0' : 0 < a') (hne' : ∀ i, P'.xi i ≠ a')
    (haN' : a' < P'.xi 0) {c : ℚ} (h : cofaceP P' a' = (c : FractionRing Lambda) * cofaceP P a) :
    ChildPair P' P := by
  obtain ⟨m, S, D, hS, hSa, hDs, hDk, hG⟩ := coface_P_actual P a ha0 hne haN
  obtain ⟨m', S', D', hS', hSa', hDs', hDk', hG'⟩ := coface_P_actual P' a' ha0' hne' haN'
  rw [hG, hG'] at h
  obtain ⟨h1, h2, -⟩ := child_equality_signed hS' hS hDk' hDk hDs' hDs _ _ h
  exact ⟨m', m, S', S, D', D, hS', hS, hSa', hSa, h1, h2⟩

/-- **`P` against `G`.** -/
theorem childPair_PG {n n' : ℕ} (P : Profile n) (P' : Profile n') (k : Fin n) {a' : ℤ}
    (ha0' : 0 < a') (hne' : ∀ i, P'.xi i ≠ a') (haN' : a' < P'.xi 0) {c : ℚ}
    (h : cofaceP P' a' = (c : FractionRing Lambda) * cofaceG P k) : ChildPair P' P := by
  obtain ⟨m, S, D, hS, hSa, hDs, hDk, hG⟩ := coface_G_actual P k
  obtain ⟨m', S', D', hS', hSa', hDs', hDk', hG'⟩ := coface_P_actual P' a' ha0' hne' haN'
  rw [hG, hG'] at h
  obtain ⟨h1, h2, -⟩ := child_equality_signed hS' hS hDk' hDk hDs' hDs _ _ h
  exact ⟨m', m, S', S, D', D, hS', hS, hSa', hSa, h1, h2⟩

end SkewRibbonRecognition
