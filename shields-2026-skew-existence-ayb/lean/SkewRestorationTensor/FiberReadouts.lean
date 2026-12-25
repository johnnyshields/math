/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FiberReadouts.lean (cited tensor)
import SkewGluing.EqualPeriods

/-!
# Fixed-mark fiber readouts

The geometric injectivity and branch separation used in `cor:fiber`, with diagrams read
up to translation by southwest normalization.
-/

namespace SkewRestorationTensor

open SkewGluing

/-- Equal southwest normalizations exhibit the diagrams as translates. -/
theorem translate_of_normalize_eq {A B : Diagram} (h : normalize B = normalize A) :
    ∃ v, B = translate v A := by
  refine ⟨sw B - sw A, ?_⟩
  have ht := congrArg (SkewGluing.translate (sw B)) h
  unfold SkewGluing.normalize at ht
  rw [translate_translate, add_neg_cancel, translate_zero, translate_translate] at ht
  simpa [sub_eq_add_neg] using ht

/-- For a legal mark, normalized outputs agree exactly when the normalized outers agree. -/
theorem normalize_compose_eq_iff {ω : MarkedInner} {D D' : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') :
    normalize (ω.compose D') = normalize (ω.compose D) ↔ normalize D' = normalize D := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := translate_of_normalize_eq h
    obtain ⟨u, hu⟩ := hω.injective_compose hD hD' ht
    rw [hu, normalize_translate hD.2.1]
  · intro h
    obtain ⟨u, hu⟩ := translate_of_normalize_eq h
    rw [hu, MarkedInner.compose_translate_outer u hD.2.1]
    exact normalize_translate (hω.isConnectedSkew_compose hD).2.1 _

/-- Distinct rotation classes of the inner cannot produce the same normalized output. -/
theorem rotated_branches_ne {ω : MarkedInner} {D D' : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hnot : ¬ ∃ v, rotate ω.E = translate v ω.E) :
    normalize (ω.rotate.compose D') ≠ normalize (ω.compose D) := by
  intro heq
  obtain ⟨t, ht⟩ := translate_of_normalize_eq heq
  have hp : ω.rotate.period = ω.period := MarkedInner.period_rotate ω
  obtain ⟨δ, hδ, -⟩ := hω.equal_periods_cases (MarkedInner.isLegal_rotate hω) hD hD' hp ht
  exact hnot ⟨δ, hδ⟩

/-- A self-turned legal inner carries the rotated mark up to the same translation. -/
theorem rotate_mark_of_self_turned {ω : MarkedInner} (hω : ω.IsLegal)
    {t : ℤ × ℤ} (ht : rotate ω.E = translate t ω.E) :
    ω.rotate = ω.translate t := by
  let μ := ω.rotate.translate (-t)
  have hμ : μ.IsLegal := MarkedInner.isLegal_translate (-t) (MarkedInner.isLegal_rotate hω)
  have hE : μ.E = ω.E := by
    change translate (-t) (rotate ω.E) = ω.E
    rw [ht, translate_translate, neg_add_cancel, translate_zero]
  have hv : μ.v = ω.v := rfl
  have hmark : μ = ω := by
    by_cases hW : ω.W.Nonempty
    · have hWμ : μ.W.Nonempty := (MarkedInner.rotate_W_nonempty hW).image _
      exact hω.eq_of_displacement hμ hW hWμ hE hv
    · have hW0 : ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
      have hWμ : μ.W = ∅ := by
        simp [μ, MarkedInner.translate, MarkedInner.rotate, MarkedInner.upper,
          SkewGluing.translate, SkewGluing.rotate, hW0]
      have he := (show ω.IsLegalEmpty from ⟨hω, hW0⟩).isEmptyMark
      have heμ := (show μ.IsLegalEmpty from ⟨hμ, hWμ⟩).isEmptyMark
      have hc : μ.case = ω.case := heμ.2.2.trans he.2.2.symm
      have hWeq : μ.W = ω.W := hWμ.trans hW0.symm
      have hext : ∀ a b : MarkedInner, a.E = b.E → a.W = b.W → a.v = b.v →
          a.case = b.case → a = b := by
        rintro ⟨e, w, v, cs⟩ ⟨e', w', v', cs'⟩
        simp only [MarkedInner.mk.injEq]
        tauto
      exact hext μ ω hE hWeq hv hc
  have h := congrArg (MarkedInner.translate t) hmark
  simpa [μ, MarkedInner.translate_translate, MarkedInner.translate_zero] using h

/-- Self-turned inner marks have identical normalized readouts on every connected outer. -/
theorem self_turned_readout {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D)
    (hturn : ∃ t, rotate ω.E = translate t ω.E) :
    normalize (ω.rotate.compose D) = normalize (ω.compose D) := by
  obtain ⟨t, ht⟩ := hturn
  rw [rotate_mark_of_self_turned hω ht, MarkedInner.compose_translate]
  exact normalize_translate (hω.isConnectedSkew_compose hD).2.1 t

/-- The southwest-normalized outputs of a finite set of outers for a fixed mark. -/
def fiberReadouts (ω : MarkedInner) (S : Finset Diagram) : Finset Diagram :=
  S.image fun D => normalize (ω.compose D)

/-- Fixed-mark composition preserves the size of any finite set of normalized connected outers. -/
theorem card_fiberReadouts {ω : MarkedInner} {S : Finset Diagram}
    (hω : ω.IsLegal) (hconn : ∀ D ∈ S, IsConnectedSkew D)
    (hnorm : ∀ D ∈ S, normalize D = D) :
    (fiberReadouts ω S).card = S.card := by
  unfold fiberReadouts
  apply Finset.card_image_iff.mpr
  intro D hD D' hD' heq
  have h := (normalize_compose_eq_iff hω (hconn D hD) (hconn D' hD')).mp heq.symm
  rw [hnorm D' hD', hnorm D hD] at h
  exact h.symm

/-- When the inner is not self-turned, the two finite branches are disjoint. -/
theorem disjoint_fiberReadouts {ω : MarkedInner} {S : Finset Diagram}
    (hω : ω.IsLegal) (hconn : ∀ D ∈ S, IsConnectedSkew D)
    (hnot : ¬ ∃ v, rotate ω.E = translate v ω.E) :
    Disjoint (fiberReadouts ω S) (fiberReadouts ω.rotate S) := by
  apply Finset.disjoint_left.mpr
  intro F hF hF'
  obtain ⟨D, hD, hDF⟩ := Finset.mem_image.mp hF
  obtain ⟨D', hD', hD'F⟩ := Finset.mem_image.mp hF'
  exact rotated_branches_ne hω (hconn D hD) (hconn D' hD') hnot (hD'F.trans hDF.symm)

/-- Non-self-turned inners give exactly two outputs for each normalized outer. -/
theorem card_two_fiberReadouts {ω : MarkedInner} {S : Finset Diagram}
    (hω : ω.IsLegal) (hconn : ∀ D ∈ S, IsConnectedSkew D)
    (hnorm : ∀ D ∈ S, normalize D = D)
    (hnot : ¬ ∃ v, rotate ω.E = translate v ω.E) :
    (fiberReadouts ω S ∪ fiberReadouts ω.rotate S).card = 2 * S.card := by
  rw [Finset.card_union_of_disjoint (disjoint_fiberReadouts hω hconn hnot),
    card_fiberReadouts hω hconn hnorm,
    card_fiberReadouts (MarkedInner.isLegal_rotate hω) hconn hnorm]
  omega

/-- A self-turned inner has one normalized branch, not two. -/
theorem card_self_turned_fiberReadouts {ω : MarkedInner} {S : Finset Diagram}
    (hω : ω.IsLegal) (hconn : ∀ D ∈ S, IsConnectedSkew D)
    (hnorm : ∀ D ∈ S, normalize D = D)
    (hturn : ∃ t, rotate ω.E = translate t ω.E) :
    (fiberReadouts ω S ∪ fiberReadouts ω.rotate S).card = S.card := by
  have hbranches : fiberReadouts ω.rotate S = fiberReadouts ω S := by
    unfold fiberReadouts
    apply Finset.image_congr
    intro D hD
    exact self_turned_readout hω (hconn D hD) hturn
  rw [hbranches, Finset.union_self, card_fiberReadouts hω hconn hnorm]

end SkewRestorationTensor
