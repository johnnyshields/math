/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ColumnRestoration.lean (cited tensor)
import SkewRestorationTensor.RowVariation
import SkewGluing.AntitransposeMixed
import SkewRestorationClock.Words.Transform

/-!
# Restoration for a column inner

Antitransposition transfers the row-inner restoration theorem to column inners.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- Antitransposition preserves the number of varying labeled residues. -/
theorem varies_card_antitranspose {B : Diagram} (hB : IsConnectedSkew B) (p : ℕ) :
    (diagramVariesSet (antitranspose B) p).card = (diagramVariesSet B p).card := by
  classical
  rw [diagramVariesSet_antitranspose hB]
  apply Finset.card_image_iff.mpr
  intro a _ b _ hab
  have h := congrArg (fun z : Label × ℕ => (z.1.swap, z.2)) hab
  simpa [Label.swap_swap] using h

/-- A proper chart with a nonempty column mark restores on every connected mate. -/
theorem restore_of_column_inner_nonempty {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hW : χ.ω.W.Nonempty) (hcol : ∃ j : ℤ, ∀ x ∈ χ.ω.E, x.2 = j)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  let χ' : Chart := ⟨χ.D, χ.ω.anti⟩
  have hχ' : χ'.IsProperLegal := by
    refine ⟨hχ.1, hχ.2.1, ?_, MarkedInner.isLegal_anti hχ.2.2.2 hW⟩
    change 2 ≤ (antitranspose χ.ω.E).card
    rw [card_antitranspose]
    exact hχ.2.2.1
  have hp' : χ'.period = p := by
    change χ.ω.anti.period = p
    rw [MarkedInner.period_anti]
    exact hp
  have hF' : χ'.IsChartOf (antitranspose F) := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨atVec t, ?_⟩
    rw [ht, antitranspose_translate]
    change translate (atVec t) (antitranspose (χ.ω.compose χ.D)) =
      translate (atVec t) (χ.ω.anti.compose χ.D)
    rw [MarkedInner.antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1]
  have hrow : ∃ i : ℤ, ∀ x ∈ χ'.ω.E, x.1 = i := by
    obtain ⟨j, hj⟩ := hcol
    refine ⟨-j, ?_⟩
    intro x hx
    have hy := hj (atVec x) (mem_antitranspose'.mp hx)
    simp only [atVec] at hy
    omega
  have hH' := isConnectedSkew_antitranspose hH
  have hHF' : cellSchur (antitranspose H) = cellSchur (antitranspose F) := by
    rw [cellSchur_antitranspose, cellSchur_antitranspose, hHF]
  have hvar := (restore_of_row_inner hχ' hp' hF' hrow hH' hHF').1
  rw [varies_card_antitranspose hH] at hvar
  exact restore_of_at_most_two_slots hχ hp hF hH hHF (by omega)

/-- The antitranspose of the vertical empty mark is the horizontal empty mark. -/
theorem empty_mark_v_antitranspose {E : Diagram} (hE : IsConnectedSkew E) :
    (emptyMarkV E).anti = emptyMarkH (antitranspose E) := by
  have hv : atVec (vV E) = vH (antitranspose E) := by
    rw [vH, ne_antitranspose hE, sw_antitranspose hE]
    unfold vV
    ext <;> simp [atVec] <;> ring
  simp [emptyMarkV, emptyMarkH, MarkedInner.anti, hv, antitranspose, AttachCase.anti]

/-- A proper chart with an empty column mark restores on every connected mate. -/
theorem restore_of_column_inner_empty {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hW : χ.ω.W = ∅) (hcol : ∃ j : ℤ, ∀ x ∈ χ.ω.E, x.2 = j)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  have hω : χ.ω = emptyMarkH χ.ω.E := by
    have hwf := hχ.2.2.2.1
    have hemp : χ.ω.IsEmptyMark := by
      rcases hwf.2 with he | hn
      · exact he
      · exact absurd hW hn.1.ne_empty
    obtain ⟨he, hv, hc⟩ := hemp
    cases hmark : χ.ω
    simp only [hmark] at he hv hc ⊢
    simp [emptyMarkH, he, hv, hc]
  let χ' : Chart := ⟨antitranspose χ.D, emptyMarkH (antitranspose χ.ω.E)⟩
  have hE := hχ.2.2.2.1.1
  have hD' := isConnectedSkew_antitranspose hχ.1
  have hE' := isConnectedSkew_antitranspose hE
  have hχ' : χ'.IsProperLegal := by
    refine ⟨hD', ?_, ?_, emptyMarkH_isLegal hE'⟩
    · change 2 ≤ (antitranspose χ.D).card
      rw [card_antitranspose]
      exact hχ.2.1
    · change 2 ≤ (antitranspose χ.ω.E).card
      rw [card_antitranspose]
      exact hχ.2.2.1
  have hp' : χ'.period = p := by
    change (emptyMarkH (antitranspose χ.ω.E)).period = p
    rw [← empty_mark_v_antitranspose hE, MarkedInner.period_anti]
    have hvper : (emptyMarkV χ.ω.E).period = (emptyMarkH χ.ω.E).period := by
      simp [MarkedInner.period, emptyMarkV, emptyMarkH, vV, vH, content]
      ring
    rw [hvper, ← hω]
    exact hp
  have hF' : χ'.IsChartOf (antitranspose F) := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨atVec t, ?_⟩
    rw [ht, antitranspose_translate]
    change translate (atVec t) (antitranspose (χ.ω.compose χ.D)) =
      translate (atVec t) ((emptyMarkH (antitranspose χ.ω.E)).compose
        (antitranspose χ.D))
    have hg : χ.ω.compose χ.D = (emptyMarkV χ.ω.E).compose (antitranspose χ.D) := by
      conv_lhs => rw [hω]
      simpa only [emptyMarkH] using compose_emptyMarks_antitranspose hχ.1.2.1 χ.ω.E
    rw [hg, MarkedInner.antitranspose_compose (by simp [emptyMarkV, AttachCase.IsMixed])
      hD'.2.1, empty_mark_v_antitranspose hE]
  have hrow : ∃ i : ℤ, ∀ x ∈ χ'.ω.E, x.1 = i := by
    obtain ⟨j, hj⟩ := hcol
    refine ⟨-j, ?_⟩
    intro x hx
    have hy := hj (atVec x) (mem_antitranspose'.mp hx)
    simp only [atVec] at hy
    omega
  have hH' := isConnectedSkew_antitranspose hH
  have hHF' : cellSchur (antitranspose H) = cellSchur (antitranspose F) := by
    rw [cellSchur_antitranspose, cellSchur_antitranspose, hHF]
  have hvar := (restore_of_row_inner hχ' hp' hF' hrow hH' hHF').1
  rw [varies_card_antitranspose hH] at hvar
  exact restore_of_at_most_two_slots hχ hp hF hH hHF (by omega)

/-- Every proper chart whose inner is a column restores on every connected mate. -/
theorem restore_of_column_inner {F H : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hF : χ.IsChartOf F)
    (hcol : ∃ j : ℤ, ∀ x ∈ χ.ω.E, x.2 = j)
    (hH : IsConnectedSkew H) (hHF : cellSchur H = cellSchur F) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = χ.ω.width ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p + χ.ω.width ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  rcases χ.ω.W.eq_empty_or_nonempty with hW | hW
  · exact restore_of_column_inner_empty hχ hp hF hW hcol hH hHF
  · exact restore_of_column_inner_nonempty hχ hp hF hW hcol hH hHF

end SkewRestorationTensor
