-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/CoincidentSeamLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/CoincidentSeamLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/CoincidentSeamLine.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoSeamStepDistinct
import SkewRibbonPeriod.Reduction.One.GeometryBands
import SkewRibbonPeriod.Reduction.One.LinePrimeProof

/-!
# A class at every seam of the one-coincident source makes the outer a line

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:one-coincident-entry`): "In a genuine case-(a) gauge its outer is `D_J` for `f = s_W`,
`AT(D_J)` for `f = s_Ŵ`."

On a seam band the interior of the source is a translate of the full hat of the inner when the
step of the ribbon outer is horizontal and of the mark when it is vertical, and the two have
different Schur functions.  So if every seam band carries one class, all steps of the outer agree
and the outer is a line (`coincidentSeamLine`).

**Differs from the paper's route.**  The statements are those of the two-coincident seam
argument over the hypotheses of `CoinBandHyp`; the other mark does not enter.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- **The class of the single component of a seam band is that of the full hat or of the mark,
by the step bit.** -/
theorem coin_seam_component_class {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {P Q S : Diagram} {κ ρ χS : Chart} {A B g : ℕ}
    (hyp : CoinBandHyp c P Q S κ ρ χS A B g)
    {t : ℕ} (ht : 1 ≤ t) (htm : t < span κ.D) {C : Diagram}
    (hC : bandComponents S g κ.ω.width (t * A) = {C}) :
    χS.ω.IsLegalNonempty ∧ χS.ω.case = .a ∧ Coincident.Hat.FullSpanHat χS.ω ∧
      (wordA κ.D (t : ℤ) = 0 ∨ wordA κ.D (t : ℤ) = 1) ∧
      (wordA κ.D (t : ℤ) = 0 → cellSchur C = cellSchur (hatMarkWindow χS.ω)) ∧
      (wordA κ.D (t : ℤ) = 1 → cellSchur C = cellSchur χS.ω.W) := by
  obtain ⟨-, hk, -, -, hSD, cf, hA, -, -, hug, hH, hspS⟩ := hyp
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) κ.ω.width (span χS.D) := by
    rw [hSD]; rw [← hA]; exact cf
  have hA0 : 0 < A := by
    have hp := cf.minimal.1.2.2.2.period_pos
    rw [cf.period] at hp
    change 0 < κ.period at hp
    rw [hA] at hp
    have : 0 < A * g := by exact_mod_cast hp
    exact Nat.pos_of_mul_pos_right this
  have hu : 0 < κ.ω.width := by
    by_contra h0
    have h1 : κ.ω.width = 0 := by omega
    unfold markKind at hk
    rw [if_pos h1] at hk
    exact absurd hk (by decide)
  have htm' : t < span χS.D := by rw [hSD]; exact htm
  obtain ⟨V, hV⟩ := seam_interior_window hcf hug hA0 hu ht htm'
  have hω : χS.ω.IsLegal := hcf.minimal.1.2.2.2
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [MarkedInner.width, span, contents, h]
    have := hcf.width
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hω, hW⟩
  have hc : χS.ω.case = .a := hcf.case_a
  obtain ⟨s, hp⟩ := hcf.phases
  have hf : Coincident.Hat.FullSpanHat χS.ω :=
    Coincident.Hat.fullSpanHat_of_phase_le hl hc hp le_rfl
  have hb := wordA_zero_or_one hcf.minimal.1.1 ht htm'
  have hspan : span S / g = span κ.D * A := by
    have hg : 0 < g := by omega
    rw [hspS, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hug, zero_add]
  have hjL : t * A < span κ.D * A := Nat.mul_lt_mul_of_pos_right htm hA0
  have hconn : IsEdgeConnected (translate V
      (if wordA χS.D (t : ℤ) = 0 then hatMarkWindow χS.ω else χS.ω.W)) := by
    refine (isConnectedSkew_translate V ?_).2
    split_ifs
    · exact hf.1
    · exact hl.nonemptyMark.2.1
  have hCe := bandComponent_eq_window hH hspan hug hu (Nat.mul_pos ht hA0) (by omega) hconn
    (fun z => by rw [mem_translate]; exact (hV z).symm) hC
  have hcs : cellSchur C = cellSchur
      (if wordA χS.D (t : ℤ) = 0 then hatMarkWindow χS.ω else χS.ω.W) := by
    rw [hCe, cellSchur_translate]
  rw [hSD] at hb hcs
  refine ⟨hl, hc, hf, hb, fun h0 => ?_, fun h1 => ?_⟩
  · rw [hcs, if_pos (by rw [hSD] at *; exact h0)]
  · rw [hcs, if_neg (by rw [h1]; decide)]

/-- **Seam bands carrying one class have steps of one direction.** -/
theorem coin_seamStep_distinct {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {P Q S : Diagram} {κ ρ χS : Chart} {A B g : ℕ}
    (hyp : CoinBandHyp c P Q S κ ρ χS A B g)
    {t t' : ℕ} (ht : 1 ≤ t) (htm : t < span κ.D) (ht' : 1 ≤ t') (ht'm : t' < span κ.D)
    {C C' : Diagram} (hC : bandComponents S g κ.ω.width (t * A) = {C})
    (hC' : bandComponents S g κ.ω.width (t' * A) = {C'})
    (hs : cellSchur C = cellSchur C') : wordA κ.D (t : ℤ) = wordA κ.D (t' : ℤ) := by
  obtain ⟨hl, hc, hf, hb, h0, h1⟩ := coin_seam_component_class c hyp ht htm hC
  obtain ⟨-, -, -, hb', h0', h1'⟩ := coin_seam_component_class c hyp ht' ht'm hC'
  have hne := Coincident.Hat.hat_not_cellSchur_eq hl hc hf
  rcases hb with e | e <;> rcases hb' with e' | e'
  · rw [e, e']
  · exact absurd ((h0 e).symm.trans (hs.trans (h1' e'))) hne
  · exact absurd ((h0' e').symm.trans (hs.symm.trans (h1 e))) hne
  · rw [e, e']

/-- **`CoincidentSeamLine`.**  A class at every seam makes the outer a line. -/
theorem coincidentSeamLine : CoincidentSeamLine := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp φ hall
  have hyp' := hyp
  obtain ⟨-, hk, -, -, hSD, cf, hA, -, -, hug, hH, hspS⟩ := hyp'
  have hone : ∀ t : ℕ, 1 ≤ t → t < span κ.D → ∃ C, bandComponents S g κ.ω.width (t * A) = {C} ∧
      cellSchur C = φ := by
    intro t ht1 htm
    have hA0 : 0 < A := by
      have hp := cf.minimal.1.2.2.2.period_pos
      rw [cf.period] at hp
      change 0 < κ.period at hp
      rw [hA] at hp
      have : 0 < A * g := by exact_mod_cast hp
      exact Nat.pos_of_mul_pos_right this
    have hjL : t * A < span κ.D * A := Nat.mul_lt_mul_of_pos_right htm hA0
    obtain ⟨C, hC, -⟩ := coin_source_band_single hk cf hSD hA hug hH hspS
      (Nat.mul_pos ht1 hA0) hjL
    obtain ⟨-, C', hC', hφ⟩ := mem_filter.mp (hall t ht1 htm)
    rw [hC, mem_singleton] at hC'
    exact ⟨C, hC, by rw [← hC']; exact hφ⟩
  have hD : IsConnectedSkew χS.D := cf.minimal.1.1
  have hDi : interior χS.D = ∅ := cf.outer_ribbon
  rw [hSD] at hD hDi ⊢
  have hcls : ∀ t t' : ℕ, 1 ≤ t → t < span κ.D → 1 ≤ t' → t' < span κ.D →
      wordA κ.D (t : ℤ) = wordA κ.D (t' : ℤ) := by
    intro t t' ht htm ht' ht'm
    obtain ⟨C, hC, hφ⟩ := hone t ht htm
    obtain ⟨C', hC', hφ'⟩ := hone t' ht' ht'm
    exact coin_seamStep_distinct c hyp ht htm ht' ht'm hC hC' (hφ.trans hφ'.symm)
  refine isLine_of_steps_eq hD hDi fun j hj1 hj2 => ?_
  lift j to ℕ using (by omega)
  have key := hcls j (j + 1) (by omega) (by omega) (by omega) (by omega)
  push_cast at key ⊢
  exact key

end SkewRibbonPeriod
