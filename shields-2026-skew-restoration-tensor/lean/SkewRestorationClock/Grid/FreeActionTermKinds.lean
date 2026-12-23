/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermKinds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionTermChart

/-!
# The strip hypotheses `hY` of the three signals, by kind

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): "an incident child has strip derivative by `eq:strip`, even at its terminal by
the vanishing correction and fixed monic."

`dir_of_kind`: for an end of either kind (`inl` an `EndData`, `inr` the terminal data of a
`TermDataStrip`) the `Dir` predicate of `childOf` on a test direction `f°` of a reference strip
`ω_E ∘ R_E` follows from the equality of widths, the gridded ratio of the two `Γ`, and, for a terminal
datum only, the regularity of its terminal factor along the variation.  `hY_of_kinds` is the
conjunction for the left end (the reference itself, ratio `1`), the incident child (gridded ratio
`hgridY`) and the right end over the half-turn (ratio `1` since `Γ` is invariant), in the form of
`hY` in `free_action_final_strip_closed_tm`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

variable {p a : ℕ} {fpr : Lambda}

/-- The data of an end are of one of the two kinds of `exists_end_row`. -/
def EndKind (E : EndData p a ⊕ TermData fpr p a) : Prop :=
  (∃ E' : EndData p a, E = Sum.inl E') ∨ ∃ T : TermDataStrip fpr p a, E = Sum.inr T.toTermData

theorem span_strip_eq (E : EndData p a) :
    Prof.span (cellProfile (E.ω.compose E.R)).2 = E.N * p + E.ω.width := by
  have hC' := E.hω.isConnectedSkew_compose E.hR
  have hsR := span_compose_nat E.hω E.hp E.hR
  rw [E.hspR] at hsR
  rw [span_bd hC', hsR]

theorem griddedBelow_one' {n : ℕ} : GriddedBelow p n (1 : LambdaField⟦X⟧) := by
  intro k _ hk
  have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero p)
  rw [coeff_one, if_neg hk0]

/-- **The `Dir` of an end of either kind along a reference strip.** -/
theorem dir_of_kind {m : ℕ} (hf : Prime fpr) (E : EndData p a ⊕ TermData fpr p a)
    (hkind : EndKind E) (ωE : MarkedInner) (RE : Diagram) {W : LambdaField⟦X⟧}
    (P : (Fin (ωE.width + 1) → LambdaField) → Prop)
    (hwK : (childω E).width = ωE.width)
    (hgrid : GriddedBelow p (span (childR E) * p + (childω E).width + 1)
      (gammaPair ((childω E).compose (childR E)) * (gammaPair (ωE.compose RE))⁻¹))
    (hm : span (childR E) * p + (childω E).width ≤ m)
    (hreg : ∀ T : TermDataStrip fpr p a, E = Sum.inr T.toTermData →
      ∀ x : Fin (ωE.width + 1) → LambdaField, P x → rhoRow ωE.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) :
    ∀ x : Fin (ωE.width + 1) → LambdaField, P x → rhoRow ωE.width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries
          (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) →
        (childOf hf E).Dir D (fcirc (jtSeries * gammaPair (ωE.compose RE)) W ωE.width a p x) := by
  rcases hkind with ⟨E', rfl⟩ | ⟨T, rfl⟩
  · intro x _ hx D _ hv
    have hs := span_strip_eq E'
    have hN : span E'.R = E'.N := E'.hspR
    have hm' : span E'.R * p + E'.ω.width ≤ m := hm
    have hg' : GriddedBelow p (span E'.R * p + E'.ω.width + 1)
      (gammaPair (E'.ω.compose E'.R) * (gammaPair (ωE.compose RE))⁻¹) := hgrid
    rw [hN] at hm' hg'
    exact endDir_child_gen E' ωE RE x hx hwK hg' (isVariation_mono hv (by rw [hs]; exact hm'))
  · have hm' : span T.R * p + T.ω.width ≤ m := hm
    have hg' : GriddedBelow p (span T.R * p + T.ω.width + 1)
      (gammaPair (T.ω.compose T.R) * (gammaPair (ωE.compose RE))⁻¹) := hgrid
    rw [T.hspR] at hm' hg'
    exact hY_inr_gen hf T ωE RE hwK P hm' hg' (hreg T rfl)

/-- **`hY` of `free_action_final_strip_closed_tm` by kind.**  Left end: the reference strip itself;
child: gridded ratio `hgridY`; right end: the half-turn of the left strip.  Only the regularity of
the terminal factors of the terminal data remains an input. -/
theorem hY_of_kinds {m : ℕ} (hf : Prime fpr) (EL EY ER : EndData p a ⊕ TermData fpr p a)
    (hkL : EndKind EL) (hkY : EndKind EY) (hkR : EndKind ER)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hK : (childω EY).width = (childω EL).width)
    (hR : (childω ER).width = (childω EL).width) {W : LambdaField⟦X⟧}
    (P : (Fin ((childω EL).width + 1) → LambdaField) → Prop)
    (hgridY : GriddedBelow p (span (childR EY) * p + (childω EY).width + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hmL : span (childR EL) * p + (childω EL).width ≤ m)
    (hmY : span (childR EY) * p + (childω EY).width ≤ m)
    (hmR : span (childR ER) * p + (childω ER).width ≤ m)
    (regL : ∀ T : TermDataStrip fpr p a, EL = Sum.inr T.toTermData →
      ∀ x : Fin ((childω EL).width + 1) → LambdaField, P x → rhoRow (childω EL).width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)))
    (regY : ∀ T : TermDataStrip fpr p a, EY = Sum.inr T.toTermData →
      ∀ x : Fin ((childω EL).width + 1) → LambdaField, P x → rhoRow (childω EL).width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D)))
    (regR : ∀ T : TermDataStrip fpr p a, ER = Sum.inr T.toTermData →
      ∀ x : Fin ((childω EL).width + 1) → LambdaField, P x → rhoRow (childω EL).width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) :
    ∀ x : Fin ((childω EL).width + 1) → LambdaField, P x → rhoRow (childω EL).width W ⬝ᵥ x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) →
        (childOf hf EL).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) ∧
        (childOf hf EY).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) ∧
        (childOf hf ER).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p x) := by
  obtain ⟨sL, tL, NL, hωL, hpL, hf2L, hphL, hAL, hRL, hspL, hRrowL, ha1L, haNL⟩ := childStrip EL
  have hS := hωL.isConnectedSkew_compose hRL
  have hΓ0 : constantCoeff (gammaPair ((childω EL).compose (childR EL))) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hone : gammaPair ((childω EL).compose (childR EL)) *
      (gammaPair ((childω EL).compose (childR EL)))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hΓ0
  have hΓR : gammaPair ((childω ER).compose (childR ER)) =
      gammaPair ((childω EL).compose (childR EL)) := by
    rw [hERω, hERR, MarkedInner.rotate_compose hRL.2.1 (childω EL), gammaPair_rotate hS]
  have hspR : span (childR ER) = span (childR EL) := by rw [hERR, SkewGluing.span_rotate]
  intro x hP hx D hl hv
  refine ⟨dir_of_kind hf EL hkL _ _ P rfl (by rw [hone]; exact griddedBelow_one') hmL regL x hP hx D hl hv,
    dir_of_kind hf EY hkY _ _ P hK hgridY hmY regY x hP hx D hl hv,
    dir_of_kind hf ER hkR _ _ P hR ?_ hmR regR x hP hx D hl hv⟩
  rw [hΓR, hone]; exact griddedBelow_one'


/-- **`hY` of `free_action_final_strip_closed_tm` by kind, with the regularity of the terminal
factors only at the test vectors `lamVec x`, `x` a vector over `Λ`.**  The regularity must not be
asked for every field-valued test vector: scaling `x` by `λ` and `D` by `λ` scales the terminal factor
by `λ`, so regularity for all `λ` would force it to vanish. -/
theorem hY_of_kinds_lam {S : ℕ+} {m : ℕ} (hf : Prime fpr) (EL EY ER : EndData p a ⊕ TermData fpr p a)
    (hkL : EndKind EL) (hkY : EndKind EY) (hkR : EndKind ER)
    (hERω : childω ER = (childω EL).rotate) (hERR : childR ER = rotate (childR EL))
    (hK : (childω EY).width = (childω EL).width)
    (hR : (childω ER).width = (childω EL).width) {W : LambdaField⟦X⟧}
    (hgridY : GriddedBelow p (span (childR EY) * p + (childω EY).width + 1)
      (gammaPair ((childω EY).compose (childR EY)) *
        (gammaPair ((childω EL).compose (childR EL)))⁻¹))
    (hmL : span (childR EL) * p + (childω EL).width ≤ m)
    (hmY : span (childR EY) * p + (childω EY).width ≤ m)
    (hmR : span (childR ER) * p + (childω ER).width ≤ m)
    (regs : ∀ (K : EndData p a ⊕ TermData fpr p a) (T : TermDataStrip fpr p a),
      K = Sum.inr T.toTermData → (K = EL ∨ K = EY ∨ K = ER) →
      ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p (lamVec x)) →
        ∀ n, Reg fpr (coeff n (terminalFactor T.ω p T.M T.A T.R T.l T.c D))) :
    ∀ x : Fin ((childω EL).width + 1) → Lambda, (∀ i, S ∉ (x i).vars) →
      rhoRow (childω EL).width W ⬝ᵥ lamVec x = 0 →
      ∀ D : DerOn LambdaField, LocDer fpr D →
        IsVariation D m jtSeries (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p (lamVec x)) →
        (childOf hf EL).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p (lamVec x)) ∧
        (childOf hf EY).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p (lamVec x)) ∧
        (childOf hf ER).Dir D (fcirc (jtSeries * gammaPair ((childω EL).compose (childR EL)))
          W (childω EL).width a p (lamVec x)) := by
  intro x hLF hx D hl hv
  exact hY_of_kinds hf EL EY ER hkL hkY hkR hERω hERR hK hR (fun y => y = lamVec x) hgridY hmL hmY
    hmR (fun T hT y hy => by subst hy; exact regs _ T hT (Or.inl rfl) x hLF)
    (fun T hT y hy => by subst hy; exact regs _ T hT (Or.inr (Or.inl rfl)) x hLF)
    (fun T hT y hy => by subst hy; exact regs _ T hT (Or.inr (Or.inr rfl)) x hLF)
    (lamVec x) rfl hx D hl hv

end SkewRestorationClock.Grid
