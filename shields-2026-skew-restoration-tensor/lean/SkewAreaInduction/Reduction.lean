-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/Reduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/Reduction.lean (dependency closure of the cell admission)
import SkewGluing.MainTheorems
import SkewAreaInduction.Soundness

/-!
# Completeness and its reduction

Formalizes direction (B) «Completeness» and obligation G7 («Necessity») of
`problem-statement.txt`, together with its exact reduction to the global assertions of
`shields-2026-skew-gluing.tex#thm:necessity-reduction`.

* `Completeness`: every Schur equality between connected skew diagrams is explained by the
  elementary equivalence `≈`.  This is the necessity half of the McNamara–van Willigenburg
  conjecture.  It is a definition here; it is **not proved**, and no theorem of this file
  assumes it except as the hypothesis of an implication.
* `Presentation.Corresponds.mvwEquiv`: the values of corresponding legal presentations (factors
  and marks agreeing up to transported rotation) are elementarily equivalent.
* `completeness_of_commonPresentations`, `completeness_of_terminalRigidityAndKeyInvariance`,
  `completeness_of_towersExhaustClasses`: each assertion of
  `shields-2026-skew-gluing.tex#thm:necessity-reduction` implies completeness.
* `MvWEquiv.reachable`: an elementary equivalence between two members of one connected Schur
  class is a walk in the rotation-augmented common-factor graph `Γ⁺(P)`.  Hence completeness
  makes every `Γ⁺(P)` connected (`augmented_connected_of_completeness`), and
  `shields-2026-skew-gluing.tex#thm:connectivity-reduction` gives (TR) and (RI).
* `completeness_iff_terminalRigidityAndKeyInvariance`, `completeness_iff_commonPresentations`,
  `completeness_iff_towersExhaustClasses`: completeness is **equivalent** to each of the three
  assertions of `shields-2026-skew-gluing.tex#thm:necessity-reduction`.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### The open direction -/

/-- **G7 (Necessity), the completeness direction (B).**  Every equality `s_F = s_G` of skew
Schur functions of connected skew diagrams is explained by a finite sequence of elementary
moves: `F ≈ G`.  This is the necessity half of the classification conjecture of
McNamara–van Willigenburg; it is open, and it is not proved here. -/
def Completeness : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → cellSchur F = cellSchur G →
    MvWEquiv F G

/-! ### Corresponding presentations are equivalent -/

/-- The recursion behind `Presentation.Corresponds.mvwEquiv`. -/
private theorem mvwEquiv_of_corresponds :
    ∀ {π π' : Presentation}, π.Corresponds π' → π.IsLegal → MvWEquiv π.value π'.value
  | .first _, .first _, h, _ => MvWEquiv.of_rotationMates h
  | .step π ω, .step π' ω', ⟨h, hω⟩, hl => by
    have ih := mvwEquiv_of_corresponds h hl.1
    have hD := Presentation.isConnectedSkew_value hl.1
    have hD' := Presentation.isConnectedSkew_value (h.isLegal hl.1)
    have hc : MvWEquiv (ω.compose π.value) (ω.compose π'.value) :=
      MvWEquiv.compose hl.2 hD hD' ih
    change MvWEquiv (ω.compose π.value) (ω'.compose π'.value)
    rcases hω with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine hc.trans (MvWEquiv.of_eq_translate (t := t) ?_)
      exact MarkedInner.compose_translate t π'.value ω
    · refine (hc.trans (MvWEquiv.reverse hl.2 hD')).trans (MvWEquiv.of_eq_translate (t := t) ?_)
      exact MarkedInner.compose_translate t π'.value ω.rotate
  | .first _, .step _ _, h, _ => h.elim
  | .step _ _, .first _, h, _ => h.elim

/-- The values of corresponding legal presentations are elementarily equivalent: each stage is
either the same marked inner up to translation (a composition move followed by a translation)
or its transported rotation (a composition move, a reversal and a translation). -/
theorem _root_.SkewGluing.Presentation.Corresponds.mvwEquiv {π π' : Presentation}
    (h : π.Corresponds π') (hl : π.IsLegal) : MvWEquiv π.value π'.value :=
  mvwEquiv_of_corresponds h hl

/-! ### The assertions of the necessity reduction imply completeness -/

/-- **A common presentation explains the equality.**  If every Schur-equal pair of connected
diagrams has a common legal presentation (`CommonPresentations`), then completeness holds. -/
theorem completeness_of_commonPresentations (h : CommonPresentations) : Completeness := by
  intro F G hF hG hFG
  obtain ⟨π, π', hl, -, hc, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h F G hF hG hFG
  have hF' : MvWEquiv F π.value := (MvWEquiv.of_eq_translate ha).symm
  exact (hF'.trans (hc.mvwEquiv hl)).trans (MvWEquiv.of_eq_translate hb)

/-- **(TR) and (RI) in every connected Schur class imply completeness**, through
`shields-2026-skew-gluing.tex#thm:necessity-reduction` (`necessity_reduction_tfae`). -/
theorem completeness_of_terminalRigidityAndKeyInvariance (h : TerminalRigidityAndKeyInvariance) :
    Completeness :=
  completeness_of_commonPresentations ((necessity_reduction_tfae.out 2 1).mp h)

/-- **Exhaustion of every class by tower reversal families implies completeness**, through
`shields-2026-skew-gluing.tex#thm:necessity-reduction`. -/
theorem completeness_of_towersExhaustClasses (h : TowersExhaustClasses) : Completeness :=
  completeness_of_commonPresentations ((necessity_reduction_tfae.out 3 1).mp h)

/-! ### Elementary equivalences are walks in the common-factor graph -/

/-- Equivalent diagrams lie in the same connected Schur classes. -/
theorem MvWEquiv.connectedClass_iff {P : Lambda} {F G : Diagram} (h : MvWEquiv F G) :
    connectedClass P F ↔ connectedClass P G := by
  unfold connectedClass
  rw [h.isConnectedSkew_iff, h.cellSchur_eq]

section Walks

variable {P : Lambda}

/-- Translates are the same vertex of `Γ⁺(P)`. -/
theorem reachable_of_eq_translate {F G : Diagram} (hF : connectedClass P F)
    (hG : connectedClass P G) {t : ℤ × ℤ} (h : G = SkewGluing.translate t F) :
    (connectedRotationData P).augmented.Reachable (classOf ⟨F, hF⟩) (classOf ⟨G, hG⟩) := by
  have e : classOf (⟨F, hF⟩ : {F // connectedClass P F}) = classOf ⟨G, hG⟩ :=
    classOf_eq_iff.mpr ⟨t, h⟩
  rw [e]

/-- Rotation mates are joined in `Γ⁺(P)`. -/
theorem reachable_of_rotationMates {F G : Diagram} (hF : connectedClass P F)
    (hG : connectedClass P G) (h : RotationMates F G) :
    (connectedRotationData P).augmented.Reachable (classOf ⟨F, hF⟩) (classOf ⟨G, hG⟩) := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact reachable_of_eq_translate hF hG ht
  · have e : classOf (⟨G, hG⟩ : {F // connectedClass P F}) =
        (connectedRotationData P).rot (classOf ⟨F, hF⟩) := by
      change _ = classRotate (S := connectedClass P) (fun _ h => connectedClass_rotate h)
        (classOf ⟨F, hF⟩)
      rw [classRotate_classOf]
      exact (classOf_eq_iff.mpr ⟨t, ht⟩).symm
    exact (connectedRotationData P).augmented_reachable_of_orbit_eq
      ((RotationData.orbit_eq_iff _).mpr (Or.inr e))

/-- Two members of a class with proper legal charts carrying the same marked inner up to
transported rotation and Schur-equal outers are joined in `Γ⁺(P)`: they are translates, or
they have a common final factor. -/
theorem reachable_of_charts {F G : Diagram} (hF : connectedClass P F) (hG : connectedClass P G)
    {χ₁ χ₂ : Chart} (p₁ : χ₁.IsProperLegal) (p₂ : χ₂.IsProperLegal) (c₁ : χ₁.IsChartOf F)
    (c₂ : χ₂.IsChartOf G) (hω : χ₁.ω.EquivTranslate χ₂.ω ∨ χ₁.ω.rotate.EquivTranslate χ₂.ω)
    (hs : cellSchur χ₁.D = cellSchur χ₂.D) :
    (connectedRotationData P).augmented.Reachable (classOf ⟨F, hF⟩) (classOf ⟨G, hG⟩) := by
  by_cases ht : ∃ t, G = SkewGluing.translate t F
  · obtain ⟨t, ht⟩ := ht
    exact reachable_of_eq_translate hF hG ht
  · have hadj : (classGraph (connectedClass P)).Adj (classOf ⟨F, hF⟩) (classOf ⟨G, hG⟩) :=
      classGraph_adj_iff.mpr ⟨ht, χ₁, χ₂, p₁, p₂, c₁, c₂, hω, hs⟩
    exact ((connectedRotationData P).augmented_adj_iff.mpr (Or.inl hadj)).reachable

/-- A connected diagram with fewer than two cells is a single cell. -/
private theorem eq_singleton_of_card {D : Diagram} (hD : IsConnectedSkew D) (h : ¬ 2 ≤ D.card) :
    ∃ d, D = {d} := by
  apply Finset.card_eq_one.mp
  have := hD.2.1.card_pos
  omega

/-- **An elementary equivalence inside a connected Schur class is a walk in `Γ⁺(P)`.**  Every
generator step between members of the class joins them in the rotation-augmented common-factor
graph: a translation is a single vertex; a rotation is a rotation edge; a composition or
reversal with both factors of at least two cells is a pair of proper charts with Schur-equal
outers (soundness of the outer equivalence), hence a common final factor or a translation; a
single-cell inner leaves the outers in the class, up to translation; and a single-cell outer
leaves translates of the inner and of its rotation. -/
theorem MvWEquiv.reachable {F G : Diagram} (h : MvWEquiv F G) (hF : connectedClass P F)
    (hG : connectedClass P G) :
    (connectedRotationData P).augmented.Reachable (classOf ⟨F, hF⟩) (classOf ⟨G, hG⟩) := by
  revert hF hG
  induction h with
  | refl F => intro hF hG; rfl
  | symm _ ih => intro hF hG; exact (ih hG hF).symm
  | trans h₁ _ ih₁ ih₂ =>
    intro hF hH
    have hG := h₁.connectedClass_iff.mp hF
    exact (ih₁ hF hG).trans (ih₂ hG hH)
  | translate t F => intro hF hG; exact reachable_of_eq_translate hF hG rfl
  | rotate F =>
    intro hF hG
    exact reachable_of_rotationMates hF hG (Or.inr ⟨0, translate_zero.symm⟩)
  | @compose ω hω D D' hD hD' hDD' ih =>
    intro hF hG
    have hs := hDD'.cellSchur_eq
    have hcard : D'.card = D.card := card_eq_of_cellSchur_eq hD hD'.1 hs.symm
    by_cases hE : 2 ≤ ω.E.card
    · by_cases hDc : 2 ≤ D.card
      · exact reachable_of_charts (χ₁ := ⟨D, ω⟩) (χ₂ := ⟨D', ω⟩) hF hG ⟨hD, hDc, hE, hω⟩
          ⟨hD', by change 2 ≤ D'.card; omega, hE,
            hω⟩ ⟨0, translate_zero.symm⟩ ⟨0, translate_zero.symm⟩
          (Or.inl (MarkedInner.EquivTranslate.refl ω)) hs
      · obtain ⟨d, hd⟩ := eq_singleton_of_card hD hDc
        obtain ⟨d', hd'⟩ := eq_singleton_of_card hD' (by omega)
        refine reachable_of_rotationMates hF hG ?_
        rw [hd, hd', MarkedInner.compose_singleton_outer, MarkedInner.compose_singleton_outer]
        exact RotationMates.of_translates (Or.inl ⟨0, translate_zero.symm⟩) rfl rfl
    · obtain ⟨a, ha⟩ := hω.compose_of_card_le_one hE hD.2.1
      obtain ⟨b, hb⟩ := hω.compose_of_card_le_one hE hD'.2.1
      have hD₀ : connectedClass P D := ⟨hD, by rw [← hF.2, ha, SkewGluing.cellSchur_translate]⟩
      have hD'₀ : connectedClass P D' := ⟨hD', by rw [← hG.2, hb, SkewGluing.cellSchur_translate]⟩
      exact ((reachable_of_eq_translate hD₀ hF ha).symm.trans (ih hD₀ hD'₀)).trans
        (reachable_of_eq_translate hD'₀ hG hb)
  | @reverse ω hω D hD =>
    intro hF hG
    have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
    have hEr : ω.rotate.E.card = ω.E.card := Chart.card_rotate ω.E
    by_cases hE : 2 ≤ ω.E.card
    · by_cases hDc : 2 ≤ D.card
      · exact reachable_of_charts (χ₁ := ⟨D, ω⟩) (χ₂ := ⟨D, ω.rotate⟩) hF hG ⟨hD, hDc, hE, hω⟩
          ⟨hD, hDc, by change 2 ≤ ω.rotate.E.card; omega, hωr⟩
          ⟨0, translate_zero.symm⟩ ⟨0, translate_zero.symm⟩
          (Or.inr (MarkedInner.EquivTranslate.refl _)) rfl
      · obtain ⟨d, hd⟩ := eq_singleton_of_card hD hDc
        refine reachable_of_rotationMates hF hG ?_
        rw [hd, MarkedInner.compose_singleton_outer, MarkedInner.compose_singleton_outer]
        exact RotationMates.of_translates
          (Or.inr ⟨0, translate_zero.symm⟩ : RotationMates ω.E ω.rotate.E) rfl rfl
    · obtain ⟨a, ha⟩ := hω.compose_of_card_le_one hE hD.2.1
      obtain ⟨b, hb⟩ := hωr.compose_of_card_le_one (by omega) hD.2.1
      refine reachable_of_rotationMates hF hG ?_
      rw [ha, hb]
      exact RotationMates.of_translates (Or.inl ⟨0, translate_zero.symm⟩) rfl rfl

end Walks

/-! ### Completeness implies the assertions of the necessity reduction -/

/-- **Completeness connects every class.**  Under completeness, the rotation-augmented
common-factor graph `Γ⁺(P)` of every nonempty connected Schur class is connected. -/
theorem augmented_connected_of_completeness (hC : Completeness) (P : Lambda)
    (hP : ∃ F, connectedClass P F) : (connectedRotationData P).augmented.Connected := by
  obtain ⟨F₀, hF₀⟩ := hP
  have : Nonempty (TranslationClass (connectedClass P)) := ⟨classOf ⟨F₀, hF₀⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨F, rfl⟩ := exists_classOf x
  obtain ⟨G, rfl⟩ := exists_classOf y
  exact (hC F.1 G.1 F.2.1 G.2.1 (F.2.2.trans G.2.2.symm)).reachable F.2 G.2

/-- **Completeness implies (TR) and (RI) in every connected Schur class**, through
`shields-2026-skew-gluing.tex#thm:connectivity-reduction` (`connectivity_reduction_class`). -/
theorem terminalRigidityAndKeyInvariance_of_completeness (hC : Completeness) :
    TerminalRigidityAndKeyInvariance := by
  intro P
  by_cases hP : ∃ F, connectedClass P F
  · exact ((connectivity_reduction_class P hP).out 1 4).mp
      (augmented_connected_of_completeness hC P hP)
  · have hP' : ∀ F, ¬ connectedClass P F := fun F hF => hP ⟨F, hF⟩
    exact ⟨fun F _ hF => absurd hF (hP' F), fun F _ hF => absurd hF (hP' F)⟩

/-! ### The equivalences -/

/-- **Completeness is equivalent to (TR) ∧ (RI) in every connected Schur class.** -/
theorem completeness_iff_terminalRigidityAndKeyInvariance :
    Completeness ↔ TerminalRigidityAndKeyInvariance :=
  ⟨terminalRigidityAndKeyInvariance_of_completeness,
    completeness_of_terminalRigidityAndKeyInvariance⟩

/-- **Completeness is equivalent to the existence of common presentations** for every
Schur-equal pair of connected diagrams. -/
theorem completeness_iff_commonPresentations : Completeness ↔ CommonPresentations :=
  completeness_iff_terminalRigidityAndKeyInvariance.trans (necessity_reduction_tfae.out 2 1)

/-- **Completeness is equivalent to exhaustion of every connected Schur class by the reversal
family of every complete source-minimal tower.** -/
theorem completeness_iff_towersExhaustClasses : Completeness ↔ TowersExhaustClasses :=
  completeness_iff_terminalRigidityAndKeyInvariance.trans (necessity_reduction_tfae.out 2 3)

end SkewAreaInduction
