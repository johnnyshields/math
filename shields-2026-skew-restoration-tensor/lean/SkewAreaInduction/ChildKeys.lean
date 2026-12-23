-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/ChildKeys.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/ChildKeys.lean (dependency closure of the cell admission)
import SkewAreaInduction.PeriodComparison
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Aligned.DerivativeStock
import SkewRibbonPeriod.Aligned.FullImageRatio
import SkewRibbonPeriod.Reduction.OuterIndependentMin
import SkewRibbonPeriod.Faithful.Faithful
import CornerGluing.ChildDescent

/-!
# Corner children and the transport of keys from children to parents

Supports `key-assembly-to-incorporate.tex` (`prop:nonsingleton-key`, `prop:discrete-strict`, first
assertion) and `r-5-finish-to-incorporate.tex` (`lem:r5-finish`).

* `exists_component_two_le_card_of_not_discrete`: an interior that is not discrete has an edge
  component with at least two cells.
* `singleton_mem_edgeComponents_of_discrete`: every cell of a discrete interior is a component.
* `exists_child_eq`: for Schur-equal composites `D ∘_ω E`, `C ∘_η U`, every corner child
  `s_{T ∘_ω E}` of span at least `q` is a corner child `s_{V ∘_η U}` of the second
  (`cd-thm:transport`; the normalization factors have span below `q`, the children are prime, and
  rational associates of skew Schur functions are equal).
* `uniform_of_eqvGen`: a chain of key identifications from `(ω, Q)` to `(η, Q')` is uniform in the
  outer function: it identifies `(ω, R)` with `(η, ι^c R)` for every `R`, carries every connected
  outer through `ω` to a connected outer through `η` with the same composite function, and
  relates the inner diagrams by translation and rotation.
* `key_eq_of_child_key`: equal keys of two children with the marked inners `ω`, `η` give equal keys
  of two Schur-equal parents with those marked inners, by fixed-mark faithfulness
  (`rp-lem:faithful`), and the two inner diagrams are rotation mates.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### Source-minimal charts and line inners -/

/-- A diagram with a source-minimal chart is connected. -/
theorem isConnectedSkew_of_isSourceMinimal {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) :
    IsConnectedSkew F := by
  obtain ⟨t, rfl⟩ := hχ.2.1
  exact isConnectedSkew_translate _ (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)

/-- In a class without proper line-inner charts, every source-minimal chart has a nonline inner. -/
theorem not_lineInner_of_noLine {P : Lambda} {G : Diagram} {χ : Chart}
    (hline : ∀ K : Diagram, connectedClass P K → ¬ SkewRibbonPeriod.HasProperLineInnerChart K)
    (hG : connectedClass P G) (hχ : χ.IsSourceMinimal G) : ¬ LineInner χ.ω :=
  fun hl => hline G hG ⟨χ, hχ.1, hχ.2.1, hl⟩

/-! ### The topology of the interior -/

/-- **An interior that is not discrete has a nonsingleton component**: two adjacent interior cells
lie in one edge component. -/
theorem exists_component_two_le_card_of_not_discrete {D : Diagram}
    (h : ¬ HasDiscreteInterior D) :
    ∃ T ∈ edgeComponents (SkewRibbonPeriod.interior D), 2 ≤ T.card := by
  classical
  simp only [HasDiscreteInterior, not_forall, not_not] at h
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  refine ⟨_, mem_edgeComponents.mpr ⟨x, hx, rfl⟩, ?_⟩
  have hx' := Finset.mem_filter.mpr ⟨hx, (Relation.ReflTransGen.refl :
    DiagReach (SkewRibbonPeriod.interior D) x x)⟩
  have hy' := Finset.mem_filter.mpr ⟨hy, (Relation.ReflTransGen.single ⟨hx, hy, hxy⟩ :
    DiagReach (SkewRibbonPeriod.interior D) x y)⟩
  have hne : x ≠ y := by
    rintro rfl
    simp [CellAdj] at hxy
  exact Finset.one_lt_card.mpr ⟨x, hx', y, hy', hne⟩

/-- Every cell of a discrete interior is an edge component by itself. -/
theorem singleton_mem_edgeComponents_of_discrete {D : Diagram} (h : HasDiscreteInterior D)
    {x : ℤ × ℤ} (hx : x ∈ SkewRibbonPeriod.interior D) :
    ({x} : Diagram) ∈ edgeComponents (SkewRibbonPeriod.interior D) := by
  classical
  have hC := mem_edgeComponents.mpr ⟨x, hx, rfl⟩
  convert hC using 1
  ext y
  simp only [Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro rfl
    exact ⟨hx, Relation.ReflTransGen.refl⟩
  · rintro ⟨-, hr⟩
    rcases hr.cases_head with he | ⟨c, ⟨-, hc, hadj⟩, -⟩
    · exact he.symm
    · exact (h x hx c hc hadj).elim

/-! ### Corner children -/

/-- **A corner child of one composite is a corner child of every Schur-equal composite**
(`cd-thm:transport`).  For legal `ω`, `η` with proper connected outers `D`, `C`,
`s_{D ∘_ω E} = s_{C ∘_η U}`, and a component `T` of `D^-` with `q ≤ N_{T ∘_ω E}`, there is a
component `V` of `C^-` with `s_{T ∘_ω E} = s_{V ∘_η U}`. -/
theorem exists_child_eq {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal) {D C : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hC : IsConnectedSkew C) (hC2 : 2 ≤ C.card)
    (hs : cellSchur (ω.compose D) = cellSchur (η.compose C)) {T : Diagram}
    (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior D))
    (hspan : η.period ≤ (span (ω.compose T) : ℤ)) :
    ∃ V ∈ edgeComponents (SkewRibbonPeriod.interior C),
      cellSchur (ω.compose T) = cellSchur (η.compose V) := by
  have hTc : IsConnectedSkew T := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hT
  have hX : IsConnectedSkew (ω.compose T) := hω.isConnectedSkew_compose hTc
  have hF : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hH : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hd : cellSchur (ω.compose T) ∣ cellSchur (SkewRibbonPeriod.interior (ω.compose D)) := by
    rw [SkewRibbonPeriod.corner_transport_skew hω hD hD2, SkewRibbonPeriod.childProduct_eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hT) _
  have hcorner : cellSchur (SkewRibbonPeriod.interior (ω.compose D)) =
      cellSchur (SkewRibbonPeriod.interior (η.compose C)) := by
    rw [SkewRibbonPeriod.cellSchur_eq_corner_skew (D := SkewRibbonPeriod.interior (ω.compose D))
        (CornerGluing.IsSkew.interior hF.1),
      SkewRibbonPeriod.cellSchur_eq_corner_skew (D := SkewRibbonPeriod.interior (η.compose C))
        (CornerGluing.IsSkew.interior hH.1)]
    exact SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hH hs
  rw [hcorner, SkewRibbonPeriod.corner_transport_skew hη hC hC2,
    SkewRibbonPeriod.childProduct_eq] at hd
  have hirr := SkewRibbonPeriod.irreducible_cellSchur_connected hX
  have hnot : ¬ cellSchur (ω.compose T) ∣ (SkewRibbonPeriod.toCornerMark η).transportScalar
      (SkewRibbonPeriod.toCornerMark_isLegal hη) C := by
    refine CornerGluing.MarkedInner.IsLegal.not_dvd_transportScalar _ C ?_
    rw [SkewRibbonPeriod.cellSchur_eq_corner hX, CornerGluing.polynomialSpan_cellSchur hX]
    exact hspan
  obtain ⟨V, hV, hfV⟩ := (hirr.prime.dvd_finsetProd_iff _).mp
    ((hirr.prime.dvd_mul.mp hd).resolve_left hnot)
  refine ⟨V, hV, ?_⟩
  have hVc : IsConnectedSkew V := isConnectedSkew_component (CornerGluing.IsSkew.interior hC.1) hV
  have hY : IsConnectedSkew (η.compose V) := hη.isConnectedSkew_compose hVc
  have hass := hirr.associated_of_dvd (SkewRibbonPeriod.irreducible_cellSchur_connected hY) hfV
  rw [SkewRibbonPeriod.cellSchur_eq_corner hX, SkewRibbonPeriod.cellSchur_eq_corner hY] at hass ⊢
  exact CornerGluing.cellSchur_eq_of_associated _ _ hass

/-! ### Rotation mates -/

theorem rotationMates_refl (F : Diagram) : RotationMates F F :=
  Or.inl ⟨0, translate_zero.symm⟩

theorem rotationMates_symm {F G : Diagram} (h : RotationMates F G) : RotationMates G F := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl ⟨-t, by rw [translate_translate, neg_add_cancel, translate_zero]⟩
  · refine Or.inr ⟨t, ?_⟩
    rw [rotate_translate_eq, rotate_rotate, translate_translate, add_neg_cancel, translate_zero]

theorem rotationMates_trans {F G K : Diagram} (h₁ : RotationMates F G) (h₂ : RotationMates G K) :
    RotationMates F K := by
  rcases h₁ with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases h₂ with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨b + a, translate_translate b a⟩
  · exact Or.inr ⟨b + -a, by rw [rotate_translate_eq, translate_translate]⟩
  · exact Or.inr ⟨b + a, translate_translate b a⟩
  · exact Or.inl ⟨b + -a, by rw [rotate_translate_eq, rotate_rotate, translate_translate]⟩

/-! ### Key chains are uniform in the outer function -/

/-- `ι^c`: the identity for `c = false` and the involution `ι` for `c = true`. -/
noncomputable def gaugeMap : Bool → Lambda → Lambda
  | false => id
  | true => schurInvolution

theorem gaugeMap_gaugeMap (b c : Bool) (R : Lambda) :
    gaugeMap c (gaugeMap b R) = gaugeMap (xor b c) R := by
  cases b <;> cases c <;> simp [gaugeMap, schurInvolution_involutive R]

/-- `ω` carries outers to `η` through `φ`: every connected outer `A` has a connected outer `A'`
with `s_{A'} = φ(s_A)` and `s_{A ∘_ω} = s_{A' ∘_η}`. -/
def OuterTransport (φ : Lambda → Lambda) (ω η : MarkedInner) : Prop :=
  ∀ A : Diagram, IsConnectedSkew A → ∃ A' : Diagram, IsConnectedSkew A' ∧
    cellSchur A' = φ (cellSchur A) ∧ cellSchur (ω.compose A) = cellSchur (η.compose A')

theorem OuterTransport.trans {φ ψ : Lambda → Lambda} {ω η θ : MarkedInner}
    (h₁ : OuterTransport φ ω η) (h₂ : OuterTransport ψ η θ) : OuterTransport (ψ ∘ φ) ω θ :=
  fun A hA =>
    let ⟨A', hA', hs', he'⟩ := h₁ A hA
    let ⟨A'', hA'', hs'', he''⟩ := h₂ A' hA'
    ⟨A'', hA'', by rw [hs'', hs']; rfl, he'.trans he''⟩

/-- **A chain of key identifications is uniform in the outer function.**  If `(ω, Q)` and `(η, Q')`
are identified by the key relation, then for one `c`: `(ω, R)` and `(η, ι^c R)` are identified for
every `R`; `ω` carries outers to `η` through `ι^c`, and `η` to `ω`; and the inner diagrams are
rotation mates.  Each generating step is the same identity of composites for every outer:
translation of the inner translates the composite, `ω* ∘ A* = (ω ∘ A)*`, and
`ω_a ∘ A = ω_b ∘ AT(A)` (`shields-2026-skew-gluing.tex#eq:gluing-gauge`). -/
theorem uniform_of_eqvGen {a b : MarkedInner × Lambda} (h : Relation.EqvGen KeyStep a b) :
    ∃ c : Bool, (∀ R : Lambda, Relation.EqvGen KeyStep (a.1, R) (b.1, gaugeMap c R)) ∧
      OuterTransport (gaugeMap c) a.1 b.1 ∧ OuterTransport (gaugeMap c) b.1 a.1 ∧
      RotationMates a.1.E b.1.E := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | translate t ω Q =>
      refine ⟨false, fun R => Relation.EqvGen.rel _ _ (KeyStep.translate t ω R), ?_, ?_,
        Or.inl ⟨t, rfl⟩⟩
      · intro A hA
        refine ⟨A, hA, rfl, ?_⟩
        change cellSchur (ω.compose A) = cellSchur ((ω.translate t).compose A)
        rw [MarkedInner.compose_translate, cellSchur_translate]
      · intro A hA
        refine ⟨A, hA, rfl, ?_⟩
        change cellSchur ((ω.translate t).compose A) = cellSchur (ω.compose A)
        rw [MarkedInner.compose_translate, cellSchur_translate]
    | rotate ω Q =>
      refine ⟨false, fun R => Relation.EqvGen.rel _ _ (KeyStep.rotate ω R), ?_, ?_,
        Or.inr ⟨0, translate_zero.symm⟩⟩
      · intro A hA
        exact ⟨rotate A, isConnectedSkew_rotate hA, cellSchur_rotate A,
          MarkedInner.cellSchur_compose_rotate_outer hA.2.1 ω⟩
      · intro A hA
        refine ⟨rotate A, isConnectedSkew_rotate hA, cellSchur_rotate A, ?_⟩
        have := MarkedInner.cellSchur_compose_rotate_outer (isConnectedSkew_rotate hA).2.1 ω
        rw [rotate_rotate] at this
        exact this.symm
    | gauge Q hE ha hb hv hla hlb =>
      refine ⟨true, fun R => Relation.EqvGen.rel _ _ (KeyStep.gauge R hE ha hb hv hla hlb), ?_,
        ?_, Or.inl ⟨0, by rw [translate_zero, hE]⟩⟩
      · intro A hA
        refine ⟨antitranspose A, isConnectedSkew_antitranspose hA, cellSchur_antitranspose A, ?_⟩
        dsimp only
        rw [MarkedInner.compose_antitranspose_gauge hA.2.1 hE ha hb hv]
      · intro A hA
        refine ⟨antitranspose A, isConnectedSkew_antitranspose hA, cellSchur_antitranspose A, ?_⟩
        dsimp only
        rw [MarkedInner.compose_antitranspose_gauge (isConnectedSkew_antitranspose hA).2.1 hE ha hb
          hv, antitranspose_antitranspose]
  | refl x =>
    exact ⟨false, fun R => Relation.EqvGen.refl _, fun A hA => ⟨A, hA, rfl, rfl⟩,
      fun A hA => ⟨A, hA, rfl, rfl⟩, rotationMates_refl _⟩
  | symm x y _ ih =>
    obtain ⟨c, hR, h₁, h₂, hm⟩ := ih
    refine ⟨c, fun R => ?_, h₂, h₁, rotationMates_symm hm⟩
    have := hR (gaugeMap c R)
    rw [gaugeMap_gaugeMap, Bool.xor_self] at this
    exact Relation.EqvGen.symm _ _ this
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨c, hR, h₁, h₁', hm⟩ := ih₁
    obtain ⟨d, hS, h₂, h₂', hm'⟩ := ih₂
    refine ⟨xor c d, fun R => ?_, ?_, ?_, rotationMates_trans hm hm'⟩
    · have := hS (gaugeMap c R)
      rw [gaugeMap_gaugeMap] at this
      exact Relation.EqvGen.trans _ _ _ (hR R) this
    · have e : gaugeMap (xor c d) = gaugeMap d ∘ gaugeMap c :=
        funext fun R => (gaugeMap_gaugeMap c d R).symm
      rw [e]
      exact h₁.trans h₂
    · have e : gaugeMap (xor c d) = gaugeMap c ∘ gaugeMap d :=
        funext fun R => by rw [Function.comp_apply, gaugeMap_gaugeMap, Bool.xor_comm]
      rw [e]
      exact h₂'.trans h₁'

/-- **Keys of children give keys of parents.**  Let `η` be legal, `D`, `C` connected, and
`s_{D ∘_ω E} = s_{C ∘_η U}`.  If two charts with the marked inners `ω` and `η` have equal keys,
then `[(ω, s_D)] = [(η, s_C)]`, and `U` is a translate of `E` or of `E*`.  The key chain carries
`D` to a connected `D'` with `s_{D'} = ι^c s_D` and `s_{D ∘_ω E} = s_{D' ∘_η U}`; fixed-mark
faithfulness (`rp-lem:faithful`) then gives `s_{D'} = s_C`. -/
theorem key_eq_of_child_key {ω η : MarkedInner} (hη : η.IsLegal) {X X' D C : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hs : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hk : (⟨X, ω⟩ : Chart).key = (⟨X', η⟩ : Chart).key) :
    (⟨D, ω⟩ : Chart).key = (⟨C, η⟩ : Chart).key ∧ RotationMates ω.E η.E := by
  obtain ⟨c, hR, hT, -, hm⟩ := uniform_of_eqvGen (Chart.key_eq_iff.mp hk)
  obtain ⟨D', hD', hsD', hc⟩ := hT D hD
  have hf : cellSchur D' = cellSchur C := SkewRibbonPeriod.faithful hη hD' hC (hc.symm.trans hs)
  refine ⟨Chart.key_eq_iff.mpr ?_, hm⟩
  have := hR (cellSchur D)
  rw [← hsD', hf] at this
  exact this

/-! ### Children of source-minimal charts -/

/-- The parent function of a chart of `F` is `s_F`. -/
theorem cellSchur_parent_eq {F : Diagram} {χ : Chart} (h : χ.IsChartOf F) :
    cellSchur (χ.ω.compose χ.D) = cellSchur F := by
  obtain ⟨t, rfl⟩ := h
  rw [cellSchur_translate]
  rfl

/-- A corner child of a proper chart of `F` has fewer cells than `F` (`cd-cor:proper-child`). -/
theorem card_compose_component_lt {χ : Chart} (hχ : χ.IsProperLegal) {F : Diagram}
    (hF : χ.IsChartOf F) {T : Diagram} (hT : T ∈ edgeComponents (SkewRibbonPeriod.interior χ.D)) :
    (χ.ω.compose T).card < F.card := by
  have h := (SkewRibbonPeriod.toCornerMark_isLegal hχ.2.2.2).child_card_descent hχ.1 hχ.2.1 hT
  rw [SkewRibbonPeriod.toCornerMark_compose, SkewRibbonPeriod.toCornerMark_compose] at h
  obtain ⟨t, rfl⟩ := hF
  rw [card_translate]
  exact h

/-- **Schur-equal probes through the two source-minimal marked inners give the parent keys**
(the finish of `prop:nonsingleton-key` and of `lem:r5-finish`).  Let `χ`, `ψ` be source-minimal
charts of Schur-equal `F`, `H`, with nonline inners, and let `X`, `X'` be connected outers with at
least two cells such that `s_{X ∘_ω E} = s_{X' ∘_η U}` and `|X ∘_ω E| ≤ n`.  Under `K_{≤n}` the
inners are rotation mates and `K(F) = K(H)`.  The displayed probe charts are source-minimal by the
outer-independent minimum (`cd-lem:outer-independent`), `K_{≤n}` identifies their keys, and
`key_eq_of_child_key` lifts the identification to the parents. -/
theorem key_eq_of_probes {n : ℕ} (hK : KeyInvarianceLE n) {F H : Diagram} {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsSourceMinimal H) (hs : cellSchur F = cellSchur H)
    (hnχ : ¬ LineInner χ.ω) (hnψ : ¬ LineInner ψ.ω) {X X' : Diagram} (hX : IsConnectedSkew X)
    (hX2 : 2 ≤ X.card) (hX' : IsConnectedSkew X') (hX'2 : 2 ≤ X'.card)
    (hXs : cellSchur (χ.ω.compose X) = cellSchur (ψ.ω.compose X'))
    (hXn : (χ.ω.compose X).card ≤ n) :
    RotationMates χ.ω.E ψ.ω.E ∧ χ.key = ψ.key := by
  have m1 := SkewRibbonPeriod.outerIndependentMinimality χ F hχ (fun h => hnχ (Or.inl h))
    (fun h => hnχ (Or.inr h)) X hX hX2
  have m2 := SkewRibbonPeriod.outerIndependentMinimality ψ H hψ (fun h => hnψ (Or.inl h))
    (fun h => hnψ (Or.inr h)) X' hX' hX'2
  have hk := hK _ _ (isConnectedSkew_of_isSourceMinimal m1) (isConnectedSkew_of_isSourceMinimal m2)
    hXs hXn ⟨_, m1.1, m1.2.1⟩ ⟨_, m2.1, m2.2.1⟩ _ _ m1 m2
  have hp : cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D) := by
    rw [cellSchur_parent_eq hχ.2.1, cellSchur_parent_eq hψ.2.1, hs]
  obtain ⟨h1, h2⟩ := key_eq_of_child_key hψ.1.2.2.2 hχ.1.1 hψ.1.1 hp hk
  exact ⟨h2, h1⟩

/-- **A discrete outer puts the source inner among the corner children of a Schur-equal chart of
smaller or equal period** (`cd-prop:beta-reduction`, the actual component).  A cell `x` of a
discrete `D^-` is a component, its child `{x} ∘_ω E` is a translate of `E`, of span `p + w ≥ q`,
and `exists_child_eq` places `s_E` among the children of the second chart. -/
theorem exists_inner_child {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D))
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty)
    (hq : ψ.period ≤ χ.period) :
    ∃ V ∈ edgeComponents (SkewRibbonPeriod.interior ψ.D),
      cellSchur χ.ω.E = cellSchur (ψ.ω.compose V) := by
  obtain ⟨x, hx⟩ := hne
  have hT := singleton_mem_edgeComponents_of_discrete hdisc hx
  have hsing := MarkedInner.compose_singleton_outer χ.ω x
  have hspan : ψ.ω.period ≤ (span (χ.ω.compose {x}) : ℤ) := by
    rw [hsing, span_translate, hχ.2.2.2.1.span_eq]
    have : ψ.ω.period ≤ χ.ω.period := hq
    have := Int.natCast_nonneg χ.ω.width
    omega
  obtain ⟨V, hV, hVs⟩ := exists_child_eq hχ.2.2.2 hψ.2.2.2 hχ.1 hχ.2.1 hψ.1 hψ.2.1 hs hT hspan
  rw [hsing, cellSchur_translate] at hVs
  exact ⟨V, hV, hVs⟩

end SkewAreaInduction
