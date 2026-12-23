-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/KeyAssembly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/KeyAssembly.lean (dependency closure of the cell admission)
import SkewGluing.Lines
import SkewAreaInduction.ChildKeys
import SkewAreaInduction.DiscretePeriodDispatch
import SkewAreaInduction.MainStatement
import SkewAreaInduction.PeriodBridge

/-!
# Rooted-key invariance at the current area, by the topology of the larger-period outer

Formalizes the period comparison and the assembly of the area step (`sec:key-assembly`,
`sec:assembly`), in particular `prop:nonsingleton-key`, `prop:discrete-strict`,
`thm:key-by-topology`, and `lem:r5-finish`: the rooted-key
component `K_{n+1}` of the area step, assembled from `J(n)` and the period-comparison cases,
without separate period and mark statements.

Two rooted Schur mates `F`, `G` of area `n + 1` with source-minimal charts are compared after
orienting them so that the first has the larger period.  Then exactly one of four cases holds.

* **A proper line-inner chart somewhere in the class.**  Every pair of members has a common
  final factor (`shields-2026-skew-gluing.tex#lem:gluing-lines`), so the keys agree.
  Proved: `key_eq_of_lineInner`.
* **The larger-period outer is a ribbon** (empty interior).  R3-a gives equal periods and R3-b
  puts the second diagram in the prescribed full fiber, whose members all carry the key.
  Proved by `ribbonRecognition`.
* **The larger-period outer has a nonsingleton interior component.**  Proved:
  `nonsingleton_key_strong` (`prop:nonsingleton-key`, under `K_{≤n}` and the two displayed inners
  nonline) and its consumer form `nonsingletonCaseKey`.
* **The larger-period outer has nonempty discrete interior.**  `DiscreteCaseKey`, split into the
  strict comparison `DiscreteStrictExcluded` and equal periods.  At equal periods
  `discreteEqualPeriodStrong` proves R5 (`lem:r5-finish`) using the marked-factor probes.  In the
  strict comparison the divisible branch follows by aligned descent and the nondividing
  branch by the period-comparison exclusions.

`keyInvarianceAt_succ` proves `K_{n+1}` from `J(n)`.
`globalClassification_of_obligations` starts at `J(0)` and takes only restoration (R1) and
root existence (R2) at the next area given the lower package.

Sorry-free.
-/

namespace SkewAreaInduction

open SkewGluing

/-! ### The case statements -/

/-- **The strict discrete comparison is excluded** (`prop:discrete-strict`). Assume `J(n)`.
There are no Schur-equal `F`, `G` of area `n + 1` with
source-minimal charts `χ`, `χ'` of periods `p > q`, no member of the class with a proper
line-inner chart, and the outer of `χ` with nonempty discrete interior. -/
def DiscreteStrictExcluded (n : ℕ) : Prop :=
  ∀ (F G : Diagram) (χ χ' : Chart), JointPackage n →
    (∀ K : Diagram, connectedClass (cellSchur F) K →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart K) →
    cellSchur F = cellSchur G → F.card = n + 1 → χ.IsSourceMinimal F → χ'.IsSourceMinimal G →
    χ'.period < χ.period → HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty →
    False

/-- **The nonempty discrete larger-period outer.**  Assume `J(n)`.  Let `F`, `G` be Schur-equal of
area `n + 1` with source-minimal charts `χ`, `χ'` of periods `p ≥ q`, no member of the class with a
proper line-inner chart, and the outer of `χ` with nonempty discrete interior.  Then the keys
agree. -/
def DiscreteCaseKey (n : ℕ) : Prop :=
  ∀ (F G : Diagram) (χ χ' : Chart), JointPackage n →
    (∀ K : Diagram, connectedClass (cellSchur F) K →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart K) →
    cellSchur F = cellSchur G → F.card = n + 1 → χ.IsSourceMinimal F → χ'.IsSourceMinimal G →
    χ'.period ≤ χ.period → HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty →
    χ.key = χ'.key

/-- **The larger-period outer with two adjacent interior cells.**  The setting of
`DiscreteCaseKey`, with the interior of the outer of `χ` not discrete.  Then the keys agree.
Proved: `nonsingletonCaseKey`. -/
def NonsingletonCaseKey (n : ℕ) : Prop :=
  ∀ (F G : Diagram) (χ χ' : Chart), JointPackage n →
    (∀ K : Diagram, connectedClass (cellSchur F) K →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart K) →
    cellSchur F = cellSchur G → F.card = n + 1 → χ.IsSourceMinimal F → χ'.IsSourceMinimal G →
    χ'.period ≤ χ.period → ¬ HasDiscreteInterior χ.D → χ.key = χ'.key

/-- **`prop:nonsingleton-key`.**  Assume `K_{≤n}`.  Let `F`, `H` be Schur-equal of area `n + 1`,
with source-minimal charts `χ = (D, ω)`, `ψ = (C, η)` of periods `p ≥ q`, nonline inners, and a
component `T` of `D^-` with at least two cells.  Then the keys agree.  Proved:
`nonsingleton_key_strong`. -/
def NonsingletonKeyStrong (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ ψ : Chart), KeyInvarianceLE n →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → ψ.IsSourceMinimal H →
    ψ.period ≤ χ.period → ¬ LineInner χ.ω → ¬ LineInner ψ.ω →
    ∀ T ∈ edgeComponents (SkewRibbonPeriod.interior χ.D), 2 ≤ T.card → χ.key = ψ.key

/-- **`prop:discrete-strict`, first assertion.**  Assume `J(n)`.  There are no Schur-equal `F`, `H`
of area `n + 1` with source-minimal charts `χ`, `ψ` of periods `p > q` with `q ∣ p`, a nonline
inner of `ψ`, and the outer of `χ` with nonempty discrete interior.  Proved:
`discreteStrictDivisibleExcluded`. -/
def DiscreteStrictDivisibleExcluded (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ ψ : Chart), JointPackage n →
    cellSchur F = cellSchur H → F.card = n + 1 → χ.IsSourceMinimal F → ψ.IsSourceMinimal H →
    ¬ LineInner ψ.ω → ψ.period < χ.period → ψ.period ∣ χ.period →
    HasDiscreteInterior χ.D → (SkewRibbonPeriod.interior χ.D).Nonempty → False

/-! ### The nonsingleton outer -/

/-- **`prop:nonsingleton-key`.**  The child `X = T ∘_ω E` has span `p N_T + w ≥ 2p ≥ q`, so it is a
child `V ∘_η U` of the second chart (`exists_child_eq`); a one-cell `V` would have span
`q + u < 2q`, so `V` has at least two cells.  `|X| ≤ n` by child descent, and
`key_eq_of_probes` finishes. -/
theorem nonsingleton_key_strong (n : ℕ) : NonsingletonKeyStrong n := by
  intro F H χ ψ hK hs hn hχ hψ hpq hnχ hnψ T hT hT2
  have hp : cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D) := by
    rw [cellSchur_parent_eq hχ.2.1, cellSchur_parent_eq hψ.2.1, hs]
  have hTc : IsConnectedSkew T :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1.1) hT
  have hTs := two_le_span_of_two_le_card hTc hT2
  have hX := MarkedInner.span_compose hTc hχ.1.2.2.2
  have hq0 := hψ.1.2.2.2.period_pos
  have hu : (ψ.ω.width : ℤ) < ψ.ω.period := hψ.1.2.2.2.2.2.1.2
  have hpq' : ψ.ω.period ≤ χ.ω.period := hpq
  have hTs' : (2 : ℤ) ≤ span T := by exact_mod_cast hTs
  have hw := Int.natCast_nonneg χ.ω.width
  have hspan : ψ.ω.period ≤ (span (χ.ω.compose T) : ℤ) := by rw [hX]; nlinarith
  obtain ⟨V, hV, hVs⟩ := exists_child_eq hχ.1.2.2.2 hψ.1.2.2.2 hχ.1.1 hχ.1.2.1 hψ.1.1 hψ.1.2.1
    hp hT hspan
  have hVc : IsConnectedSkew V :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1.1) hV
  have hY := MarkedInner.span_compose hVc hψ.1.2.2.2
  have hXY := span_eq_of_cellSchur_eq (hχ.1.2.2.2.isConnectedSkew_compose hTc)
    (hψ.1.2.2.2.isConnectedSkew_compose hVc) hVs
  have hV2 : 2 ≤ span V := by
    by_contra hc
    have hV1 : span V = 1 := by
      have := Finset.card_pos.mpr (hVc.2.1.image content)
      change 0 < span V at this
      omega
    have e : (span (χ.ω.compose T) : ℤ) = span (ψ.ω.compose V) := by exact_mod_cast hXY
    rw [hX, hY, hV1] at e
    push_cast at e
    nlinarith
  have hXn : (χ.ω.compose T).card ≤ n := by
    have := card_compose_component_lt hχ.1 hχ.2.1 hT
    omega
  exact (key_eq_of_probes hK hχ hψ hs hnχ hnψ hTc hT2 hVc (hV2.trans Finset.card_image_le) hVs
    hXn).2

/-- The nonsingleton case in the form consumed by the assembly: `J(n)` gives `K_{≤n}`, the
class-wide absence of line-inner charts makes both displayed inners nonline, and a non-discrete
interior has a component with at least two cells. -/
theorem nonsingletonCaseKey (n : ℕ) : NonsingletonCaseKey n := by
  intro F G χ χ' hJ hline hs hn hχ hχ' hpq hdisc
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hG := isConnectedSkew_of_isSourceMinimal hχ'
  obtain ⟨T, hT, hT2⟩ := exists_component_two_le_card_of_not_discrete hdisc
  exact nonsingleton_key_strong n F G χ χ' hJ.2 hs hn hχ hχ' hpq
    (not_lineInner_of_noLine hline ⟨hF, rfl⟩ hχ) (not_lineInner_of_noLine hline ⟨hG, hs.symm⟩ hχ')
    T hT hT2

/-! ### The discrete outer at equal periods -/

/-- **R5, `lem:r5-finish`, from the marked-factor probes.**  The probes have area at most
`n + 1 - p ≤ n`, and `key_eq_of_probes` finishes. -/
theorem discreteEqualPeriodStrong (n : ℕ) : DiscreteEqualPeriodStrong n := by
  intro F H χ ψ hK hs hn hχ hψ hpq hnχ hnψ hdisc hne
  obtain ⟨X, X', hX, hX2, hX', hX'2, hXs, hXn⟩ :=
    discreteTransportProbes F H χ ψ hs hχ.1 hχ.2.1 hψ.1 hψ.2.1 hpq hdisc hne
  have hp0 : 0 < χ.period := hχ.1.2.2.2.period_pos
  have hp1 : 1 ≤ χ.period.toNat := by omega
  exact key_eq_of_probes hK hχ hψ hs hnχ hnψ hX hX2 hX' hX'2 hXs (by omega)

/-- R5 in the form used when the Schur class has no proper line-inner chart. -/
theorem discreteOuterEqualPeriod : DiscreteOuterEqualPeriod := by
  intro n F H χ ψ hJ hline hs hn hχ hψ hpq hdisc hne
  exact (discreteEqualPeriodStrong n F H χ ψ hJ.2 hs hn hχ hψ hpq
    (not_lineInner_of_noLine hline ⟨isConnectedSkew_of_isSourceMinimal hχ, rfl⟩ hχ)
    (not_lineInner_of_noLine hline ⟨isConnectedSkew_of_isSourceMinimal hψ, hs.symm⟩ hψ)
    hdisc hne).2

/-! ### The discrete outer at a smaller period -/

/-- **`prop:discrete-strict`, first assertion.**  A cell of the discrete `D^-` gives
`s_E = s_{V ∘_η U}` for a component `V` of `C^-` (`exists_inner_child`); `p ≥ 2q > q + u` forces
`V` to have at least two cells.  The child `V ∘_η U` has area below `n + 1`, its displayed chart is
source-minimal (`shields-2026-skew-ribbon-period.tex#lem:oim`), and lower landing
(`shields-2026-skew-ribbon-period.tex#lem:lower-full`) puts `E` in its full fiber, so
`E` has a proper chart of period `q` (`exists_transfer_chart`).  Aligned reassociation lifts it to
a proper chart of `F` of period `q` (`lift_inner_root`), whose score is strictly smaller
(`score_lt_of_dvd`), against the source minimum of `F`. -/
theorem discreteStrictDivisibleExcluded (n : ℕ) : DiscreteStrictDivisibleExcluded n := by
  intro F H χ ψ hJ hs hn hχ hψ hnψ hlt hdvd hdisc hne
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hH := isConnectedSkew_of_isSourceMinimal hψ
  have hp : cellSchur (χ.ω.compose χ.D) = cellSchur (ψ.ω.compose ψ.D) := by
    rw [cellSchur_parent_eq hχ.2.1, cellSchur_parent_eq hψ.2.1, hs]
  obtain ⟨V, hV, hVs⟩ := exists_inner_child hχ.1 hψ.1 hp hdisc hne hlt.le
  have hVc : IsConnectedSkew V :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hψ.1.1.1) hV
  have hEc : IsConnectedSkew χ.ω.E := hχ.1.2.2.2.1.1
  have hGc : IsConnectedSkew (ψ.ω.compose V) := hψ.1.2.2.2.isConnectedSkew_compose hVc
  have hq0 : 0 < ψ.period := hψ.1.2.2.2.period_pos
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hc
    have : k ≤ 1 := by omega
    nlinarith
  -- `V` has at least two cells
  have hV2 : 2 ≤ span V := by
    by_contra hc
    have hV1 : span V = 1 := by
      have := Finset.card_pos.mpr (hVc.2.1.image content)
      change 0 < span V at this
      omega
    have e : (span χ.ω.E : ℤ) = span (ψ.ω.compose V) := by
      exact_mod_cast span_eq_of_cellSchur_eq hEc hGc hVs
    rw [hχ.1.2.2.2.1.span_eq, MarkedInner.span_compose hVc hψ.1.2.2.2, hV1] at e
    have hu : (ψ.ω.width : ℤ) < ψ.ω.period := hψ.1.2.2.2.2.2.1.2
    have hw := Int.natCast_nonneg χ.ω.width
    have hk' : χ.ω.period = ψ.ω.period * k := hk
    push_cast at e
    nlinarith
  have hV2c : 2 ≤ V.card := hV2.trans Finset.card_image_le
  -- lower landing
  have hGn : (ψ.ω.compose V).card < n + 1 := by
    have := card_compose_component_lt hψ.1 hψ.2.1 hV
    rw [← card_eq_of_cellSchur_eq hF hH hs, hn] at this
    exact this
  have hmin := SkewRibbonPeriod.outerIndependentMinimality ψ H hψ (fun h => hnψ (Or.inl h))
    (fun h => hnψ (Or.inr h)) V hVc hV2c
  have hJL : SkewRibbonPeriod.JLower (n + 1) := ((jointBelow_succ_iff n).mpr hJ).toJLower
  have hfib := SkewRibbonPeriod.lower_full_jlower hJL hGn hmin (G' := χ.ω.E) ⟨hEc, hVs⟩
  obtain ⟨χ'', h'', ⟨t, ht⟩, -, -, hper''⟩ := exists_transfer_chart hmin.1 hfib
  have hper : χ''.ω.period = ψ.ω.period := hper''
  -- the lifted chart of `F`
  obtain ⟨δ, hδ, ⟨r, hr⟩, hδp⟩ := hχ.1.lift_inner_root h''.2.2.2 h''.2.2.1 h''.1 h''.2.1 ht
    (by rw [hper]; exact ⟨k, hk⟩)
  have cδ : δ.IsChartOf F := by
    obtain ⟨s, hsF⟩ := hχ.2.1
    exact ⟨s + r, by rw [hsF, hr, translate_translate]⟩
  have hle := hχ.2.2 δ hδ cδ
  rw [hχ.1.score_eq hχ.2.1, hδ.score_eq cδ] at hle
  have hδq : δ.period = ψ.period := hδp.trans hper
  have hpt : χ.period.toNat = ψ.period.toNat * k.toNat := by
    rw [hk, Int.toNat_mul hq0.le (by omega)]
  have hlt' : SkewGluing.score (span F) δ.period.toNat <
      SkewGluing.score (span F) χ.period.toNat := by
    rw [hδq, hpt]
    refine score_lt_of_dvd (dvd_mul_right _ _) ?_
    have : 2 ≤ k.toNat := by omega
    have : 0 < ψ.period.toNat := by omega
    nlinarith
  exact absurd hle (not_le.mpr hlt')

/-- The strict nondividing branch of `prop:discrete-strict` on the original supplied charts. -/
theorem discreteStrictNondivisibleExcluded {n : ℕ} {F G : Diagram} {χ ψ : Chart}
    (hJ : JointPackage n)
    (hline : ∀ K : Diagram, connectedClass (cellSchur F) K →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart K)
    (hs : cellSchur F = cellSchur G) (hn : F.card = n + 1)
    (hχ : χ.IsSourceMinimal F) (hψ : ψ.IsSourceMinimal G)
    (hlt : ψ.period < χ.period) (hnd : ¬ ψ.period ∣ χ.period)
    (hdisc : HasDiscreteInterior χ.D) (hne : (SkewRibbonPeriod.interior χ.D).Nonempty) :
    False := by
  have hnχ := not_lineInner_of_noLine hline ⟨isConnectedSkew_of_isSourceMinimal hχ, rfl⟩ hχ
  have hnψ := not_lineInner_of_noLine hline ⟨isConnectedSkew_of_isSourceMinimal hψ, hs.symm⟩ hψ
  have hparents : cellSchur χ.parent = cellSchur ψ.parent :=
    (cellSchur_parent_eq hχ.2.1).trans (hs.trans (cellSchur_parent_eq hψ.2.1).symm)
  have harea : χ.parent.card = n + 1 := by
    obtain ⟨z, hz⟩ := hχ.2.1
    simpa only [hz, SkewRibbonPeriod.card_translate'] using hn
  exact strict_discrete_parent hχ.1 hψ.1 (suppliedMinimum_of_sourceMinimal hχ)
    (suppliedMinimum_of_sourceMinimal hψ) (core_nonline hnχ) (core_nonline hnψ)
    hparents hdisc hne hlt hnd (harea.symm ▸ lowerLanding_of_jointPackage hJ)

/-- The divisible and nondividing cases exclude every strict discrete comparison. -/
theorem discreteStrictExcluded (n : ℕ) : DiscreteStrictExcluded n := by
  intro F G χ χ' hJ hline hs hn hχ hχ' hlt hdisc hne
  by_cases hd : χ'.period ∣ χ.period
  · exact discreteStrictDivisibleExcluded n F G χ χ' hJ hs hn hχ hχ'
      (not_lineInner_of_noLine hline ⟨isConnectedSkew_of_isSourceMinimal hχ', hs.symm⟩ hχ') hlt hd
      hdisc hne
  · exact discreteStrictNondivisibleExcluded hJ hline hs hn hχ hχ' hlt hd hdisc hne

/-- The discrete case splits into the strict exclusion and R5 at equal periods. -/
theorem discreteCaseKey_of_strict {n : ℕ} (hs : DiscreteStrictExcluded n) :
    DiscreteCaseKey n := by
  intro F G χ χ' hJ hline hFG hn hχ hχ' hpq hdisc hne
  rcases hpq.lt_or_eq with hlt | heq
  · exact (hs F G χ χ' hJ hline hFG hn hχ hχ' hlt hdisc hne).elim
  · exact discreteOuterEqualPeriod n F G χ χ' hJ hline hFG hn hχ hχ' heq hdisc hne

/-! ### The proved cases -/

/-- **A class with a proper line-inner chart.**  Every two members have equal keys: any two
non-translate members have a common final factor through the line inner
(`shields-2026-skew-gluing.tex#lem:gluing-lines`), so they lie in one component of the
common-factor graph (`shields-2026-skew-gluing.tex#prop:component-key`). -/
theorem key_eq_of_lineInner {P : Lambda} {F G : Diagram} (hFP : connectedClass P F)
    (hGP : connectedClass P G)
    (hline : ∃ K, connectedClass P K ∧ SkewRibbonPeriod.HasProperLineInnerChart K)
    {χ χ' : Chart} (hχ : χ.IsSourceMinimal F) (hχ' : χ'.IsSourceMinimal G) :
    χ.key = χ'.key := by
  obtain ⟨K, ⟨-, hKP⟩, χ₀, h₀, hc₀, hl₀⟩ := hline
  refine (component_key_iff olsonHarrisComposition hFP hGP hχ hχ').mpr ?_
  by_cases ht : ∃ t, G = translate t F
  · have he : classOf (⟨F, hFP⟩ : {F : Diagram // connectedClass P F}) = classOf ⟨G, hGP⟩ :=
      classOf_eq_iff.mpr ht
    rw [he]
  · have hcf : HasCommonFinalFactor cellSchur F G :=
      HasCommonFinalFactor.of_line_inner (Y := K) h₀ hl₀ hc₀ hFP.1.1 hGP.1.1
        (hFP.2.trans hKP.symm) (hGP.2.trans hKP.symm) ht
    have hadj : (classGraph (connectedClass P)).Adj (classOf ⟨F, hFP⟩) (classOf ⟨G, hGP⟩) :=
      classGraph_adj_iff (x := ⟨F, hFP⟩) (y := ⟨G, hGP⟩) |>.mpr hcf
    exact hadj.reachable

/-- **The ribbon case.**  If the second diagram lies in the prescribed full fiber of a
source-minimal chart of the first, the keys agree
(`shields-2026-skew-gluing.tex#thm:source-minimal-domination`,
`shields-2026-skew-gluing.tex#prop:component-key`). -/
theorem key_eq_of_mem_fiber {P : Lambda} {F G : Diagram} (hFP : connectedClass P F)
    (hGP : connectedClass P G) {χ χ' : Chart} (hχ : χ.IsSourceMinimal F)
    (hχ' : χ'.IsSourceMinimal G) (hmem : G ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) :
    χ.key = χ'.key :=
  (component_key_iff olsonHarrisComposition hFP hGP hχ hχ').mpr
    (((source_minimal_domination P ⟨F, hFP⟩ χ hχ).2 ⟨G, hGP⟩).1.mpr hmem)

/-! ### The assembly -/

/-- Key equality for an oriented pair, by the four cases. -/
theorem key_eq_of_oriented {n : ℕ} (hJ : JointPackage n)
    (hD : DiscreteCaseKey n) (hN : NonsingletonCaseKey n) {F G : Diagram}
    (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (hs : cellSchur F = cellSchur G)
    (hn : F.card = n + 1) {χ χ' : Chart} (hχ : χ.IsSourceMinimal F)
    (hχ' : χ'.IsSourceMinimal G) (hpq : χ'.period ≤ χ.period) : χ.key = χ'.key := by
  have hFP : connectedClass (cellSchur F) F := ⟨hF, rfl⟩
  have hGP : connectedClass (cellSchur F) G := ⟨hG, hs.symm⟩
  by_cases hline : ∃ K, connectedClass (cellSchur F) K ∧
      SkewRibbonPeriod.HasProperLineInnerChart K
  · exact key_eq_of_lineInner hFP hGP hline hχ hχ'
  have hline' : ∀ K : Diagram, connectedClass (cellSchur F) K →
      ¬ SkewRibbonPeriod.HasProperLineInnerChart K := fun K hK hl => hline ⟨K, hK, hl⟩
  by_cases hrib : SkewRibbonPeriod.interior χ.D = ∅
  · exact key_eq_of_mem_fiber hFP hGP hχ hχ'
      (ribbonRecognition n F G χ χ' hJ hline' hs hn hχ hχ' hpq hrib).2
  by_cases hdisc : HasDiscreteInterior χ.D
  · exact hD F G χ χ' hJ hline' hs hn hχ hχ' hpq hdisc (Finset.nonempty_iff_ne_empty.mpr hrib)
  · exact hN F G χ χ' hJ hline' hs hn hχ hχ' hpq hdisc

/-- **Rooted-key invariance at area `n + 1`** from `J(n)` and the two interior cases.
Orientation by period is free because key equality is symmetric. -/
theorem keyInvarianceAt_succ_of_cases {n : ℕ} (hJ : JointPackage n)
    (hD : DiscreteCaseKey n) (hN : NonsingletonCaseKey n) :
    KeyInvarianceAt (n + 1) := by
  intro F G hF hG hs hn _ _ χ χ' hχ hχ'
  rcases le_total χ'.period χ.period with hpq | hqp
  · exact key_eq_of_oriented hJ hD hN hF hG hs hn hχ hχ' hpq
  · have hn' : G.card = n + 1 := by rw [← card_eq_of_cellSchur_eq hF hG hs]; exact hn
    exact (key_eq_of_oriented hJ hD hN hG hF hs.symm hn' hχ' hχ hqp).symm

/-- Global classification from a base `J(n₀)` and, at each higher area `n + 1` given `J(n)`,
restoration (R1), root existence (R2), and the discrete and nonsingleton cases of key invariance. -/
theorem globalClassification_of_cases {n₀ : ℕ} (hbase : JointPackage n₀)
    (hstep : ∀ n, n₀ ≤ n → JointPackage n →
      RestoreAt (n + 1) ∧ ExistsAt (n + 1) ∧ DiscreteCaseKey n ∧ NonsingletonCaseKey n) :
    GlobalClassification :=
  globalClassification_of_base_of_areaSteps hbase fun n hn hJ =>
    have h := hstep n hn hJ
    ⟨h.1, h.2.1, keyInvarianceAt_succ_of_cases hJ h.2.2.1 h.2.2.2⟩

/-- Rooted-key invariance at the current area from the joint induction package below it. -/
theorem keyInvarianceAt_succ {n : ℕ} (hJ : JointPackage n) : KeyInvarianceAt (n + 1) :=
  keyInvarianceAt_succ_of_cases hJ (discreteCaseKey_of_strict (discreteStrictExcluded n))
    (nonsingletonCaseKey n)

/-- The conditional area step needs only restoration and existence at the new area. -/
theorem jointPackage_succ_of_restore_exists {n : ℕ} (hJ : JointPackage n)
    (hR : RestoreAt (n + 1)) (hE : ExistsAt (n + 1)) : JointPackage (n + 1) :=
  jointPackage_succ hJ hR hE (keyInvarianceAt_succ hJ)

/-- Global classification from restoration (R1) and root existence (R2) at the next area
under the lower joint package. The base `J(0)` and rooted-key step are proved. -/
theorem globalClassification_of_obligations
    (hstep : ∀ n, JointPackage n → RestoreAt (n + 1) ∧ ExistsAt (n + 1)) :
    GlobalClassification :=
  globalClassification_of_areaSteps fun n hJ =>
    let ⟨hR, hE⟩ := hstep n hJ
    ⟨hR, hE, keyInvarianceAt_succ hJ⟩

end SkewAreaInduction
