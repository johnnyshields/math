/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/Reductions.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Statements.Headline
import SkewRestorationClock.Words.Chart

/-!
# Implications between the headline statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`, the paragraphs
after `thm:pitch`), «The prescribed marked fiber» (`sec:fiber`, `thm:fiber`,
`cor:two-slot-criterion`) and `sec:shifts` (conditional collective generation): the implications the paper derives
between the headline statements, with every unproved input an explicit hypothesis.

Facts about the copied `SkewGluing` development are theorems here (`parentConnected`,
`markedFiber_subset_connectedClass`, `mem_markedFiber_of_key_eq`).  Forward composition and reversal
and the gluing theorems are the copied `olsonHarrisComposition`, `gluing`,
`source_minimal_domination` and `component_key` of `SkewGluing.MainTheorems`.  The cited theorems
that are formalized in sibling developments but not in this tree stay hypotheses:

* `RootedKeyByTopology`: rooted-key invariance at area `n` from `J(n-1)` alone, the area
  induction development.

The proved implications:

* From `ThmPitch` alone: the proper pitches of connected Schur mates agree (`properPitches_eq`);
  a proper chart of one mate gives one of the other (`hasProperChart_of_mate`,
  `restoreAt_of_thmPitch`); source-minimal charts of mates have a common pitch and score
  (`sourceMinimal_period_score_eq`); a pitch-`p` chart of a mate of a source-minimal pitch-`p`
  chart is source-minimal (`isSourceMinimalChart_of_pitch`, the remark after conditional collective generation).
* `thm:fiber` from `ThmPitch` and `RootedKeyByTopology` (`thmFiberContained_of_thmPitch`).
* The passage from containment to the entire class by forward composition
  (`thmFiber_iff_contained`, `thmPrime_iff_contained`).
* The area induction (`areaInduction`): restoration and existence at every area, under the
  lower package, give the connected classification.
* Both directions of `cor:two-slot-criterion` from `ThmPitch` (`corTwoSlotCriterion_of_inputs`).
* `QUnrestricted` against `ThmFiber`, `ThmPrime` (`QUnrestrictedAtPitch`).

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-! ### Facts about the copied development -/

/-- The composite of a proper legal chart is connected by the local gluing theorem. -/
theorem parentConnected {χ : Chart} (h : χ.IsProperLegal) : IsConnectedSkew χ.parent :=
  h.2.2.2.isConnectedSkew_compose h.1

/-- Forward composition and reversal (Olson-Harris): the prescribed marked
fiber of a proper legal chart lies in the connected Schur class of its parent. -/
theorem markedFiber_subset_connectedClass {χ : Chart} (h : χ.IsProperLegal) :
    markedFiber χ.ω (cellSchur χ.D) ⊆ {G | connectedClass (cellSchur χ.parent) G} := by
  intro G hG
  rw [markedFiber_eq_fiberClass] at hG
  exact olsonHarrisComposition.fiberClass_subset_connectedClass h G hG

/-- `𝓕(ω*, Q) = 𝓕(ω, Q)` as sets of cells. -/
theorem fiber_rotate_inner (ω : MarkedInner) (Q : Lambda) :
    fiber cellSchur ω.rotate Q = fiber cellSchur ω Q := by
  ext F
  simp only [fiber, MarkedInner.rotate_rotate, Set.mem_ofPred_eq]
  exact exists_congr fun A => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => or_comm

/-- Every identification of the key preserves the fiber, read up to translation. -/
theorem keyStep_fiberClass_eq {a b : MarkedInner × Lambda} (h : KeyStep a b) :
    fiberClass cellSchur a.1 a.2 = fiberClass cellSchur b.1 b.2 := by
  cases h with
  | translate u ω Q => exact (fiberClass_cellSchur_translate_inner u ω Q).symm
  | rotate ω Q =>
    unfold fiberClass
    rw [fiber_rotate_inner]
  | gauge Q hE ha hb hv hla hlb => exact fiberClass_gauge hE ha hb hv Q

/-- **Equal keys give equal fibers.** -/
theorem fiberClass_eq_of_key_eq {χ χ' : Chart} (h : χ.key = χ'.key) :
    fiberClass cellSchur χ.ω (cellSchur χ.D) = fiberClass cellSchur χ'.ω (cellSchur χ'.D) := by
  have h' : Relation.EqvGen KeyStep (χ.ω, cellSchur χ.D) (χ'.ω, cellSchur χ'.D) :=
    Quot.eqvGen_exact h
  suffices H : ∀ a b : MarkedInner × Lambda, Relation.EqvGen KeyStep a b →
      fiberClass cellSchur a.1 a.2 = fiberClass cellSchur b.1 b.2 from H _ _ h'
  intro a b hab
  induction hab with
  | rel _ _ h => exact keyStep_fiberClass_eq h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **Equal keys place a diagram in the fiber**: if `χ` is a proper legal chart and `H` has a
proper legal chart `χ'` with the key of `χ`, then `H ∈ 𝓕(ω, s_D)`.  (Component-key criterion and
source-minimal domination of the gluing development, in the form `thm:fiber` consumes.) -/
theorem mem_markedFiber_of_key_eq {χ χ' : Chart} (h' : χ'.IsProperLegal) {H : Diagram}
    (hc : χ'.IsChartOf H) (hk : χ.key = χ'.key) : H ∈ markedFiber χ.ω (cellSchur χ.D) := by
  obtain ⟨t, rfl⟩ := hc
  rw [markedFiber_eq_fiberClass, fiberClass_eq_of_key_eq hk, ← markedFiber_eq_fiberClass]
  exact translate_parent_mem_markedFiber h' t

/-! ### Cited inputs, as statements -/

/-- Rooted-key invariance by topology (the area induction development): for every `n ≥ 1`, the
lower joint package `J(n-1)` implies rooted-key invariance at area `n`. -/
def RootedKeyByTopology : Prop :=
  ∀ n : ℕ, 1 ≤ n → LowerJointPackage n → KeyInvarianceAt n

/-- Restoration at area `n`: if one member of a connected Schur class of area `n` is rooted, every
member is rooted. -/
def RestoreAt (n : ℕ) : Prop :=
  ∀ F H : Diagram, IsConnectedSkew F → IsConnectedSkew H → F.card = n →
    cellSchur H = cellSchur F → HasProperChart F → HasProperChart H

/-- Existence at area `n`: a connected Schur class of area `n` containing two diagrams that are not
rotations of each other contains a rooted member. -/
def ExistsAt (n : ℕ) : Prop :=
  ∀ F H : Diagram, IsConnectedSkew F → IsConnectedSkew H → F.card = n →
    cellSchur H = cellSchur F → ¬ RotationMates F H →
      ∃ G : Diagram, connectedClass (cellSchur F) G ∧ HasProperChart G

/-- The chart construction of `prop:two-slots`, in the form `cor:two-slot-criterion` consumes: a
connected `B` of span `M p + w`, `p, M ≥ 2`, `w < p`, with at most two labeled residues varying
modulo `p`, has a proper legal chart of pitch `p`. -/
def TwoSlotsChartExists : Prop :=
  ∀ B : Diagram, IsConnectedSkew B → ∀ p M w : ℕ, 2 ≤ p → 2 ≤ M → w < p →
    span B = M * p + w → (Words.diagramVariesSet B p).card ≤ 2 →
      ∃ χ : Chart, IsProperLegalOfPitch χ p ∧ χ.IsChartOf B

/-- **`prop:two-slots`, the chart construction**, from the Words development
(`Words.two_slots_chart`). -/
theorem twoSlotsChartExists : TwoSlotsChartExists := by
  intro B hB p M w hp hM hw hN hV
  obtain ⟨χ, h1, h2, h3, -⟩ := Words.two_slots_chart hB hp hM hw hN hV
  exact ⟨χ, ⟨h1, h3⟩, h2⟩

/-! ### Consequences of `thm:pitch`: pitches, scores, restoration -/

/-- **Applying `thm:pitch` in both directions** (the paragraph after `thm:pitch`): all connected
Schur mates have the same set of proper pitches. -/
theorem properPitches_eq (hP : ThmPitch) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur H = cellSchur F) :
    properPitches F = properPitches H := by
  ext p
  constructor
  · rintro ⟨χ, h1, h2, h3⟩
    obtain ⟨-, χ', hχ', hc, -⟩ := hP F χ p ⟨h1, h3⟩ h2 H hH h
    exact ⟨χ', hχ'.1, hc, hχ'.2⟩
  · rintro ⟨χ, h1, h2, h3⟩
    obtain ⟨-, χ', hχ', hc, -⟩ := hP H χ p ⟨h1, h3⟩ h2 F hF h.symm
    exact ⟨χ', hχ'.1, hc, hχ'.2⟩

/-- A proper chart of one connected Schur mate gives one of the other. -/
theorem hasProperChart_of_mate (hP : ThmPitch) {F H : Diagram} (hH : IsConnectedSkew H)
    (h : cellSchur H = cellSchur F) (hr : HasProperChart F) : HasProperChart H := by
  obtain ⟨χ, h1, h2⟩ := hr
  obtain ⟨-, χ', hχ', hc, -⟩ := hP F χ _ (isProperLegalOfPitch_toNat h1) h2 H hH h
  exact ⟨χ', hχ'.1, hc⟩

/-- `thm:pitch` gives restoration at every area. -/
theorem restoreAt_of_thmPitch (hP : ThmPitch) (n : ℕ) : RestoreAt n :=
  fun _ _ _ hH _ h hr => hasProperChart_of_mate hP hH h hr

/-- For a pitch of `F` there is a chart of `F` with that pitch and the score
`(N mod p, p + N mod p)`. -/
theorem exists_chart_score_of_mem_properPitches {F : Diagram} {p : ℕ} (hp : p ∈ properPitches F) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧
      χ.score = SkewGluing.score (span F) p := by
  obtain ⟨χ, h1, h2, h3⟩ := hp
  exact ⟨χ, h1, h2, IsProperLegalOfPitch.score_eq ⟨h1, h3⟩ h2⟩

/-- **The minimum score and the minimizing pitch are common to the class**: source-minimal charts
of connected Schur mates have the same pitch and the same score. -/
theorem sourceMinimal_period_score_eq (hP : ThmPitch) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur H = cellSchur F) {χ χ' : Chart}
    (hχ : χ.IsSourceMinimal F) (hχ' : χ'.IsSourceMinimal H) :
    χ.period = χ'.period ∧ χ.score = χ'.score := by
  have hN : span F = span H := span_eq_of_cellSchur_eq hF hH h.symm
  have hpe := properPitches_eq hP hF hH h
  have hpp : IsProperLegalOfPitch χ χ.period.toNat := isProperLegalOfPitch_toNat hχ.1
  have hqq : IsProperLegalOfPitch χ' χ'.period.toNat := isProperLegalOfPitch_toNat hχ'.1
  generalize hp : χ.period.toNat = p at hpp
  generalize hq : χ'.period.toNat = q at hqq
  have hsp : χ.score = SkewGluing.score (span F) p := hpp.score_eq hχ.2.1
  have hsq : χ'.score = SkewGluing.score (span H) q := hqq.score_eq hχ'.2.1
  have hqF : q ∈ properPitches F := by rw [hpe]; exact ⟨χ', hχ'.1, hχ'.2.1, hqq.2⟩
  have hpH : p ∈ properPitches H := by rw [← hpe]; exact ⟨χ, hχ.1, hχ.2.1, hpp.2⟩
  obtain ⟨ψ, hψ1, hψ2, hψs⟩ := exists_chart_score_of_mem_properPitches hqF
  obtain ⟨ψ', hψ1', hψ2', hψs'⟩ := exists_chart_score_of_mem_properPitches hpH
  have h1 := hχ.2.2 ψ hψ1 hψ2
  have h2 := hχ'.2.2 ψ' hψ1' hψ2'
  rw [hsp, hψs] at h1
  rw [hsq, hψs', ← hN] at h2
  have he := le_antisymm h1 h2
  have hpq : p = q := by
    unfold SkewGluing.score at he
    rw [toLex_inj, Prod.mk.injEq] at he
    have h3 := he.2
    rw [he.1] at h3
    exact Nat.add_right_cancel h3
  subst hpq
  have hp0 : 0 < χ.period := hχ.1.2.2.2.period_pos
  have hq0 : 0 < χ'.period := hχ'.1.2.2.2.period_pos
  refine ⟨by omega, ?_⟩
  rw [hsp, hsq, hN]

/-- **The chart supplied on a mate is automatically source-minimal** (the remark after
conditional collective generation): if `χ` is a source-minimal chart of pitch `p` of `F` and `χ'` is a proper legal
pitch-`p` chart of a connected Schur mate `H`, then `χ'` is source-minimal at `H`. -/
theorem isSourceMinimalChart_of_pitch (hP : ThmPitch) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur H = cellSchur F) {χ χ' : Chart} {p : ℕ}
    (hχ : χ.IsSourceMinimal F) (hp : χ.period = p) (hχ' : IsProperLegalOfPitch χ' p)
    (hc : χ'.IsChartOf H) : χ'.IsSourceMinimal H := by
  have hN : span F = span H := span_eq_of_cellSchur_eq hF hH h.symm
  have hpe := properPitches_eq hP hF hH h
  have hsp : χ.score = SkewGluing.score (span F) p :=
    IsProperLegalOfPitch.score_eq ⟨hχ.1, hp⟩ hχ.2.1
  have hsq : χ'.score = SkewGluing.score (span H) p := hχ'.score_eq hc
  refine ⟨hχ'.1, hc, fun ψ hψ hψc => ?_⟩
  have hrr := isProperLegalOfPitch_toNat hψ
  have hrF : ψ.period.toNat ∈ properPitches F := by
    rw [hpe]; exact ⟨ψ, hψ, hψc, hrr.2⟩
  obtain ⟨ψ', h1, h2, h3⟩ := exists_chart_score_of_mem_properPitches hrF
  have h4 := hχ.2.2 ψ' h1 h2
  rw [hsp, h3] at h4
  rw [hsq, hrr.score_eq hψc, ← hN]
  exact h4

/-! ### `thm:fiber` from `thm:pitch` -/

/-- **`thm:fiber`, the inclusion, from `thm:pitch`.**  By `thm:pitch` the mate `H` is rooted; a
source-minimal chart there has, by rooted-key invariance at the area `n = |F|` under `J(n-1)`, the
key of `χ`; equal keys place `H` in `𝓕(ω, s_D)`. -/
theorem thmFiberContained_of_thmPitch (hP : ThmPitch) (hK : RootedKeyByTopology) :
    ThmFiberContained := by
  intro F χ hχ hJ H hH
  obtain ⟨hHc, hHs⟩ := hH
  obtain ⟨t, ht⟩ := hχ.2.1
  have hFc : IsConnectedSkew F := by
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hHr : HasProperChart H :=
    hasProperChart_of_mate hP hHc hHs ⟨χ, hχ.1, hχ.2.1⟩
  obtain ⟨χ', hχ'⟩ := Chart.exists_isSourceMinimal hHr
  have hcard : 1 ≤ F.card := Finset.card_pos.mpr hFc.2.1
  have hkey := hK F.card hcard hJ F H hFc hHc rfl hHs ⟨χ, hχ.1, hχ.2.1⟩ hHr χ χ' hχ hχ'
  exact mem_markedFiber_of_key_eq hχ'.1 hχ'.2.1 hkey

/-- The prescribed marked fiber is the entire connected Schur class of `F`, once the inclusion of
the class in the fiber is known: the reverse inclusion is the forward composition theorem. -/
theorem thmFiber_iff_contained : ThmFiber ↔ ThmFiberContained := by
  constructor
  · intro h F χ hχ hJ H hH
    rw [← h F χ hχ hJ]
    exact hH
  · intro h F χ hχ hJ
    ext H
    refine ⟨fun hH => h F χ hχ hJ H hH, fun hH => ?_⟩
    have hcl : connectedClass (cellSchur χ.parent) H :=
      markedFiber_subset_connectedClass hχ.1 hH
    obtain ⟨t, ht⟩ := hχ.2.1
    refine ⟨hcl.1, ?_⟩
    rw [hcl.2, ht, cellSchur_translate]

/-- Likewise for `thm:prime`. -/
theorem thmPrime_iff_contained : ThmPrime ↔ ThmPrimeContained := by
  constructor
  · intro h F χ p hp hχ hc H hH
    rw [← h F χ p hp hχ hc]
    exact hH
  · intro h F χ p hp hχ hc
    ext H
    refine ⟨fun hH => h F χ p hp hχ hc H hH, fun hH => ?_⟩
    have hcl : connectedClass (cellSchur χ.parent) H :=
      markedFiber_subset_connectedClass hχ.1 hH
    obtain ⟨t, ht⟩ := hc
    refine ⟨hcl.1, ?_⟩
    rw [hcl.2, ht, cellSchur_translate]

/-! ### `QUnrestricted` -/

/-- `QUnrestricted` restricted to the source-minimal charts whose pitch satisfies `P`. -/
def QUnrestrictedAtPitch (P : ℕ → Prop) : Prop :=
  ∀ (F : Diagram) (χ : Chart), χ.IsSourceMinimal F → P χ.period.toNat →
    ∀ H, connectedClass (cellSchur F) H → H ∈ markedFiber χ.ω (cellSchur χ.D)

/-- `QUnrestricted` is the case of every pitch. -/
theorem qUnrestricted_iff : QUnrestricted ↔ QUnrestrictedAtPitch fun _ => True :=
  ⟨fun h F χ hχ _ H hH => h F χ hχ H hH, fun h F χ hχ H hH => h F χ hχ trivial H hH⟩

/-- A positive answer to `QUnrestricted` gives `thm:fiber` (the inclusion) without the lower
joint package. -/
theorem thmFiberContained_of_qUnrestricted (h : QUnrestricted) : ThmFiberContained :=
  fun F χ hχ _ H hH => h F χ hχ H hH

/-- `thm:prime` answers `QUnrestricted` at prime pitch: a source-minimal chart is a proper legal
chart, so the inclusion of `thm:prime` gives the assertion for the primes. -/
theorem qUnrestrictedAtPitch_prime_of_thmPrime (hP : ThmPrimeContained) :
    QUnrestrictedAtPitch Nat.Prime := by
  intro F χ hχ hp H hH
  exact hP F χ _ hp (isProperLegalOfPitch_toNat hχ.1) hχ.2.1 H hH

/-! ### The area induction -/

/-- A connected diagram has a cell. -/
theorem card_pos_of_isConnectedSkew {F : Diagram} (hF : IsConnectedSkew F) : 0 < F.card :=
  Finset.card_pos.mpr hF.2.1

/-- Terminal rigidity at area exactly `n` from restoration and existence at area `n`. -/
theorem terminalRigidity_of_restore_exists {n : ℕ} (hR : RestoreAt n) (hE : ExistsAt n)
    {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G) (hn : F.card = n)
    (hs : cellSchur G = cellSchur F) (hno : ¬ HasProperChart F) : RotationMates F G := by
  by_contra hnm
  obtain ⟨H, hH, hHr⟩ := hE F G hF hG hn hs hnm
  have hcard : H.card = n := by
    rw [← hn]; exact card_eq_of_cellSchur_eq hF hH.1.1 hH.2
  exact hno (hR H F hH.1 hF hcard hH.2.symm hHr)

/-- **The area induction** for a uniform pitch-existence criterion.  If for every `n ≥ 1` the lower
joint package `J(n-1)` gives restoration and existence at area `n`, then the connected
composition-and-reversal classification holds.  The input is rooted-key invariance by topology. -/
theorem areaInduction (hK : RootedKeyByTopology)
    (hstep : ∀ n : ℕ, 1 ≤ n → LowerJointPackage n → RestoreAt n ∧ ExistsAt n) :
    ConnectedClassification := by
  have hJ : ∀ n, LowerJointPackage n := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun F G hF _ hc => absurd hc (by have := card_pos_of_isConnectedSkew hF; omega),
        fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine ⟨fun F G hF _ hc => absurd hc (by have := card_pos_of_isConnectedSkew hF; omega),
          fun m hm F H hF _ hc => absurd hc (by have := card_pos_of_isConnectedSkew hF; omega)⟩
      · obtain ⟨hR, hE⟩ := hstep n hn ih
        have hKn := hK n hn ih
        refine ⟨fun F G hF hG hc hs hno => ?_, fun m hm => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
          · exact ih.1 F G hF hG hc hs hno
          · exact terminalRigidity_of_restore_exists hR hE hF hG hc hs hno
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
          · exact ih.2 m hm
          · subst hm; exact hKn
  have hTRKI : TerminalRigidityAndKeyInvariance := by
    intro P
    refine ⟨fun F G hF hG hno => ?_, fun F H hF hH hFr hHr χ χ' hχ hχ' => ?_⟩
    · exact (hJ (F.card + 1)).1 F G hF.1 hG.1 (Nat.lt_succ_self _) (hG.2.trans hF.2.symm) hno
    · exact (hJ (F.card + 1)).2 F.card (Nat.lt_succ_self _) F H hF.1 hH.1 rfl
        (hH.2.trans hF.2.symm) hFr hHr χ χ' hχ hχ'
  exact connectedClassification_iff.mpr
    (((necessity_reduction olsonHarrisComposition gluing source_minimal_domination
      component_key).out 1 2).mpr hTRKI)

/-! ### `cor:two-slot-criterion` -/

/-- **`cor:two-slot-criterion`, the word condition gives the classification.**  By
`prop:two-slots` the word condition gives a proper legal chart of `F`, so every connected Schur
class with more than one rotation orbit has a rooted member; by `thm:pitch` every member of a
rooted class is rooted; these are the hypotheses of the area induction at every area. -/
theorem twoSlotCondition_to_classification (hP : ThmPitch) (hK : RootedKeyByTopology) :
    TwoSlotCondition → ConnectedClassification := by
  intro hT
  refine areaInduction hK fun n _ _ => ⟨restoreAt_of_thmPitch hP n, ?_⟩
  intro F H hF hH _ hs hnr
  obtain ⟨p, hp2, hpN, hcard⟩ := hT F hF ⟨H, hH, hs, hnr⟩
  have hM : 2 ≤ span F / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hspan : span F = span F / p * p + span F % p := by
    rw [Nat.mul_comm (span F / p) p]; exact (Nat.div_add_mod (span F) p).symm
  obtain ⟨χ, hχ, hc⟩ := twoSlotsChartExists F hF p (span F / p) (span F % p) hp2 hM
    (Nat.mod_lt _ (by omega)) hspan hcard
  exact ⟨F, ⟨hF, rfl⟩, χ, hχ.1, hc⟩

/-- **`cor:two-slot-criterion`, the classification gives the word condition.**  The classification
gives terminal rigidity (the necessity reduction of the gluing development), so `F` with a mate
outside its rotation orbit has a proper chart; its pitch lies in the range by the span law, and
`thm:pitch` (applied to `H = F`) leaves exactly two labeled residues varying. -/
theorem classification_to_twoSlotCondition (hP : ThmPitch) :
    ConnectedClassification → TwoSlotCondition := by
  intro hC F hF hmate
  obtain ⟨H, hH, hs, hnr⟩ := hmate
  have hTR := commonPresentations_to_terminalRigidity olsonHarrisComposition gluing component_key
    (connectedClassification_iff.mp hC) (cellSchur F)
  have hroot : HasProperChart F := by
    by_contra hno
    exact hnr (hTR.1 F H ⟨hF, rfl⟩ ⟨hH, hs⟩ hno)
  obtain ⟨χ, h1, h2⟩ := hroot
  have hpp := isProperLegalOfPitch_toNat h1
  obtain ⟨hN, -, hM, hp2, -⟩ := hpp.span_data h2
  refine ⟨χ.period.toNat, hp2, ?_, ?_⟩
  · have : 2 * χ.period.toNat ≤ span F := by
      rw [hN]
      calc 2 * χ.period.toNat ≤ span χ.D * χ.period.toNat := Nat.mul_le_mul_right _ hM
        _ ≤ _ := Nat.le_add_right _ _
    omega
  · exact (hP F χ _ hpp h2 F hF rfl).1.le

/-- **`cor:two-slot-criterion`**, from `thm:pitch`, rooted-key invariance by topology. -/
theorem corTwoSlotCriterion_of_inputs (hP : ThmPitch) (hK : RootedKeyByTopology) :
    CorTwoSlotCriterion :=
  ⟨classification_to_twoSlotCondition hP, twoSlotCondition_to_classification hP hK⟩

end SkewRestorationClock
