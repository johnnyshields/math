/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ClassSizeSymmetric
import SkewRestorationBash.Exit.ClassSizeCounting
import SkewRestorationBash.Statement

/-!
# The class size along an irreducible factorization (`rs:class-size`)

The corollary applies the restoration theorem at each rooted prefix of an irreducible
factorization.  Here the restoration theorem is the hypothesis `hRest`, an implication from its
lower-area package `J(m - 1)` to `SpecifiedMateRestorationAt m`; the lower-area hypothesis at each
prefix follows from `J(n - 1)` by monotonicity.  Everything else is proved: the class of a prefix is
the union of the images of the class of the previous prefix under the two composition maps
(`stage_class`), each map is injective, the images are disjoint for a nonsymmetric inner and equal
for a symmetric one, and the class of the chartless first factor is its rotation orbit by
terminal rigidity.

The classes are counted up to translation through their southwest-normalized members.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The connected Schur class of `Q`, read up to translation through its southwest-normalized
members. -/
def nclass (Q : Lambda) : Set Diagram :=
  {H | IsConnectedSkew H ∧ cellSchur H = Q ∧ sw H = 0}

/-- The inner of a mark is its own half-turn up to translation. -/
def InnerSymmetric (ω : MarkedInner) : Prop :=
  ∃ c : ℤ × ℤ, ∀ y, y ∈ ω.rotate.E ↔ y - c ∈ ω.E

/-- A diagram is its own half-turn up to translation. -/
def DiagramSymmetric (B : Diagram) : Prop := ∃ c : ℤ × ℤ, rotate B = translate c B

theorem normalize_eq_self {H : Diagram} (h : sw H = 0) : SkewGluing.normalize H = H := by
  unfold SkewGluing.normalize
  rw [h, neg_zero, translate_zero]

theorem exists_translate_of_normalize_eq {D D' : Diagram}
    (h : SkewGluing.normalize D = SkewGluing.normalize D') : ∃ u, D' = translate u D := by
  refine ⟨sw D' - sw D, ?_⟩
  have h1 : D' = translate (sw D') (SkewGluing.normalize D') := by
    unfold SkewGluing.normalize
    rw [translate_translate, add_neg_cancel, translate_zero]
  calc D' = translate (sw D') (SkewGluing.normalize D') := h1
    _ = translate (sw D') (SkewGluing.normalize D) := by rw [h]
    _ = translate (sw D' - sw D) D := by
      unfold SkewGluing.normalize
      rw [translate_translate]
      congr 1

theorem normalize_connected {D : Diagram} (h : IsConnectedSkew D) :
    IsConnectedSkew (SkewGluing.normalize D) := isConnectedSkew_translate _ h

theorem cellSchur_normalize (D : Diagram) : cellSchur (SkewGluing.normalize D) = cellSchur D :=
  cellSchur_translate _ _

/-- The two composition maps of a mark, on southwest-normalized outers, and whether its inner is
symmetric. -/
noncomputable def stepOf (ω : MarkedInner) : ClassStep Diagram :=
  { f := fun A => SkewGluing.normalize (ω.compose A)
    g := fun A => SkewGluing.normalize (ω.rotate.compose A)
    symmetric := @decide (InnerSymmetric ω) (Classical.propDecidable _) }

section Stage

variable {n : ℕ}

/-- **One stage of the factorization.**  Let `χ` be a source-minimal chart at its parent `P`, of
area at most `n`, and let `C` be the normalized class of `s_D`.  Then the stage is admissible on `C`
and the next class is the normalized class of `s_P`.  The restoration theorem at the area of `P`
is the hypothesis `hRest`. -/
theorem stage_class
    (hRest : ∀ m, 1 ≤ m → JointPackage (m - 1) → SpecifiedMateRestorationAt m)
    (hJ : JointPackage (n - 1)) (χ : Chart) (hχ : χ.IsSourceMinimal χ.parent)
    (hn : χ.parent.card ≤ n) (C : Finset Diagram)
    (hC : (C : Set Diagram) = nclass (cellSchur χ.D)) :
    (stepOf χ.ω).Admissible C ∧
      (((stepOf χ.ω).next C : Finset Diagram) : Set Diagram) = nclass (cellSchur χ.parent) := by
  classical
  have hp : χ.IsProperLegal := hχ.1
  have hD : IsConnectedSkew χ.D := hp.1
  have hω : χ.ω.IsLegal := hp.2.2.2
  have hω' : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hP : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hf : 2 ≤ χ.ω.period := by
    have h1 := hp.two_le_period
    have h3 : χ.period = χ.ω.period := rfl
    omega
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨s', t', hph'⟩ := hω'.exists_hasPhases
  have hmem : ∀ {A}, A ∈ C ↔ (IsConnectedSkew A ∧ cellSchur A = cellSchur χ.D ∧ sw A = 0) := by
    intro A
    have := congrArg (fun S : Set Diagram => A ∈ S) hC
    simpa [nclass] using this
  have hCne : ∀ A ∈ C, A.Nonempty := fun A hA => ((hmem.mp hA).1).2.1
  -- injectivity of both composition maps on `C`
  have hinj : ∀ (ω : MarkedInner) (hω : ω.IsLegal) (hf : 2 ≤ ω.period) {s t : ℤ}
      (hph : ω.HasPhases s t),
      Set.InjOn (fun A => SkewGluing.normalize (ω.compose A)) (C : Set Diagram) := by
    intro ω hω hf s t hph A hA A' hA' h
    have hA1 := hmem.mp hA
    have hA2 := hmem.mp hA'
    obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq h
    obtain ⟨w, hw⟩ := MarkedInner.IsLegal.injective_compose hω hA1.1 hA2.1 hu
    have hsw := sw_translate (hA1.1.2.1) w
    rw [← hw, hA1.2.2, hA2.2.2] at hsw
    have hw0 : w = 0 := by simpa using hsw.symm
    rw [hw, hw0, SkewGluing.translate_zero]
  have hinjR := hinj χ.ω.rotate hω' (by rw [MarkedInner.period_rotate]; exact hf) hph'
  have hrest : ∀ H, IsConnectedSkew H → cellSchur χ.parent = cellSchur H →
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
    intro H hH hs
    have hpos : 1 ≤ χ.parent.card := Finset.card_pos.mpr hP.2.1
    have hm := hRest χ.parent.card hpos (JointPackage.mono (by omega) hJ)
    exact (hm χ.parent H χ hχ hH hs rfl).2
  have hcls : (((stepOf χ.ω).next C : Finset Diagram) : Set Diagram) =
      nclass (cellSchur χ.parent) := by
    ext H
    simp only [ClassStep.next, stepOf, Finset.coe_union, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe, nclass]
    constructor
    · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
      · obtain ⟨hA1, hA2, hA3⟩ := hmem.mp hA
        have hc := hω.isConnectedSkew_compose hA1
        refine ⟨normalize_connected hc, ?_, MarkedInner.sw_normalize_eq hc⟩
        rw [cellSchur_normalize]
        exact cellSchur_compose_eq hω hA1 hD hA2
      · obtain ⟨hA1, hA2, hA3⟩ := hmem.mp hA
        have hc := hω'.isConnectedSkew_compose hA1
        refine ⟨normalize_connected hc, ?_, MarkedInner.sw_normalize_eq hc⟩
        rw [cellSchur_normalize]
        exact (cellSchur_compose_eq_rotate_compose hω hD hA1 hA2.symm).symm
    · rintro ⟨hH1, hH2, hH3⟩
      have hf1 := hrest H hH1 hH2.symm
      rw [fiberClass_cellSchur_eq_normalized] at hf1
      obtain ⟨A, hA1, hAc, hA2, hA3, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := hf1
      · left
        refine ⟨A, hmem.mpr ⟨hA1, hA2, hA3⟩, ?_⟩
        have hne := (hω.isConnectedSkew_compose hA1).2.1
        calc SkewGluing.normalize (χ.ω.compose A)
            = SkewGluing.normalize (translate u (χ.ω.compose A)) :=
              (SkewGluing.normalize_translate hne u).symm
          _ = SkewGluing.normalize H := by rw [← hu]
          _ = H := normalize_eq_self hH3
      · right
        refine ⟨A, hmem.mpr ⟨hA1, hA2, hA3⟩, ?_⟩
        have hne := (hω'.isConnectedSkew_compose hA1).2.1
        calc SkewGluing.normalize (χ.ω.rotate.compose A)
            = SkewGluing.normalize (translate u (χ.ω.rotate.compose A)) :=
              (SkewGluing.normalize_translate hne u).symm
          _ = SkewGluing.normalize H := by rw [← hu]
          _ = H := normalize_eq_self hH3
  refine ⟨?_, hcls⟩
  have hsymm : (stepOf χ.ω).symmetric = true ↔ InnerSymmetric χ.ω := by
    simp [stepOf]
  refine ⟨hinj χ.ω hω hf hph, hinjR, ?_⟩
  by_cases hs : InnerSymmetric χ.ω
  · simp only [hsymm.mpr hs, ↓reduceIte]
    intro A hA
    obtain ⟨c, hc⟩ := composeMapsCoincide_of_symmetric hω hs (↑C : Set Diagram) A hA
    have hne := ((hmem.mp hA).1).2.1
    change SkewGluing.normalize (χ.ω.compose A) = SkewGluing.normalize (χ.ω.rotate.compose A)
    rw [hc, SkewGluing.normalize_translate (hω.isConnectedSkew_compose (hmem.mp hA).1).2.1]
  · simp only [show (stepOf χ.ω).symmetric ≠ true from fun h => hs (hsymm.mp h)]
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨A', hA', hA'e⟩ := Finset.mem_image.mp hy'
    change SkewGluing.normalize (χ.ω.rotate.compose A') =
      SkewGluing.normalize (χ.ω.compose A) at hA'e
    obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq hA'e
    exact composeImagesDisjoint_of_inner_ne hω hs A (hmem.mp hA).1 A' (hmem.mp hA').1 u hu

end Stage

section Chain

variable {n : ℕ}

/-- A chain of source-minimal charts: each chart `χ` presents its parent with the previous parent
as its outer, and is source-minimal at that parent.  The list is read from the innermost chart. -/
def ChainOK : Diagram → List Chart → Prop
  | _, [] => True
  | P, χ :: l => χ.D = P ∧ χ.IsSourceMinimal χ.parent ∧ ChainOK χ.parent l

/-- The diagram presented by the last chart of the chain. -/
def chainEnd : Diagram → List Chart → Diagram
  | P, [] => P
  | _, χ :: l => chainEnd χ.parent l

/-- The class steps of the charts of a chain. -/
noncomputable def chainSteps (cs : List Chart) : List (ClassStep Diagram) :=
  cs.map fun χ => stepOf χ.ω

theorem chain_card_le : ∀ (cs : List Chart) (P : Diagram), ChainOK P cs →
    P.card ≤ (chainEnd P cs).card ∧ (cs ≠ [] → P.card < (chainEnd P cs).card)
  | [], P, _ => ⟨le_rfl, fun h => absurd rfl h⟩
  | χ :: l, P, ⟨hD, hχ, hl⟩ => by
    obtain ⟨hle, -⟩ := chain_card_le l χ.parent hl
    have hlt : χ.D.card < χ.parent.card :=
      hχ.1.outer_card_lt_of_chartOf ⟨0, (SkewGluing.translate_zero).symm⟩
    subst hD
    refine ⟨?_, fun _ => ?_⟩
    · change χ.D.card ≤ (chainEnd χ.parent l).card
      omega
    · change χ.D.card < (chainEnd χ.parent l).card
      omega

theorem classAlong_chain
    (hRest : ∀ m, 1 ≤ m → JointPackage (m - 1) → SpecifiedMateRestorationAt m)
    (hJ : JointPackage (n - 1)) :
    ∀ (cs : List Chart) (P : Diagram) (C : Finset Diagram), ChainOK P cs →
      (chainEnd P cs).card ≤ n → (C : Set Diagram) = nclass (cellSchur P) →
      AllAdmissible (chainSteps cs) C ∧
        ((classAlong (chainSteps cs) C : Finset Diagram) : Set Diagram) =
          nclass (cellSchur (chainEnd P cs))
  | [], P, C, _, _, hC => ⟨trivial, hC⟩
  | χ :: l, P, C, ⟨hD, hχ, hl⟩, hn, hC => by
    subst hD
    have hle := (chain_card_le l χ.parent hl).1
    obtain ⟨hadm, hcls⟩ := stage_class hRest hJ χ hχ (by simp only [chainEnd] at hn; omega) C hC
    obtain ⟨h1, h2⟩ := classAlong_chain hRest hJ l χ.parent _ hl (by simpa [chainEnd] using hn) hcls
    exact ⟨⟨hadm, h1⟩, h2⟩

/-- **The class of a chartless diagram below the area bound is its rotation orbit**, by terminal
rigidity: the normalized members are those of `B` and of its half-turn. -/
theorem nclass_chartless {n : ℕ} (hJ : JointPackage (n - 1)) {B : Diagram}
    (hB : IsConnectedSkew B) (hBno : ¬ HasProperChart B) (hBn : B.card ≤ n - 1) :
    ((({SkewGluing.normalize B, SkewGluing.normalize (rotate B)} : Finset Diagram)) :
        Set Diagram) = nclass (cellSchur B) := by
  classical
  ext H
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    nclass]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨normalize_connected hB, cellSchur_normalize B, MarkedInner.sw_normalize_eq hB⟩
    · have hr := isConnectedSkew_rotate hB
      exact ⟨normalize_connected hr, (cellSchur_normalize _).trans (cellSchur_rotate B),
        MarkedInner.sw_normalize_eq hr⟩
  · rintro ⟨hH1, hH2, hH3⟩
    have hrm := hJ.1 B H hB hH1 hH2.symm hBn hBno
    rcases hrm with ⟨u, hu⟩ | ⟨u, hu⟩
    · left
      rw [← normalize_eq_self hH3, hu, SkewGluing.normalize_translate hB.2.1]
    · right
      rw [← normalize_eq_self hH3, hu,
        SkewGluing.normalize_translate (isConnectedSkew_rotate hB).2.1]

theorem normalize_rotate_eq_iff {B : Diagram} (hB : B.Nonempty) :
    SkewGluing.normalize (rotate B) = SkewGluing.normalize B ↔ DiagramSymmetric B := by
  constructor
  · intro h
    exact exists_translate_of_normalize_eq h.symm
  · rintro ⟨c, hc⟩
    rw [hc, SkewGluing.normalize_translate hB]

open Classical in
/-- **`|[F]| = 2^r` (`rs:class-size`), from the restoration theorem.**  Assume the restoration
theorem as the implication `hRest` from its lower-area package, assume `J(n - 1)`, and let `F` be
the last parent of a chain of source-minimal charts over a chartless diagram `B`, of area at most
`n`.  The connected Schur class of `F`, read through its southwest-normalized members, is finite of
size `2 ^ r`, where `r` counts the nonsymmetric factors: the chartless first factor `B` if it is not
its own half-turn up to translation, and each inner of the chain that is not its own half-turn. -/
theorem class_size_of_restoration
    (hRest : ∀ m, 1 ≤ m → JointPackage (m - 1) → SpecifiedMateRestorationAt m)
    (hJ : JointPackage (n - 1)) {B : Diagram} (hB : IsConnectedSkew B) (hBno : ¬ HasProperChart B)
    {cs : List Chart} (hne : cs ≠ []) (hch : ChainOK B cs) (hn : (chainEnd B cs).card ≤ n) :
    (nclass (cellSchur (chainEnd B cs))).Finite ∧
      (nclass (cellSchur (chainEnd B cs))).ncard =
        2 ^ ((if DiagramSymmetric B then 0 else 1) +
          (cs.filter fun χ =>
            !(@decide (InnerSymmetric χ.ω) (Classical.propDecidable _))).length) := by
  classical
  have hlt := ((chain_card_le cs B hch).2 hne)
  have hC0 := nclass_chartless hJ hB hBno (by omega)
  obtain ⟨hadm, hcls⟩ := classAlong_chain hRest hJ cs B _ hch hn hC0
  have hcard := card_class_size (chainSteps cs) (SkewGluing.normalize B)
    (SkewGluing.normalize (rotate B)) hadm
  have hfin : (nclass (cellSchur (chainEnd B cs))).Finite := by
    rw [← hcls]; exact Finset.finite_toSet _
  refine ⟨hfin, ?_⟩
  rw [← hcls, Set.ncard_coe_finset, hcard]
  congr 1
  congr 1
  · by_cases h : DiagramSymmetric B
    · simp only [(normalize_rotate_eq_iff hB.2.1).mpr h, h, ↓reduceIte]
    · simp only [show ¬ SkewGluing.normalize (rotate B) = SkewGluing.normalize B from
        fun h' => h ((normalize_rotate_eq_iff hB.2.1).mp h'), h, ↓reduceIte]
  · unfold chainSteps stepOf
    rw [List.filter_map]
    simp [Function.comp_def]

end Chain

end SkewRestorationBash
