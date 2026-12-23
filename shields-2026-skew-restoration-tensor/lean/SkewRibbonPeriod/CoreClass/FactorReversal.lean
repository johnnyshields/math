-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CoreClass/FactorReversal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CoreClass/FactorReversal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CoreClass/FactorReversal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.LowerFull
import SkewGluing.NecessityReduction.Reduction

/-!
# Factor-reversal exhaustion below the current area

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:lower-full`).

The clause is stated for complete source-minimal towers: under `JointBelow n`, every complete
source-minimal tower whose value has area less than `n` has reversal family equal to the full
connected Schur class of its value.  The induction runs over the actual outer prefixes of the
tower, whose areas are at most that of the value (`card_le_card_compose`), so `JointBelow n`
applies at every stage; at a chartless first factor terminal rigidity is read off rootedness
transfer and root existence, and at a stage the fiber identity and forward composition and reversal
close the step.

**Differs from the paper's route.**  The area of an outer prefix is bounded by the area of the
composition (nonstrictly, by injectivity of the copy origins) rather than shown strictly smaller;
this suffices for `JointBelow n` to apply at every stage.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The copy origin is injective on a diagram when the period is positive. -/
theorem origin_injOn (ω : MarkedInner) (hp : 0 < ω.period) (D : Diagram) :
    Set.InjOn (ω.origin D) (D : Set (ℤ × ℤ)) := by
  intro d _ d' _ h
  have hcv : content ω.v = ω.period := rfl
  have key : ∀ (k : ℤ) (x : ℤ × ℤ), content (k • ω.v + x) = k * ω.period + content x := by
    intro k x
    have hv : ω.v.2 - ω.v.1 = ω.period := hcv
    simp only [content, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← hv]; ring
  have ce : ∀ k : ℤ, content (k • eCell) = 0 := fun k => by simp [content, eCell]
  have hcont : ∀ (k : ℤ) (a : ℤ), content (k • ω.v + a • eCell) = k * ω.period := by
    intro k a
    rw [key, ce]; ring
  have hcont' : ∀ (k : ℤ) (a : ℤ), content (k • ω.v - a • eCell) = k * ω.period := by
    intro k a
    rw [sub_eq_add_neg, ← neg_smul, hcont]
  unfold MarkedInner.origin at h
  have eqc : ∀ {k k' : ℤ}, k * ω.period = k' * ω.period → k = k' := fun {k k'} e =>
    mul_right_cancel₀ hp.ne' e
  have eqs : ∀ {a a' : ℤ}, a • eCell = a' • eCell → a = a' := by
    intro a a' e
    have := congrArg Prod.fst e
    simpa [eCell] using this
  have hij : ∀ x : ℤ × ℤ, x = (x.1, x.1 + content x) := fun x => by
    simp [content]
  have fin : ∀ d d' : ℤ × ℤ, content d = content d' → d.1 = d'.1 → d = d' := by
    intro d d' h1 h2
    ext
    · exact h2
    · simp only [content] at h1; omega
  split at h
  · have h1 := congrArg content h
    rw [hcont, hcont] at h1
    have hc := eqc h1
    rw [hc] at h
    have h2 := add_left_cancel h
    exact fin d d' hc (eqs h2)
  · have h1 := congrArg content h
    rw [hcont', hcont'] at h1
    have hc := eqc h1
    rw [hc] at h
    have h2 := sub_right_injective h
    exact fin d d' hc (neg_injective (by simpa using eqs (by simpa using h2)) )
  · have h1 := congrArg content h
    rw [hcont, hcont] at h1
    have hc := eqc h1
    rw [hc] at h
    have h2 := add_left_cancel h
    have h3 := eqs h2
    have : diagLo D (content d) = diagLo D (content d') := by rw [hc]
    exact fin d d' hc (by omega)
  · have h1 := congrArg content h
    rw [hcont', hcont'] at h1
    have hc := eqc h1
    rw [hc] at h
    have h2 := sub_right_injective h
    have h3 := eqs h2
    have : diagHi D (content d) = diagHi D (content d') := by rw [hc]
    exact fin d d' hc (by omega)

/-- A composition has at least as many cells as its outer factor. -/
theorem card_le_card_compose {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : D.Nonempty) : D.card ≤ (ω.compose D).card := by
  obtain ⟨f, hf⟩ : ω.E.Nonempty := hω.1.1.2.1
  have hp : 0 < ω.period := hω.period_pos
  have hinj := origin_injOn ω hp D
  calc D.card = (D.image fun d => ω.origin D d + f).card := by
        rw [Finset.card_image_of_injOn]
        intro a ha b hb h
        exact hinj ha hb (add_right_cancel h)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
        rw [MarkedInner.mem_compose hD]
        exact Or.inl ⟨d, hd, Finset.mem_image.2 ⟨f, hf, add_comm _ _⟩⟩


/-- Rootedness transfer and root existence give terminal rigidity at a class. -/
theorem terminalRigidity_of_jointAt {P : Lambda} (h : JointAt P) : TerminalRigidity P := by
  obtain ⟨hT, hE, -⟩ := h
  intro F G hF hG hnr
  by_contra hnot
  obtain ⟨F', hF', hFr⟩ := hE ⟨F, G, hF, hG, hnot⟩
  exact hnr (hT ⟨F', hF', hFr⟩ F hF)

/-- **`lem:lower-full`, factor-reversal exhaustion.**  Under `JointBelow n`, every complete
source-minimal tower whose value has area less than `n` has reversal family equal to the full
connected Schur class of its value. -/
theorem towers_exhaust_below {n : ℕ} (hJ : JointBelow n) :
    ∀ π : Presentation, π.IsCompleteTower → π.value.card < n →
      π.reversalFamily = {G | connectedClass (cellSchur π.value) G} := by
  intro π hπ
  induction hπ with
  | @first F₀ hF₀ hnr =>
    intro hn
    have hJ0 := jointAt_of_below hJ hF₀ hn
    ext G
    constructor
    · rintro ⟨π', hcor, t, rfl⟩
      cases π' with
      | first F' =>
        have hF' : IsConnectedSkew F' := Presentation.Corresponds.isLegal hcor hF₀
        exact ⟨isConnectedSkew_translate t hF', by
          rw [cellSchur_translate]; exact hcor.cellSchur_eq⟩
      | step _ _ => exact hcor.elim
    · intro hG
      exact ⟨.first G, terminalRigidity_of_jointAt hJ0 F₀ G ⟨hF₀, rfl⟩ hG hnr, 0,
        (translate_zero).symm⟩
  | @step π ω hπ hsm ih =>
    intro hn
    have hl : π.IsLegal := hπ.isLegal
    obtain ⟨hD, hc, hE, hω⟩ := hsm.1
    have hFc : IsConnectedSkew (ω.compose π.value) := hω.isConnectedSkew_compose hD
    have hle : π.value.card ≤ (ω.compose π.value).card := card_le_card_compose hω hD.2.1
    have ih := ih (lt_of_le_of_lt hle hn)
    have hclass : TerminalRigidity (cellSchur (ω.compose π.value)) ∧
        RootedKeyInvariance (cellSchur (ω.compose π.value)) :=
      ⟨terminalRigidity_of_jointAt (jointAt_of_below hJ hFc hn),
        (jointAt_of_below hJ hFc hn).2.2⟩
    ext G
    constructor
    · rintro ⟨π', hcor, t, rfl⟩
      cases π' with
      | first _ => exact hcor.elim
      | step π'' ω' =>
        obtain ⟨hπ'', hω'⟩ := hcor
        have hA : π''.value ∈ π.reversalFamily := ⟨π'', hπ'', 0, (translate_zero).symm⟩
        rw [ih] at hA
        have hcard : π''.value.card = π.value.card :=
          card_eq_of_cellSchur_eq hD hA.1.1 hA.2
        have hc2 : 2 ≤ π''.value.card := by
          have : 2 ≤ π.value.card := hc
          omega
        change connectedClass (cellSchur (ω.compose π.value)) (translate t (ω'.compose π''.value))
        rcases hω' with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · have hmem : translate t ((ω.translateBy s).compose π''.value) ∈
              fiberClass cellSchur ω (cellSchur π.value) :=
            ⟨ω.compose π''.value, ⟨π''.value, hA.1, hc2, hA.2, Or.inl rfl⟩, t + s, by
              change translate t ((ω.translate s).compose π''.value) = _
              rw [MarkedInner.compose_translate, translate_translate]⟩
          exact olsonHarrisComposition.fiberClass_subset_connectedClass hsm.1 _ hmem
        · have hmem : translate t ((ω.rotate.translateBy s).compose π''.value) ∈
              fiberClass cellSchur ω (cellSchur π.value) :=
            ⟨ω.rotate.compose π''.value, ⟨π''.value, hA.1, hc2, hA.2, Or.inr rfl⟩, t + s, by
              change translate t ((ω.rotate.translate s).compose π''.value) = _
              rw [MarkedInner.compose_translate, translate_translate]⟩
          exact olsonHarrisComposition.fiberClass_subset_connectedClass hsm.1 _ hmem
    · intro hG
      have hmem := connectedClass_subset_fiberClass gluing component_key source_minimal_domination
        hclass (F := ω.compose π.value) ⟨hFc, rfl⟩ hsm hG
      obtain ⟨F', ⟨A, hA, -, hAs, hF'⟩, t, rfl⟩ := hmem
      have hAm : A ∈ π.reversalFamily := by
        rw [ih]; exact ⟨hA, hAs⟩
      obtain ⟨π'', hπ'', u, rfl⟩ := hAm
      have hl'' : π''.IsLegal := hπ''.isLegal hl
      have hne : π''.value.Nonempty := (Presentation.isConnectedSkew_value hl'').2.1
      rcases hF' with rfl | rfl
      · refine ⟨.step π'' ω, ⟨hπ'', Or.inl (MarkedInner.EquivTranslate.refl ω)⟩,
          t + ω.outerShift u, ?_⟩
        change translate t (ω.compose (translate u π''.value)) =
          translate (t + ω.outerShift u) (ω.compose π''.value)
        rw [MarkedInner.compose_translate_outer u hne, translate_translate]
      · refine ⟨.step π'' ω.rotate, ⟨hπ'', Or.inr (MarkedInner.EquivTranslate.refl _)⟩,
          t + ω.rotate.outerShift u, ?_⟩
        change translate t (ω.rotate.compose (translate u π''.value)) =
          translate (t + ω.rotate.outerShift u) (ω.rotate.compose π''.value)
        rw [MarkedInner.compose_translate_outer u hne, translate_translate]


/-- **`lem:lower-full`, complete statement.**  Under `JointBelow n`, a connected diagram `G` of
area less than `n` satisfies the full-fiber dichotomy, and every complete source-minimal tower
with value of area less than `n` exhausts its connected Schur class by its reversal family. -/
theorem lower_full_with_exhaustion {n : ℕ} (hJ : JointBelow n) {G : Diagram}
    (hG : IsConnectedSkew G) (hn : G.card < n) :
    ((¬ HasProperChart G ∧ ∀ H, connectedClass (cellSchur G) H → RotationMates G H) ∨
      (HasProperChart G ∧ ∀ χ : Chart, χ.IsSourceMinimal G → ∀ H,
        connectedClass (cellSchur G) H ↔ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D))) ∧
    ∀ π : Presentation, π.IsCompleteTower → π.value.card < n →
      π.reversalFamily = {H | connectedClass (cellSchur π.value) H} :=
  ⟨lower_full hJ hG hn, towers_exhaust_below hJ⟩

end SkewRibbonPeriod
