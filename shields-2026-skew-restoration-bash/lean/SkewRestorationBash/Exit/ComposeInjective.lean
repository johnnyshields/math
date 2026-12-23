/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsLive
import SkewRestorationBash.Exit.ComposeWindow

/-!
# Composition with a fixed marked inner is injective up to translation (`rs:class-size`)

The decoder of the gluing library recovers the outer of a composite from its closed words.  For a
composite the decoder's hypothesis on the nonvariable slots is `IsLegal.compose_native`, so the
uniqueness clause of the decoder is injectivity of `A ↦ ω.compose A` up to translation.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **Injectivity of the fixed-mark composition.**  If two connected outers have composites
equal up to translation, they are equal up to translation. -/
theorem compose_injective_up_to_translation {ω : MarkedInner} (hω : ω.IsLegal)
    (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) {A A' : Diagram}
    (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A') {u : ℤ × ℤ}
    (h : ω.compose A' = translate u (ω.compose A)) : ∃ w, A' = translate w A := by
  have hF := hω.isConnectedSkew_compose hA
  obtain ⟨A₀, hA₀, hsp, ⟨u₀, hu₀⟩, huniq, -⟩ := MarkedInner.decoder hω hf hph hF
    (m := span A) (by have := span_pos hA; omega) (MarkedInner.span_compose_Z hω hA)
    (fun k hk0 hkN => hω.compose_native hph hf hA k hk0 hkN)
  obtain ⟨w₁, hw₁⟩ := huniq A hA 0 (by rw [SkewGluing.translate_zero])
  obtain ⟨w₂, hw₂⟩ := huniq A' hA' (-u) (by
    rw [h, SkewGluing.translate_translate]; simp [SkewGluing.translate_zero])
  refine ⟨w₂ - w₁, ?_⟩
  rw [hw₂, hw₁, SkewGluing.translate_translate]
  simp

/-- The statement of disjointness in `rs:class-size`: "If \(E\ne E^*\) up to translation, the
images are disjoint: their charts have the same period, and the two extreme windows recover the
underlying inner in its given orientation."  The two marks are `ω` and its half-turn `ω'`; `C` is
the class of the previous prefix. -/
def ComposeImagesDisjoint (ω ω' : MarkedInner) (C : Set Diagram) : Prop :=
  ∀ A ∈ C, ∀ A' ∈ C, ∀ u : ℤ × ℤ, ω.compose A ≠ translate u (ω'.compose A')

/-- The statement of symmetry in `rs:class-size`: "If \(E=E^*\) up to translation ... the two
composition maps coincide for a symmetric \(E\)." -/
def ComposeMapsCoincide (ω ω' : MarkedInner) (C : Set Diagram) : Prop :=
  ∀ A ∈ C, ∃ u : ℤ × ℤ, ω'.compose A = translate u (ω.compose A)

/-- **Disjointness of the two images (`rs:class-size`).**  If the inner of a legal mark is not a
translate of the inner of its half-turn, the composites with `ω` and with `ω.rotate`, over any two
connected outers, are never equal up to translation.  The two extreme windows of a composite
(`compose_low_window_iff`, `compose_high_window_iff`) recover the inner. -/
theorem composeImagesDisjoint_of_inner_ne {ω : MarkedInner} (hω : ω.IsLegal)
    (hne : ¬ ∃ c : ℤ × ℤ, ∀ y, y ∈ ω.rotate.E ↔ y - c ∈ ω.E) :
    ComposeImagesDisjoint ω ω.rotate {A | IsConnectedSkew A} := by
  intro A hA A' hA' u h
  apply hne
  have hP : ∀ x, x ∈ ω.compose A ↔ x - u ∈ ω.rotate.compose A' := by
    intro x
    rw [h, mem_translate]
  have hE := hω.1.1
  have hspan : SkewGluing.ne ω.rotate.E - SkewGluing.sw ω.rotate.E =
      SkewGluing.ne ω.E - SkewGluing.sw ω.E := by
    change SkewGluing.ne (SkewGluing.rotate ω.E) - SkewGluing.sw (SkewGluing.rotate ω.E) = _
    rw [SkewGluing.ne_rotate hE, SkewGluing.sw_rotate hE]
    abel
  exact inner_eq_of_compose_eq hω (MarkedInner.isLegal_rotate hω) rfl (MarkedInner.width_rotate ω)
    hA hA' hP hspan

end SkewRestorationBash
