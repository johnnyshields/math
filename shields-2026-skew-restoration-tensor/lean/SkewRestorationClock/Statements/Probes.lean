/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/Probes.lean (statement of the probe reductions)
import SkewRestorationClock.Statements.FixedMark
import SkewRestorationClock.Statements.Headline

/-!
# Smaller comparisons with both charts given

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`), with the induction that `lem:fixed-mark` and `lem:probes`
feed (`sec:domino`, `thm:prime`; `sec:shifts`).

* `ChartedPair`: two proper legal charts of one pitch with Schur-equal parents.
* `InnerSettled`: the inner comparison is settled, `K` is a translate of `E` or of `E*`.
* `LemProbes`: the statement of `lem:probes`.  Unless the inner comparison is settled or both
  outers are dominoes, a charted pair of strictly smaller area has the same respective marked
  inners up to whole rotation, and is source-minimal when the source is.
* `Reduces`: a reduction of a charted pair by probes, ending at settled pairs or at dominoes that
  pass a given test.
* `settled_of_reduces`: a reduction whose domino comparisons pass settles the inner comparison
  (the formal part of conditional collective generation); `settled_of_probes`: the area induction from
  `lem:probes` and a domino base.
* `thmCollective_of_dominoPass`, `thmPrimeContained_of_probes`: the fiber statements from the
  settled inner comparison and `lem:fixed-mark`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-! ### Diagrams up to translation and half-turn -/

/-- `B` is a translate of `A` or of its half-turn. -/
def DiagramRel (A B : Diagram) : Prop :=
  ∃ t, B = translate t A ∨ B = translate t (rotate A)

theorem DiagramRel.refl (A : Diagram) : DiagramRel A A :=
  ⟨0, Or.inl (translate_zero).symm⟩

theorem DiagramRel.symm {A B : Diagram} (h : DiagramRel A B) : DiagramRel B A := by
  obtain ⟨s, rfl | rfl⟩ := h
  · refine ⟨-s, Or.inl ?_⟩
    rw [translate_translate, neg_add_cancel, translate_zero]
  · refine ⟨s, Or.inr ?_⟩
    rw [rotate_translate_eq, SkewGluing.rotate_rotate, translate_translate, add_neg_cancel,
      translate_zero]

theorem DiagramRel.trans {A B C : Diagram} (h : DiagramRel A B) (h' : DiagramRel B C) :
    DiagramRel A C := by
  obtain ⟨s, rfl | rfl⟩ := h <;> obtain ⟨t, rfl | rfl⟩ := h'
  · exact ⟨t + s, Or.inl (SkewGluing.translate_translate _ _)⟩
  · refine ⟨t + -s, Or.inr ?_⟩
    rw [rotate_translate_eq, SkewGluing.translate_translate]
  · exact ⟨t + s, Or.inr (SkewGluing.translate_translate _ _)⟩
  · refine ⟨t + -s, Or.inl ?_⟩
    rw [rotate_translate_eq, SkewGluing.rotate_rotate, SkewGluing.translate_translate]

/-! ### Charted pairs and `lem:probes` -/

/-- A charted pair at pitch `p`: two proper legal charts of pitch `p` with Schur-equal parents. -/
def ChartedPair (p : ℕ) (χ χ' : Chart) : Prop :=
  IsProperLegalOfPitch χ p ∧ IsProperLegalOfPitch χ' p ∧ cellSchur χ'.parent = cellSchur χ.parent

/-- The inner comparison is settled: the inner of `χ'` is a translate of the inner of `χ` or of its
half-turn. -/
def InnerSettled (χ χ' : Chart) : Prop := DiagramRel χ.ω.E χ'.ω.E

/-- The marked inners agree up to whole rotation: `ω'` is a translate of `ω` or of `ω*`. -/
def InnerEquiv (ω ω' : MarkedInner) : Prop :=
  ω.EquivTranslate ω' ∨ ω.rotate.EquivTranslate ω'

/-- An outer is a domino: a connected diagram of two cells. -/
def IsDominoOuter (D : Diagram) : Prop := IsConnectedSkew D ∧ D.card = 2

/-- `ψ, ψ'` is a probe of the charted pair `χ, χ'` at pitch `p`: a charted pair of strictly
smaller area whose marked inners are those of `χ`, `χ'` up to whole rotation. -/
def ProbeOf (p : ℕ) (χ χ' ψ ψ' : Chart) : Prop :=
  ChartedPair p ψ ψ' ∧ ψ.parent.card < χ.parent.card ∧ InnerEquiv χ.ω ψ.ω ∧
    InnerEquiv χ'.ω ψ'.ω

/-- **`lem:probes`.**  Unless the inner comparison is settled or both outers are dominoes, a charted
pair of strictly smaller occupied area at the same pitch has the same respective marked inners up to
whole rotation.  If the source chart is source-minimal, so is the new one. -/
def LemProbes : Prop :=
  ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → ¬ InnerSettled χ χ' →
    ¬ (IsDominoOuter χ.D ∧ IsDominoOuter χ'.D) →
      ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧
        (χ.IsSourceMinimal χ.parent → ψ.IsSourceMinimal ψ.parent)

/-- Marked inners equal up to whole rotation have related inner diagrams. -/
theorem InnerEquiv.diagramRel {ω ω' : MarkedInner} (h : InnerEquiv ω ω') :
    DiagramRel ω.E ω'.E := by
  rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, Or.inl rfl⟩
  · exact ⟨t, Or.inr rfl⟩

/-- A probe transports the settled inner comparison back to the original pair. -/
theorem InnerSettled.of_probe {p : ℕ} {χ χ' ψ ψ' : Chart} (h : ProbeOf p χ χ' ψ ψ')
    (hs : InnerSettled ψ ψ') : InnerSettled χ χ' :=
  (h.2.2.1.diagramRel.trans hs).trans h.2.2.2.diagramRel.symm

/-! ### Reductions by probes -/

/-- A reduction of a charted pair by probes, ending at settled pairs or at pairs of dominoes that
satisfy `Pass`. -/
inductive Reduces (p : ℕ) (Pass : Chart → Chart → Prop) : Chart → Chart → Prop
  | settled {χ χ' : Chart} : InnerSettled χ χ' → Reduces p Pass χ χ'
  | domino {χ χ' : Chart} : IsDominoOuter χ.D → IsDominoOuter χ'.D → Pass χ χ' →
      Reduces p Pass χ χ'
  | step {χ χ' ψ ψ' : Chart} : ProbeOf p χ χ' ψ ψ' → Reduces p Pass ψ ψ' → Reduces p Pass χ χ'

/-- **The formal part of conditional collective generation.**  If every domino comparison of a reduction passes a
test that settles the inner comparison of a domino pair, the inner comparison is settled. -/
theorem settled_of_reduces {p : ℕ} {Pass : Chart → Chart → Prop}
    (hPass : ∀ χ χ', Pass χ χ' → InnerSettled χ χ') {χ χ' : Chart} (h : Reduces p Pass χ χ') :
    InnerSettled χ χ' := by
  induction h with
  | settled hs => exact hs
  | domino _ _ hp => exact hPass _ _ hp
  | step hq _ ih => exact InnerSettled.of_probe hq ih

/-- **The area induction on charted pairs.**  Let `Good` be a class of source charts preserved by
probes.  If `lem:probes` holds and the inner comparison of two domino-outer charted pairs with a
`Good` source is settled, then the inner comparison of every charted pair with a `Good` source is
settled. -/
theorem settled_of_probes_aux (Good : Chart → Prop)
    (hProbe : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → Good χ → ¬ InnerSettled χ χ' →
      ¬ (IsDominoOuter χ.D ∧ IsDominoOuter χ'.D) →
        ∃ ψ ψ' : Chart, ProbeOf p χ χ' ψ ψ' ∧ Good ψ)
    (hDom : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → Good χ → IsDominoOuter χ.D →
      IsDominoOuter χ'.D → InnerSettled χ χ') :
    ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → Good χ → InnerSettled χ χ' := by
  suffices H : ∀ n : ℕ, ∀ (p : ℕ) (χ χ' : Chart), χ.parent.card = n → ChartedPair p χ χ' →
      Good χ → InnerSettled χ χ' by
    exact fun p χ χ' => H _ p χ χ' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p χ χ' hn hpair hg
    by_cases hs : InnerSettled χ χ'
    · exact hs
    by_cases hd : IsDominoOuter χ.D ∧ IsDominoOuter χ'.D
    · exact hDom p χ χ' hpair hg hd.1 hd.2
    obtain ⟨ψ, ψ', hq, hgψ⟩ := hProbe p χ χ' hpair hg hs hd
    have := ih ψ.parent.card (hn ▸ hq.2.1) p ψ ψ' rfl hq.1 hgψ
    exact InnerSettled.of_probe hq this

/-- **`lem:probes` and a domino base settle the inner comparison** for source-minimal source
charts. -/
theorem settled_of_probes (hP : LemProbes)
    (hDom : ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      IsDominoOuter χ.D → IsDominoOuter χ'.D → InnerSettled χ χ') :
    ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → χ.IsSourceMinimal χ.parent →
      InnerSettled χ χ' :=
  settled_of_probes_aux (fun χ => χ.IsSourceMinimal χ.parent)
    (fun p χ χ' hp hg hs hd => by
      obtain ⟨ψ, ψ', hq, hm⟩ := hP p χ χ' hp hs hd
      exact ⟨ψ, ψ', hq, hm hg⟩) hDom

/-! ### The fiber statements -/

/-- **Conditional collective generation, from the settled inner comparison.**  Let `Pass` be a test that settles the
inner comparison of a pair of domino-outer charts.  If a reduction of the charted pair by probes has
only passing domino comparisons, then `H ∈ 𝓕(ω, s_D)`, by `lem:fixed-mark`. -/
theorem thmCollective_of_dominoPass (hFM : LemFixedMark) (Pass : Chart → Chart → Prop)
    (hPass : ∀ χ χ', Pass χ χ' → InnerSettled χ χ') :
    ThmCollective fun χ χ' => ∃ p, Reduces p Pass χ χ' ∧ ChartedPair p χ χ' := by
  intro F H χ χ' p hχ hp hH hs hχ' hcH ⟨q, hred, hpair⟩
  obtain ⟨hχp, hχ'p, -⟩ := hpair
  exact hFM χ χ' q F H hχp hχ'p hχ.2.1 hcH hs (settled_of_reduces hPass hred)

/-- **`thm:prime`, the inclusion, from `lem:probes`, a domino base and `thm:pitch`.**  At prime
pitch, `thm:pitch` gives every connected mate `H` a chart of the same pitch; `lem:probes` and the
domino base settle the inner comparison, and `lem:fixed-mark` puts `H` in the fiber.  Here the
domino base is required of every charted pair of prime pitch. -/
theorem thmPrimeContained_of_probes (hThm : ThmPitch) (hFM : LemFixedMark) (hP : LemProbes)
    (hDom : ∀ (p : ℕ) (χ χ' : Chart), p.Prime → ChartedPair p χ χ' → IsDominoOuter χ.D →
      IsDominoOuter χ'.D → InnerSettled χ χ') :
    ThmPrimeContained := by
  intro F χ p hp hχ hc H hH
  obtain ⟨hHc, hHs⟩ := hH
  obtain ⟨-, χ', hχ', hcH, -⟩ := hThm F χ p hχ hc H hHc hHs
  have hpair : ChartedPair p χ χ' := by
    refine ⟨hχ, hχ', ?_⟩
    obtain ⟨a, ha⟩ := hc
    obtain ⟨b, hb⟩ := hcH
    rw [hb, ha, cellSchur_translate, cellSchur_translate] at hHs
    exact hHs
  have hpt : ∀ (q : ℕ) (ψ : Chart), ψ.period = (q : ℤ) → ψ.period.toNat = q :=
    fun q ψ h => by omega
  have hset : InnerSettled χ χ' :=
    settled_of_probes_aux (fun ψ => Nat.Prime ψ.period.toNat)
      (fun q ψ ψ' hq hg hs hd => by
        obtain ⟨ξ, ξ', hr, -⟩ := hP q ψ ψ' hq hs hd
        refine ⟨ξ, ξ', hr, ?_⟩
        rw [hpt q ξ hr.1.1.2]
        rwa [hpt q ψ hq.1.2] at hg)
      (fun q ψ ψ' hq hg hd hd' => hDom q ψ ψ' (by rwa [hpt q ψ hq.1.2] at hg) hq hd hd')
      p χ χ' hpair (by rw [hpt p χ hχ.2]; exact hp)
  exact hFM χ χ' p F H hχ hχ' hc hcH hHs hset

end SkewRestorationClock
