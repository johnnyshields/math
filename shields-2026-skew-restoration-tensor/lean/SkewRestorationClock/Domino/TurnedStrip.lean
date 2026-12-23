/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TurnedStrip.lean (neutral strip)
import SkewRestorationClock.Domino.RotateStrip
import SkewRestorationClock.Domino.AnyStripExists
import SkewRestorationClock.Words.Transform

/-!
# The turned strip of a domino chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`: "Use `P, Q, Q', P'` for source, mate, turned mate and turned source").

The half-turn `B*` of a connected diagram `B` of span `2p + w` with at most two varying labeled
residues has the same span and at most two varying residues (`card_varies_rotate`), so
`anyStrip_exists` applies to it.  `turnedStrip_exists`: there is an `AnyStrip` whose finite signal
is `U` of `antiT (properPaddedInverse P)`, `P` the profile of `B` (by `unitU_rotate`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

theorem card_varies_rotate {B : Diagram} (hB : IsConnectedSkew B) {p : ℕ} (hp : 0 < p)
    (hpB : p ≤ span B) :
    (diagramVariesSet (rotate B) p).card ≤ (diagramVariesSet B p).card := by
  have hsp := span_rotate (D := B)
  refine Finset.card_le_card_of_injOn (fun a => (a.1.swap, (span B - a.2) % p)) ?_ ?_
  · intro a ha
    have ha' : a ∈ diagramVariesSet (rotate B) p := ha
    unfold diagramVariesSet at ha'
    rw [mem_variesSet, hsp] at ha'
    obtain ⟨hr, hv⟩ := ha'
    have := (varies_rotate hB hr hpB a.1).mp hv
    exact mem_variesSet.mpr ⟨Nat.mod_lt _ hp, this⟩
  · intro a ha b hb hab
    have ha' : a ∈ diagramVariesSet (rotate B) p := ha
    have hb' : b ∈ diagramVariesSet (rotate B) p := hb
    unfold diagramVariesSet at ha' hb'
    rw [mem_variesSet] at ha' hb'
    simp only [Prod.mk.injEq] at hab
    obtain ⟨hl, hr⟩ := hab
    have hl' : a.1 = b.1 := by
      have := congrArg Label.swap hl
      simpa [Label.swap_swap] using this
    have har := ha'.1
    have hbr := hb'.1
    have hmod : Nat.ModEq p (span B - a.2) (span B - b.2) := hr
    have h2 := hmod.add_right (a.2 + b.2)
    have e1 : span B - a.2 + (a.2 + b.2) = span B + b.2 := by omega
    have e2 : span B - b.2 + (a.2 + b.2) = span B + a.2 := by omega
    rw [e1, e2] at h2
    have h3 := Nat.ModEq.add_left_cancel' (span B) h2
    have h4 : b.2 = a.2 := by
      have := h3
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hbr, Nat.mod_eq_of_lt har] at this
    exact Prod.ext hl' h4.symm

/-- **The turned strip of a domino chart.** -/
theorem turnedStrip_exists {B : Diagram} (hB : IsConnectedSkew B) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span B = 2 * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ S : AnyStrip LambdaField p jtSeries,
      S.U = unitU (Prof.span (cellProfile B).2)
        (antiT (Prof.properPaddedInverse (cellProfile B).2)) jtSeries ∧
      IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile (rotate B)).2 p)
        (neutralI (cellProfile (rotate B)).2 p) := by
  have hc := isConnectedSkew_rotate hB
  have hsp : span (rotate B) = 2 * p + w := by rw [span_rotate]; exact hN
  have hV' : (diagramVariesSet (rotate B) p).card ≤ 2 :=
    (card_varies_rotate hB (by omega) (by omega)).trans hV
  obtain ⟨S, hS, hSL⟩ := anyStrip_exists hc hp hw hsp hV'
  refine ⟨S, ?_, hSL⟩
  rw [hS]
  have h := cellProfile_rotate hB
  rw [h]
  exact unitU_rotate (cellProfile B).2

end SkewRestorationClock.Domino
