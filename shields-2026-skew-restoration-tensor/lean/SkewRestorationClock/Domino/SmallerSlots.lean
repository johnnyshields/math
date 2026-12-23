/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SmallerSlots.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SmallerChain
import SkewRestorationClock.Words.PropTwoSlots
import SkewRestorationClock.Domino.HHStrip

/-!
# `lem:smaller`: the pitch-`q` chart from at most two varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:smaller`): "Only two labeled residues can vary, and `prop:two-slots`
applies since `q > 1` and `⌊(2p + w)/q⌋ ≥ 2`."

* `RegularVaries`: in a lift context whose individual upper levels are all regular, the words of the
  source parent vary modulo `q` at no more than two labeled residues.  This is the content of
  the rank-test argument of `lem:smaller` and is not proved here.
* `smallerFromRegular_of`: `RegularVaries` gives `SmallerFromRegular`, by `prop_two_slots` at
  pitch `q` with `M = ⌊(2p + w)/q⌋ ≥ 4` and width `(2p + w) mod q`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- **The words of the source parent vary at no more than two labeled residues modulo `q`**, from
the regularity of every individual upper level. -/
def RegularVaries : Prop :=
  ∀ (p r w q h b x : ℕ) (PF PH : Profile (r + 1)) (χ χ' : Chart)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries),
    LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ →
      AllIndividualRegular p w q S₁ S₂ S₃ S₄ →
      (diagramVariesSet χ.parent q).card ≤ 2

/-- **`lem:smaller` from the two-slot count.** -/
theorem smallerFromRegular_of (hV : RegularVaries) : SmallerFromRegular := by
  intro p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hreg
  have hcard := hV p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄ ctx hreg
  obtain ⟨hχ, -, -⟩ := ctx.base.pair
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hN : span χ.parent = 2 * p + w := by
    have h1 := span_cellProfile hFc
    rw [ctx.base.hcF] at h1
    exact h1.symm.trans ctx.spanF
  have hq := ctx.setting
  have hq2 : 2 ≤ q := by have := hq.hq; omega
  have hpq : 2 * q ≤ p := by
    obtain ⟨c, hc⟩ := hq.hqd
    have : 2 ≤ c := by
      by_contra hc'
      have : c ≤ 1 := by omega
      have := hq.hqp
      interval_cases c <;> omega
    nlinarith
  obtain ⟨-, χ'', h1, h2, h3, -⟩ := prop_two_slots (p := q) (M := span χ.parent / q)
    (w := span χ.parent % q) hFc hq2 (by rw [hN, Nat.le_div_iff_mul_le (by omega)]; omega) (Nat.mod_lt _ (by omega))
    (by rw [Nat.div_add_mod' (span χ.parent) q] ) hcard
  exact ⟨χ'', ⟨h1, h3⟩, h2⟩

end SkewRestorationClock.Domino
