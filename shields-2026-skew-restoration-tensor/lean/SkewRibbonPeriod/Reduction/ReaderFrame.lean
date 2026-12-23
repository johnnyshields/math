-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ReaderFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ReaderFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ReaderFrame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.HeightCompose
import SkewRibbonPeriod.Response.Producers.LineBits
import SkewRibbonPeriod.Main.WholeStructure
import SkewRibbonPeriod.Reduction.FreshDescent.Step

/-!
# The frame of the coincident reader and the data it already carries

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`, `lem:coincident-width`): "Let the coincident source `S`
have period `A g`, width `2 ≤ u < g`, phase `0 < τ < u`, and total span `L g + u` ... The original
row chart gives the full `A`-periodicity of this slot word", and "The preceding height propagation
gives `𝒫(g, u)` for both whole cores.  Restoring original units preserves height."

`ReaderFrame` is the part of `ReaderData` that fixes the frame: the source-minimal ordinary-(a)
row chart, its period, width and coincident phase, and the arithmetic of `A`, `B`, `L`, `r`.
Three fields of `ReaderData` follow from the frame alone:

* `span S = L g + u` is the span of the composite (`ReaderFrame.span_eq`);
* the words of `S` are `A g`-periodic on `u < k < L g`, because a row outer has constant bits on
  its interior and the coding table reads only those bits (`compose_row_words_periodic`);
* `𝒫(g, u)` holds as soon as the core of `S` is a chain of zero-offset ordinary factors over a
  ribbon (`ZeroOffsetChain`, `hasPHeights_of_chain`), since the core has the heights of `S`
  (`hasPHeights_of_core`).

`ReaderFrame.toReaderData` assembles `ReaderData` from the frame, the heights, the low corner and
the single marked class.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-! ### Words of a row composite -/

theorem words_periodic_of_coding {S A : Diagram} {d w m : ℕ} (hd : 0 < d) (hm : span A = m)
    (wd : Diagram → ℤ → ℤ)
    (hW : ∀ r : ℕ, r < d → (r ≤ w → SlotFormula S A d wd r) ∧ (w < r → ConstResidue S A d wd r))
    (hconst : ∀ j : ℕ, 1 ≤ j → j < m → wordA A j = wordA A 1 ∧ wordB A j = wordB A 1)
    {k : ℕ} (hk1 : w < k) (hk2 : k + d < m * d) :
    wd S ((k + d : ℕ) : ℤ) = wd S (k : ℤ) := by
  set j := k / d with hjdef
  set r := k % d with hr
  have hk : k = d * j + r := (Nat.div_add_mod k d).symm
  have hrd : r < d := Nat.mod_lt _ hd
  have hj2 : j + 1 < m := by
    have : d * (j + 1) + r < d * m := by nlinarith
    nlinarith
  have hkd : k + d = d * (j + 1) + r := by rw [hk]; ring
  rw [hkd, hk]
  by_cases hrw : r ≤ w
  · have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0, mul_zero, zero_add] at hk; omega
      · exact h0
    obtain ⟨F, hF⟩ := (hW r hrd).1 hrw
    rw [hF (j + 1) (by omega) (by omega), hF j hj1 (by omega)]
    obtain ⟨a1, b1⟩ := hconst (j + 1) (by omega) hj2
    obtain ⟨a2, b2⟩ := hconst j hj1 (by omega)
    push_cast at a1 b1 ⊢
    rw [a1, b1, a2, b2]
  · obtain ⟨c, hc⟩ := (hW r hrd).2 (by omega)
    rw [hc (j + 1) (by omega) (by omega), hc j (by omega) (by omega)]

/-- **The words of a row composite are periodic.**  For a legal mark of period `d ≥ 2` and width
`w` on a row outer of `m` cells, both words of the composite satisfy `w_{k + d} = w_k` on
`w < k`, `k + d < m d`. -/
theorem compose_row_words_periodic {ω : MarkedInner} (hω : ω.IsLegal) (hf : 2 ≤ ω.period)
    {D : Diagram} (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) {k : ℕ}
    (hk1 : ω.width < k) (hk2 : k + ω.period.toNat < span D * ω.period.toNat) :
    wordA (ω.compose D) ((k + ω.period.toNat : ℕ) : ℤ) = wordA (ω.compose D) (k : ℤ) ∧
      wordB (ω.compose D) ((k + ω.period.toNat : ℕ) : ℤ) = wordB (ω.compose D) (k : ℤ) := by
  obtain ⟨s, t, hph⟩ := exists_hasPhases hω
  have hd : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hd0 : 0 < ω.period.toNat := by omega
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hconst : ∀ j : ℕ, 1 ≤ j → j < span D →
      wordA D j = wordA D 1 ∧ wordB D j = wordB D 1 := by
    intro j hj1 hj2
    obtain ⟨a, b⟩ := Response.wordA_row hD hrow (j := j) (by exact_mod_cast hj1) (by exact_mod_cast hj2)
    obtain ⟨a', b'⟩ := Response.wordA_row hD hrow (j := 1) le_rfl (by
      have : (1 : ℕ) < span D := by omega
      exact_mod_cast this)
    exact ⟨by rw [a, a'], by rw [b, b']⟩
  have hres : ∀ r : ℕ, r < ω.period.toNat → (r : ℤ) < ω.period := fun r hr => by
    rw [← hd]; exact_mod_cast hr
  refine ⟨words_periodic_of_coding hd0 rfl wordA (fun r hr => ⟨fun _ =>
      compose_slotFormula_A hω hph hD hf (hres r hr), fun h =>
      compose_const_A hω hph hD hf (hres r hr) (by rw [hwz]; exact_mod_cast h)⟩) hconst hk1 hk2,
    words_periodic_of_coding hd0 rfl wordB (fun r hr => ⟨fun _ =>
      compose_slotFormula_B hω hph hD hf (hres r hr), fun h =>
      compose_const_B hω hph hD hf (hres r hr) (by rw [hwz]; exact_mod_cast h)⟩) hconst hk1 hk2⟩

/-! ### The frame -/

/-- The frame of `lem:coincident-reader`: the fields of `ReaderData` that fix the chart and the
arithmetic. -/
structure ReaderFrame (S : Diagram) (χ : Chart) (A B g u m j k L r : ℕ) : Prop where
  minimal : χ.IsSourceMinimal S
  case_a : χ.ω.case = .a
  outer_row : IsRowDiagram χ.D
  outer_span : span χ.D = m
  outer_two : 2 ≤ m
  period : χ.ω.period = ((A * g : ℕ) : ℤ)
  width : χ.ω.width = u
  width_two : 2 ≤ u
  width_lt : u < g
  coincident : phaseS χ.ω = phaseT χ.ω ∧ 0 < phaseS χ.ω ∧ phaseS χ.ω < u
  A_two : 2 ≤ A
  B_two : 2 ≤ B
  coprime : Nat.Coprime A B
  L_eq : L = m * A
  regime : (L = A * B ∧ m = B) ∨ (2 ≤ m ∧ 2 ≤ j ∧ 1 ≤ k ∧ L = j * B + k)
  range_eq : r = L - B

namespace ReaderFrame

variable {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

theorem period_toNat (h : ReaderFrame S χ A B g u m j k L r) : χ.ω.period.toNat = A * g := by
  rw [h.period]; exact Int.toNat_natCast _

theorem span_eq (h : ReaderFrame S χ A B g u m j k L r) : span S = L * g + u := by
  obtain ⟨⟨hD, -, -, hω⟩, ⟨t, rfl⟩, -⟩ := h.minimal
  rw [span_translate]
  have e := span_compose hD hω
  have : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = ((L * g + u : ℕ) : ℤ) := by
    change ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = _ at e
    rw [e, h.outer_span, h.period, h.width, h.L_eq]; push_cast; ring
  exact_mod_cast this

/-- The original row chart makes the words of the source `A g`-periodic on `u < k < L g`. -/
theorem words (h : ReaderFrame S χ A B g u m j k L r) :
    (∀ k, u < k → k + A * g < L * g → wordA S ((k + A * g : ℕ) : ℤ) = wordA S (k : ℤ)) ∧
    (∀ k, u < k → k + A * g < L * g → wordB S ((k + A * g : ℕ) : ℤ) = wordB S (k : ℤ)) := by
  have hf : 2 ≤ χ.ω.period := period_ge_two h.minimal.1
  obtain ⟨⟨hD, -, -, hω⟩, ⟨t, rfl⟩, -⟩ := h.minimal
  have hP : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hpt := h.period_toNat
  have hsp : span χ.parent = L * g + u := by
    have := h.span_eq; rwa [span_translate] at this
  have key := fun (k : ℕ) (hk1 : u < k) (hk2 : k + A * g < L * g) =>
    compose_row_words_periodic hω hf hD h.outer_row (k := k) (by rw [h.width]; exact hk1)
      (by rw [hpt, h.outer_span, show m * (A * g) = L * g by rw [h.L_eq]; ring]; exact hk2)
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
  · obtain ⟨e1, -⟩ := key k hk1 hk2
    rw [hpt] at e1
    change wordA χ.parent _ = wordA χ.parent _ at e1
    rw [wordA_translate hP t (by push_cast; omega) (by rw [hsp]; push_cast; omega),
      wordA_translate hP t (by push_cast; omega) (by rw [hsp]; push_cast; omega), e1]
  · obtain ⟨-, e1⟩ := key k hk1 hk2
    rw [hpt] at e1
    change wordB χ.parent _ = wordB χ.parent _ at e1
    rw [wordB_translate hP t (by push_cast; omega) (by rw [hsp]; push_cast; omega),
      wordB_translate hP t (by push_cast; omega) (by rw [hsp]; push_cast; omega), e1]

/-- **`ReaderData` from the frame and the three supplied properties.** -/
theorem toReaderData (h : ReaderFrame S χ A B g u m j k L r) (hH : HasPHeights S g u)
    (hC : LowCorner S g) (hM : SingleMarkedClass S g u L) : ReaderData S χ A B g u m j k L r :=
  ⟨h.minimal, h.case_a, h.outer_row, h.outer_span, h.outer_two, h.period, h.width, h.width_two,
    h.width_lt, h.coincident, h.A_two, h.B_two, h.coprime, h.L_eq, h.regime, h.range_eq,
    h.span_eq, hH, hC, hM, h.words.1, h.words.2⟩

end ReaderFrame

end SkewRibbonPeriod
