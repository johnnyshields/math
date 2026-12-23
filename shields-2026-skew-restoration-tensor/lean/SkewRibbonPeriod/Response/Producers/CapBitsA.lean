-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/CapBitsA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/CapBitsA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/CapBitsA.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Flags

/-!
# The caps of an ordinary-(a) composite against their `p`-translates

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames, `eq:ordinary-references`): the
cap's complete flag word against its actual `p`-translate, whose nonexceptional bits agree and
whose two exceptional bits are the indicated deletion or addition.

`OrdBits` collects the bit facts of a composite `S = D ∘_ω E` of an ordinary-(a) mark with a line
outer: `p`-periodicity off the residues `t` (first-row word `A`) and `s` (last-row word `B`)
(`shields-2026-skew-gluing.tex#eq:gluing-holes`), the cap bits at the phases
(`shields-2026-skew-gluing.tex#eq:gluing-caps`), the outer interface bits `ea`, `eb` at the phases
(`shields-2026-skew-gluing.tex#ge:eq:ports`; `0` for a row outer, `1` for a column), and the native
bits of `E` at the residues `0` and `w`.  The four theorems read the cap and
return lists, with `e = w - c`, `σ = s - e` and `τ = t` for a row and `σ = t - e`, `τ = s` for a
column.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

/-- The bit facts of an ordinary-(a) composite with a line outer. -/
structure OrdBits (S : Diagram) (p w t s M ea eb : ℤ) : Prop where
  span_eq : (span S : ℤ) = M * p + w
  M_two : 2 ≤ M
  w_pos : 0 < w
  w_lt : w < p
  t_range : 0 ≤ t ∧ t < w
  s_range : 1 ≤ s ∧ s ≤ w
  perA : ∀ x, 1 ≤ x → x + p < span S → x % p ≠ t → wordA S (x + p) = wordA S x
  perB : ∀ x, 1 ≤ x → x + p < span S → x % p ≠ s → wordB S (x + p) = wordB S x
  capA0 : 1 ≤ t → wordA S t = 1
  capB0 : wordB S s = 0
  capA1 : wordA S ((span S : ℤ) - w + t) = 0
  capB1 : s < w → wordB S ((span S : ℤ) - w + s) = 1
  intA : ∀ j, 1 ≤ j → j < M → wordA S (j * p + t) = ea
  intB : ∀ j, 1 ≤ j → j < M → wordB S (j * p + s) = eb
  topA : wordA S ((span S : ℤ) - p) = 0
  topB : s < w → wordB S ((span S : ℤ) - p) = 1
  botB : wordB S p = 0
  botA : t ≠ 0 → wordA S p = 1
  ea_bit : ea = 0 ∨ ea = 1
  eb_bit : eb = 0 ∨ eb = 1

namespace OrdBits

variable {S : Diagram} {p w t s M ea eb : ℤ} (h : OrdBits S p w t s M ea eb)

include h

omit h in
theorem mod_block {j r : ℤ} (hr0 : 0 ≤ r) (hr : r < p) : (j * p + r) % p = r := by
  rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hr]

theorem span_ge : 2 * p + w ≤ (span S : ℤ) := by
  have h1 := h.span_eq
  have h2 := h.w_lt
  have h3 : 2 * p ≤ M * p := by nlinarith [h.M_two, h.w_pos]
  omega

/-- Upper cap columns against the `p`-translate: equal except the column deleted at `t - e`. -/
theorem upper_col {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Cplus S c ↔
      (y ∈ window (flagC S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c) ∧
        ¬(ea = 1 ∧ y = t - (w - c))) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM1 : (M - 1) * p = M * p - p := by ring
  rcases hyc.lt_or_eq with hlt | rfl
  · rw [Cplus, mem_window, mem_window, mem_flagC, mem_flagC]
    set x : ℤ := (span S : ℤ) - p - c + y with hx
    have hx1 : 1 ≤ x := by omega
    have hxp : x + p < span S := by omega
    have hk : (span S : ℤ) - c + y = x + p := by omega
    rw [hk]
    have hmod : x % p = (w - c + y) % p := by
      have : x = (w - c + y) + (M - 1) * p := by rw [hx, hN]; ring
      rw [this, Int.add_mul_emod_self_right]
    have hr : (w - c + y) % p = w - c + y := Int.emod_eq_of_lt (by omega) (by omega)
    have hM2 := h.M_two
    by_cases hxt : x % p = t
    · have hyt : y = t - (w - c) := by omega
      have hk2 : x + p = (span S : ℤ) - w + t := by omega
      have hxj : x = (M - 1) * p + t := by omega
      have h1 := h.intA (M - 1) (by omega) (by omega)
      rw [← hxj] at h1
      have h2 := h.capA1
      rw [← hk2] at h2
      constructor
      · rintro ⟨⟨_, _, hA⟩, _, _⟩
        omega
      · rintro ⟨_, h6⟩
        exfalso
        apply h6
        refine ⟨?_, hyt⟩
        omega
    · have hyt : ¬ y = t - (w - c) := fun e => hxt (by omega)
      have := h.perA x hx1 hxp hxt
      constructor
      · rintro ⟨⟨_, _, hA⟩, _, _⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, fun hh => hyt hh.2⟩
      · rintro ⟨⟨⟨_, _, hA⟩, _, _⟩, -⟩
        refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · have hcN : y ≤ span S := by omega
    constructor
    · intro hm; exact absurd (Cplus_range hcN hm).2 (lt_irrefl _)
    · rintro ⟨hm, -⟩
      rw [mem_window, mem_flagC] at hm
      have := h.topA
      obtain ⟨⟨-, -, h3⟩, -, -⟩ := hm
      have e : (span S : ℤ) - p - y + y = (span S : ℤ) - p := by ring
      rw [e] at h3
      omega

/-- Upper cap rows against the `p`-translate: equal except the row added at `s - e`. -/
theorem upper_row {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Ucap S c ↔
      (y ∈ window (flagI S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c) ∨
        (eb = 0 ∧ y = s - (w - c))) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hs := h.s_range
  have hb := h.eb_bit
  rcases hyc.lt_or_eq with hlt | rfl
  · rw [Ucap, Finset.mem_insert, Iplus, mem_window, mem_window, mem_flagI, mem_flagI]
    set x : ℤ := (span S : ℤ) - p - c + y with hx
    have hx1 : 1 ≤ x := by omega
    have hxp : x + p < span S := by omega
    have hk : (span S : ℤ) - c + y = x + p := by omega
    rw [hk]
    have hmod : x % p = (w - c + y) % p := by
      have : x = (w - c + y) + (M - 1) * p := by rw [hx, hN]; ring
      rw [this, Int.add_mul_emod_self_right]
    have hr : (w - c + y) % p = w - c + y := Int.emod_eq_of_lt (by omega) (by omega)
    by_cases hxt : x % p = s
    · have hyt : y = s - (w - c) := by omega
      have hk2 : x + p = (span S : ℤ) - w + s := by omega
      have hxj : x = (M - 1) * p + s := by omega
      have h1 := h.intB (M - 1) (by omega) (by omega)
      rw [← hxj] at h1
      have h2 := h.capB1 (by omega)
      rw [← hk2] at h2
      constructor
      · intro _
        rcases hb with hb | hb
        · exact Or.inr ⟨hb, hyt⟩
        · left; refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · intro _
        right
        refine ⟨by omega, by omega, by omega⟩
    · have hyt : ¬ y = s - (w - c) := fun e => hxt (by omega)
      have := h.perB x hx1 hxp hxt
      constructor
      · rintro (e | ⟨⟨_, _, hB⟩, _, _⟩)
        · omega
        · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · rintro (⟨⟨_, _, hB⟩, _, _⟩ | ⟨_, e⟩)
        · right; exact ⟨by omega, by omega, by omega⟩
        · exact absurd e hyt
  · constructor
    · intro _
      by_cases hsw : s < w
      · left
        rw [mem_window, mem_flagI]
        have := h.topB hsw
        refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
        have e : (span S : ℤ) - p - y + y = (span S : ℤ) - p := by ring
        rw [e]; exact this
      · have hsw' : s = w := by omega
        rcases hb with hb | hb
        · right; exact ⟨hb, by omega⟩
        · left
          rw [mem_window, mem_flagI]
          have h1 := h.intB (M - 1) (by omega) (by omega)
          refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
          have e : (span S : ℤ) - p - y + y = (M - 1) * p + s := by rw [hN, hM1]; omega
          rw [e, h1]; exact hb
    · intro _
      exact Finset.mem_insert_self _ _

/-- Lower cap columns against the `p`-translate: equal except the column added at `t` when
`ea = 0`. -/
theorem lower_col {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Vcap S c ↔ (y ∈ window (flagC S) p (p + c) p ∨ (ea = 0 ∧ y = t)) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have ht := h.t_range
  have hb := h.ea_bit
  rw [Vcap, Finset.mem_insert, Cminus, mem_window, mem_flagC]
  simp only [Int.zero_add]
  rcases hy0.lt_or_eq with hpos | rfl
  · have hxp : y + p < span S := by omega
    have hmod : y % p = y := Int.emod_eq_of_lt (by omega) (by omega)
    rw [mem_window, mem_flagC]
    rw [Int.add_comm p y]
    by_cases hyt : y = t
    · subst hyt
      have h1 := h.intA 1 (by omega) (by omega)
      have h0 := h.capA0 (by omega)
      simp only [one_mul] at h1
      rw [Int.add_comm p y] at h1
      constructor
      · intro _
        rcases hb with hb | hb
        · exact Or.inr ⟨hb, rfl⟩
        · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · intro _
        right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    · have := h.perA y (by omega) hxp (by omega)
      constructor
      · rintro (e | ⟨⟨_, _, hA⟩, _, _⟩)
        · omega
        · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · rintro (⟨⟨_, _, hA⟩, _, _⟩ | ⟨_, e⟩)
        · right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
        · exact absurd e hyt
  · constructor
    · intro _
      by_cases ht0 : t = 0
      · have h1 := h.intA 1 (by omega) (by omega)
        have e : (1 : ℤ) * p + t = p + 0 := by omega
        rw [e] at h1
        rcases hb with hb | hb
        · right; exact ⟨hb, ht0.symm⟩
        · left
          rw [mem_window, mem_flagC]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
          omega
      · left
        rw [mem_window, mem_flagC]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
        have := h.botA ht0
        rw [Int.add_zero]
        exact this
    · intro _; left; rfl

/-- Lower cap rows against the `p`-translate: equal except the row deleted at `s` when
`eb = 1`. -/
theorem lower_row {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Iminus S c ↔ (y ∈ window (flagI S) p (p + c) p ∧ ¬(eb = 1 ∧ y = s)) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hs := h.s_range
  have hb := h.eb_bit
  rw [Iminus, mem_window, mem_flagI]
  simp only [Int.zero_add]
  rcases hy0.lt_or_eq with hpos | rfl
  · have hxp : y + p < span S := by omega
    have hmod : y % p = y := Int.emod_eq_of_lt (by omega) (by omega)
    rw [mem_window, mem_flagI]
    rw [Int.add_comm p y]
    by_cases hyt : y = s
    · subst hyt
      have h1 := h.intB 1 (by omega) (by omega)
      have h0 := h.capB0
      simp only [one_mul] at h1
      rw [Int.add_comm p y] at h1
      constructor
      · rintro ⟨⟨_, _, hB⟩, _, _⟩
        omega
      · rintro ⟨_, hh⟩
        exfalso; apply hh
        refine ⟨?_, rfl⟩
        omega
    · have := h.perB y (by omega) hxp (by omega)
      constructor
      · rintro ⟨⟨_, _, hB⟩, _, _⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, fun hh => hyt hh.2⟩
      · rintro ⟨⟨⟨_, _, hB⟩, _, _⟩, _⟩
        exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · constructor
    · rintro ⟨⟨h1, _, _⟩, _, _⟩
      omega
    · rintro ⟨hm, _⟩
      rw [mem_window, mem_flagI] at hm
      obtain ⟨⟨_, _, hB⟩, _, _⟩ := hm
      have := h.botB
      simp only [Int.add_zero] at hB
      omega

end OrdBits

end SkewRibbonPeriod.Response
