-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/CapBitsD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/CapBitsD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/CapBitsD.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.Producers.Flags
import SkewRibbonPeriod.Response.Producers.OfRef

/-!
# The caps of a mixed-(d) composite against their `p`-translates

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, the complete weak return frames, the mixed-(d) frame).

`MixBits` collects the bit facts of a composite `S = D ∘_ω E` of a case-(d) mark with a line outer:
the last-row word `B` has the full period `p`, the first-row word `A` has period `p` except at
the residues `t` and `s`, the cap bits at the phases, and the interface bits `A_{jp+t} = e`,
`A_{jp+s} = 1 - e` of the outer, with `e = 0` for a row and `e = 1` for a column.  A row outer has
`τ = t`, `σ = s - (w - c)` and a column outer `τ = s`, `σ = t - (w - c)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing

/-- The bit facts of a case-(d) composite with a line outer. -/
structure MixBits (S : Diagram) (p w t s M e : ℤ) : Prop where
  span_eq : (span S : ℤ) = M * p + w
  M_two : 2 ≤ M
  w_pos : 0 < w
  w_lt : w < p
  t_range : 0 ≤ t ∧ t < w
  s_range : 1 ≤ s ∧ s ≤ w
  perA : ∀ x, 1 ≤ x → x + p < span S → x % p ≠ t → x % p ≠ s → wordA S (x + p) = wordA S x
  perB : ∀ x, 1 ≤ x → x + p < span S → wordB S (x + p) = wordB S x
  capA0t : 1 ≤ t → wordA S t = 1
  capA0s : wordA S s = 1
  capA1t : wordA S ((span S : ℤ) - w + t) = 0
  capA1s : s < w → wordA S ((span S : ℤ) - w + s) = 0
  capBw : wordB S w = 1
  intAt : ∀ j, 1 ≤ j → j < M → wordA S (j * p + t) = e
  intAs : ∀ j, 1 ≤ j → j < M → wordA S (j * p + s) = 1 - e
  topA : s < w → wordA S ((span S : ℤ) - p) = 0
  botB : wordB S p = 0
  botA : t ≠ 0 → wordA S p = 1
  e_bit : e = 0 ∨ e = 1

namespace MixBits

variable {S : Diagram} {p w t s M e : ℤ} (h : MixBits S p w t s M e)

include h

theorem span_ge : 2 * p + w ≤ (span S : ℤ) := by
  have h1 := h.span_eq
  have h2 := h.w_lt
  have h3 : 2 * p ≤ M * p := by nlinarith [h.M_two, h.w_pos]
  omega

/-- The last row word is `1` at the positions `w + j p`. -/
theorem wordB_top : wordB S ((span S : ℤ) - p) = 1 := by
  have hN := h.span_eq
  have hM2 := h.M_two
  have hwp := h.w_lt
  have key : ∀ n : ℕ, (n : ℤ) ≤ M - 1 → wordB S (w + n * p) = 1 := by
    intro n
    induction n with
    | zero => intro _; simpa using h.capBw
    | succ n ih =>
      intro hn
      push_cast at hn
      have h1 := ih (by omega)
      have h2 := h.perB (w + n * p) (by nlinarith [h.w_pos]) (by
        have : ((n : ℤ) + 1) * p ≤ (M - 1) * p := by nlinarith [h.w_pos]
        nlinarith)
      push_cast
      have e : w + ((n : ℤ) + 1) * p = w + n * p + p := by ring
      rw [e, h2, h1]
  have := key (M - 1).toNat (by omega)
  have e : ((M - 1).toNat : ℤ) = M - 1 := by omega
  rw [e] at this
  have e2 : (span S : ℤ) - p = w + (M - 1) * p := by rw [hN]; ring
  rw [e2]; exact this

/-- Upper cap columns against the `p`-translate: the columns deleted at `t - e` for a column and
at `s - e` for a row. -/
theorem upper_col {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Cplus S c ↔
      (y ∈ window (flagC S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c) ∧
        ¬(e = 1 ∧ y = t - (w - c)) ∧ ¬(e = 0 ∧ y = s - (w - c))) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have hM1 : (M - 1) * p = M * p - p := by ring
  have hb := h.e_bit
  have hs := h.s_range
  have ht := h.t_range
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
    by_cases hxt : x % p = t
    · have hyt : y = t - (w - c) := by omega
      have hk2 : x + p = (span S : ℤ) - w + t := by omega
      have hxj : x = (M - 1) * p + t := by omega
      have h1 := h.intAt (M - 1) (by omega) (by omega)
      rw [← hxj] at h1
      have h2 := h.capA1t
      rw [← hk2] at h2
      constructor
      · rintro ⟨⟨_, _, hA⟩, _, _⟩
        omega
      · rintro ⟨_, h6, _⟩
        exfalso
        apply h6
        refine ⟨?_, hyt⟩
        omega
    · by_cases hxs : x % p = s
      · have hys : y = s - (w - c) := by omega
        have hk2 : x + p = (span S : ℤ) - w + s := by omega
        have hxj : x = (M - 1) * p + s := by omega
        have h1 := h.intAs (M - 1) (by omega) (by omega)
        rw [← hxj] at h1
        have h2 := h.capA1s (by omega)
        rw [← hk2] at h2
        constructor
        · rintro ⟨⟨_, _, hA⟩, _, _⟩
          omega
        · rintro ⟨_, _, h6⟩
          exfalso
          apply h6
          refine ⟨?_, hys⟩
          omega
      · have hyt : ¬ y = t - (w - c) := fun e' => hxt (by omega)
        have hys : ¬ y = s - (w - c) := fun e' => hxs (by omega)
        have := h.perA x hx1 hxp hxt hxs
        constructor
        · rintro ⟨⟨_, _, hA⟩, _, _⟩
          refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, fun hh => hyt hh.2,
            fun hh => hys hh.2⟩
        · rintro ⟨⟨⟨_, _, hA⟩, _, _⟩, _, _⟩
          refine ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · have hcN : y ≤ span S := by omega
    constructor
    · intro hm; exact absurd (Cplus_range hcN hm).2 (lt_irrefl _)
    · rintro ⟨hm, h1, h2⟩
      rw [mem_window, mem_flagC] at hm
      obtain ⟨⟨-, -, h3⟩, -, -⟩ := hm
      have e0 : (span S : ℤ) - p - y + y = (span S : ℤ) - p := by ring
      rw [e0] at h3
      by_cases hsw : s < w
      · have := h.topA hsw
        exfalso
        omega
      · have hsw' : s = w := by omega
        have h4 := h.intAs (M - 1) (by omega) (by omega)
        have e1 : (span S : ℤ) - p = (M - 1) * p + s := by rw [hN, hM1]; omega
        rw [e1, h4] at h3
        exact absurd ⟨by omega, by omega⟩ h2

/-- Upper cap rows against the `p`-translate: equal. -/
theorem upper_row {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Ucap S c ↔
      y ∈ window (flagI S) ((span S : ℤ) - p - c) ((span S : ℤ) - p) ((span S : ℤ) - p - c) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  rcases hyc.lt_or_eq with hlt | rfl
  · rw [Ucap, Finset.mem_insert, Iplus, mem_window, mem_window, mem_flagI, mem_flagI]
    set x : ℤ := (span S : ℤ) - p - c + y with hx
    have hx1 : 1 ≤ x := by omega
    have hxp : x + p < span S := by omega
    have hk : (span S : ℤ) - c + y = x + p := by omega
    rw [hk]
    have := h.perB x hx1 hxp
    constructor
    · rintro (e | ⟨⟨_, _, hB⟩, _, _⟩)
      · omega
      · exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨_, _, hB⟩, _, _⟩
      right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · constructor
    · intro _
      rw [mem_window, mem_flagI]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega, by omega⟩
      have e0 : (span S : ℤ) - p - y + y = (span S : ℤ) - p := by ring
      rw [e0]; exact h.wordB_top
    · intro _
      exact Finset.mem_insert_self _ _

/-- Lower cap columns against the `p`-translate: the column added at `t` for a row and at `s`
for a column. -/
theorem lower_col {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Vcap S c ↔
      (y ∈ window (flagC S) p (p + c) p ∨ (e = 0 ∧ y = t) ∨ (e = 1 ∧ y = s)) := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  have hM2 := h.M_two
  have ht := h.t_range
  have hs := h.s_range
  have hb := h.e_bit
  rw [Vcap, Finset.mem_insert, Cminus, mem_window, mem_flagC]
  simp only [Int.zero_add]
  rcases hy0.lt_or_eq with hpos | rfl
  · have hxp : y + p < span S := by omega
    have hmod : y % p = y := Int.emod_eq_of_lt (by omega) (by omega)
    rw [mem_window, mem_flagC]
    rw [Int.add_comm p y]
    by_cases hyt : y = t
    · subst hyt
      have h1 := h.intAt 1 (by omega) (by omega)
      have h0 := h.capA0t (by omega)
      simp only [one_mul] at h1
      rw [Int.add_comm p y] at h1
      constructor
      · intro _
        rcases hb with hb | hb
        · exact Or.inr (Or.inl ⟨hb, rfl⟩)
        · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · intro _
        right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    · by_cases hys : y = s
      · subst hys
        have h1 := h.intAs 1 (by omega) (by omega)
        have h0 := h.capA0s
        simp only [one_mul] at h1
        rw [Int.add_comm p y] at h1
        constructor
        · intro _
          rcases hb with hb | hb
          · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
          · exact Or.inr (Or.inr ⟨hb, rfl⟩)
        · intro _
          right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
      · have := h.perA y (by omega) hxp (by omega) (by omega)
        constructor
        · rintro (e' | ⟨⟨_, _, hA⟩, _, _⟩)
          · omega
          · left; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
        · rintro (⟨⟨_, _, hA⟩, _, _⟩ | ⟨_, e'⟩ | ⟨_, e'⟩)
          · right; exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
          · exact absurd e' hyt
          · exact absurd e' hys
  · constructor
    · intro _
      by_cases ht0 : t = 0
      · have h1 := h.intAt 1 (by omega) (by omega)
        have e' : (1 : ℤ) * p + t = p + 0 := by omega
        rw [e'] at h1
        rcases hb with hb | hb
        · right; left; exact ⟨hb, ht0.symm⟩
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

/-- Lower cap rows against the `p`-translate: equal. -/
theorem lower_row {c y : ℤ} (hc1 : 1 ≤ c) (hcw : c ≤ w) (hy0 : 0 ≤ y) (hyc : y ≤ c) :
    y ∈ Iminus S c ↔ y ∈ window (flagI S) p (p + c) p := by
  have hN := h.span_eq
  have hge := h.span_ge
  have hwp := h.w_lt
  rw [Iminus, mem_window, mem_flagI]
  simp only [Int.zero_add]
  rcases hy0.lt_or_eq with hpos | rfl
  · have hxp : y + p < span S := by omega
    rw [mem_window, mem_flagI]
    rw [Int.add_comm p y]
    have := h.perB y (by omega) hxp
    constructor
    · rintro ⟨⟨_, _, hB⟩, _, _⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨⟨_, _, hB⟩, _, _⟩
      exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  · constructor
    · rintro ⟨⟨h1, _, _⟩, _, _⟩
      omega
    · intro hm
      rw [mem_window, mem_flagI] at hm
      obtain ⟨⟨_, _, hB⟩, _, _⟩ := hm
      have := h.botB
      simp only [Int.add_zero] at hB
      omega

end MixBits

end SkewRibbonPeriod.Response
