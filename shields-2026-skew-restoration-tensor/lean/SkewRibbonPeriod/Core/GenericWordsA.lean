-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/GenericWordsA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/GenericWordsA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/GenericWordsA.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypOrdinary
import SkewRibbonPeriod.Core.CoreDiagram

/-!
# Boundary words of an ordinary composite at generic positions

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a).

For a legal nonempty case-(a) mark `ω` with period `p`, phases `(s, t)` and a connected outer `D`
of span at least two, the boundary words of `F = D ∘_ω E` at a position `x` with `x % p` off the
exceptional residues are those of the inner at the residue:

* `genWordA ω a`: `1` at `a = 0`, else the northwest bit `A_E(a)`;
* `genWordB ω a`: `0` at `a = 0`, else the southeast bit `B_E(a)`.

`reduce_period` is the reduction of a word with period `p` except at a set of residues to its first
window.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The generic northwest word of an inner at a residue. -/
def genWordA (E : Diagram) (a : ℕ) : ℤ := if a = 0 then 1 else wordA E (a : ℤ)

/-- The generic southeast word of an inner at a residue. -/
def genWordB (E : Diagram) (a : ℕ) : ℤ := if a = 0 then 0 else wordB E (a : ℤ)

/-- Reduction of a word with period `p` except at `S` to its first window (residue nonzero) or to
the position `p` (residue zero). -/
theorem reduce_period {W : ℤ → ℤ} {N p : ℕ} {S : Finset ℤ}
    (h : PeriodWords.PeriodExcept (N - 1) p S W) (hp : 0 < p) :
    ∀ x : ℕ, 1 ≤ x → x < N → ((x % p : ℕ) : ℤ) ∉ S →
      (x % p ≠ 0 → W x = W (x % p : ℕ)) ∧ (x % p = 0 → W x = W p) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2 h3
    by_cases hxp : x < p
    · rw [Nat.mod_eq_of_lt hxp] at h3 ⊢
      exact ⟨fun _ => rfl, fun h0 => by omega⟩
    · have hx' : p ≤ x := by omega
      by_cases hxe : x = p
      · subst hxe
        simp
      · have hy : 1 ≤ x - p := by omega
        have hmod : (x - p) % p = x % p := by
          rw [show x = (x - p) + p by omega, Nat.add_mod_right]
          simp
        have hS' : (((x - p) % p : ℕ) : ℤ) ∉ S := by rw [hmod]; exact h3
        have hstep := h ((x - p : ℕ) : ℤ) (by rw [Finset.mem_Icc]; push_cast; omega)
          (by rw [← Int.natCast_mod]; exact hS')
        have e : (((x - p : ℕ) : ℤ) + (p : ℤ)) = (x : ℤ) := by push_cast; omega
        rw [e] at hstep
        obtain ⟨i1, i2⟩ := ih (x - p) (by omega) hy (by omega) hS'
        rw [hmod] at i1 i2
        exact ⟨fun hm => hstep.symm.trans (i1 hm), fun hm => hstep.symm.trans (i2 hm)⟩


namespace MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- The northwest word of `F = D ∘_ω E` off the exceptional residue is the generic word of `E`
at the residue. -/
theorem wordA_generic_eq (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hne : x % ω.period.toNat ≠ t.toNat) :
    wordA (ω.compose D) (x : ℤ) = (genWordA ω.E (x % ω.period.toNat) : ℤ) := by
  have hp : 0 < ω.period.toNat := by
    have := hl.1.period_toNat_cast; have := hl.1.period_pos; omega
  obtain ⟨pA, -⟩ := hl.gluing_coding_periodic hD hph
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ holesA ω.case s t := by
    rw [hca]; simp only [holesA, Finset.mem_singleton]
    obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
    intro hh; apply hne; omega
  obtain ⟨r1, r2⟩ := reduce_period pA hp x h1 h2 hS
  have hcast := hl.1.period_toNat_cast
  have hpspan := FoldSupplied.period_le_span_compose hl hD hD2
  unfold genWordA
  by_cases h0 : x % ω.period.toNat = 0
  · simp only [h0, if_true]
    rw [r2 h0]
    have ht0 : t ≠ 0 := by
      intro e; apply hne; rw [h0, e]; simp
    have := FoldSupplied.wordA_compose_period hl hD hD2 hca hph ht0
    exact_mod_cast this
  · simp only [h0, if_false]
    rw [r1 h0]
    have hlt := Nat.mod_lt x hp
    have hk := FoldSupplied.wordA_E_eq_compose hl hD (Nat.one_le_iff_ne_zero.mpr h0) hlt
    exact_mod_cast hk.symm

theorem wordB_generic_eq (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) {x : ℕ} (h1 : 1 ≤ x)
    (h2 : x < span (ω.compose D)) (hne : x % ω.period.toNat ≠ s.toNat) :
    wordB (ω.compose D) (x : ℤ) = (genWordB ω.E (x % ω.period.toNat) : ℤ) := by
  have hp : 0 < ω.period.toNat := by
    have := hl.1.period_toNat_cast; have := hl.1.period_pos; omega
  obtain ⟨-, pB⟩ := hl.gluing_coding_periodic hD hph
  have hS : ((x % ω.period.toNat : ℕ) : ℤ) ∉ holesB ω.case s t := by
    rw [hca]; simp only [holesB, Finset.mem_singleton]
    obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
    intro hh; apply hne; omega
  obtain ⟨r1, r2⟩ := reduce_period pB hp x h1 h2 hS
  unfold genWordB
  by_cases h0 : x % ω.period.toNat = 0
  · simp only [h0, if_true]
    rw [r2 h0]
    have := FoldSupplied.wordB_compose_period hl hD hD2 hca hph
    exact_mod_cast this
  · simp only [h0, if_false]
    rw [r1 h0]
    have hlt := Nat.mod_lt x hp
    have hk := FoldSupplied.wordB_E_eq_compose hl hD (Nat.one_le_iff_ne_zero.mpr h0) hlt
    exact_mod_cast hk.symm

end MarkedInnerFacts

end SkewRibbonPeriod
