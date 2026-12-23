-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupLegal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupLegal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupLegal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupDiag

/-!
# Legality of the regrouped mark of a row

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the regrouped mark `ω_B` on `G = V_B ∘_ω E` is legal.

For an ordinary case-(a) mark `ω` with a nonempty copy and a row `V_B`, the diagonals of `G`
(translated to least content `0`) are `chainLo`, `chainHi`; they carry the slot geometry of period
`B q`, width `w` and the phases of `ω`, so `SlotGeom.mark_isLegal` applies, and the regrouped mark
is the translate of that mark.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewGluing.OrdinaryFold

variable {ω : MarkedInner} {V : Diagram}

theorem cell_eq_sub (hL : ω.IsLegalNonempty) (x₀ : ℤ × ℤ) (B : ℕ) (j : ℕ) (i k : ℤ) :
    ((i, i + k) + (ω.lat x₀ + (0, minContent ω.E)) - (ω.lat x₀ + (j : ℤ) • ω.v)) =
      ω.cell (k - j * ω.period) (i - j * ω.rowShift) := by
  have hv := ω.v_eq
  rw [hv]
  ext <;> simp [cell] <;> ring

theorem chain_diagSet (hL : ω.IsLegalNonempty) (hord : ¬ ω.case.IsMixed) {x₀ : ℤ × ℤ} {B : ℕ}
    (hB : 0 < B) (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ)))
    {s t : ℤ} (SG : SlotGeom ω.period ω.widthZ t s ω.rowShift ω.lo ω.hi) :
    DiagSet (translate (-(ω.lat x₀ + (0, minContent ω.E))) (ω.compose V)) 0
      ((B : ℤ) * ω.period + ω.widthZ - 1) (chainLo ω.period B t ω.rowShift ω.lo)
      (chainHi ω.period B ω.rowShift ω.hi) := by
  intro i k
  rw [mem_translate, sub_neg_eq_add, mem_compose_row hord hB hV]
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have key := chain_mem_iff SG hB1 k i
  constructor
  · rintro ⟨j, hj, h⟩
    rw [cell_eq_sub hL x₀ B j i k, hL.mem_E] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine key.mp ⟨j, by positivity, by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    obtain ⟨j, hj0, hjB, h1, h2, h3, h4⟩ := key.mpr h
    refine ⟨j.toNat, by omega, ?_⟩
    have hj : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
    rw [cell_eq_sub hL x₀ B j.toNat i k, hL.mem_E, hj]
    exact ⟨h1, h2, by omega, by omega⟩

theorem chain_lowerCopy (hL : ω.IsLegalNonempty) (hord : ¬ ω.case.IsMixed) {x₀ : ℤ × ℤ} {B : ℕ}
    (hB : 0 < B) (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ)))
    {s t : ℤ} (SG : SlotGeom ω.period ω.widthZ t s ω.rowShift ω.lo ω.hi) :
    SlotGeom.lowerCopy (translate (-(ω.lat x₀ + (0, minContent ω.E))) (ω.compose V)) ω.widthZ s
        (chainHi ω.period B ω.rowShift ω.hi) = translate (-(0, minContent ω.E)) ω.W := by
  have hDS := chain_diagSet hL hord hB hV SG
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hq : 0 < ω.period := by omega
  ext ⟨i, j⟩
  have hjk : (i, j) = (i, i + (j - i)) := by ext <;> simp
  unfold SlotGeom.lowerCopy
  rw [Finset.mem_filter, hjk, hDS, mem_translate]
  simp only [content, sub_neg_eq_add]
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have e : (i, i + (j - i)) + (0, minContent ω.E) = ω.cell (j - i) i := by
    ext <;> simp [cell] <;> ring
  rw [e, hL.mem_W]
  have ce : i + (j - i) - i = j - i := by ring
  have e3 : j - i + ω.period = ω.period + (j - i) := by ring
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩
    simp only [ce, add_sub_cancel_left] at *
    rw [chainLo_small hq hB1 h0 (by omega)] at h2
    rw [chainHi_small hq hB1 h0 (by omega)] at h3 h5
    refine ⟨h0, h4, h2, h3, ?_, ?_⟩
    · by_cases hat : j - i < t
      · have := SG.elo_lt (j - i) h0 hat; rw [e3]; omega
      · have := SG.elo_ge (j - i) (by omega) (by omega); rw [e3]; omega
    · by_cases hsa : s ≤ j - i
      · have := SG.ehi_ge (j - i) hsa (by omega); rw [e3, if_pos hsa] at *; omega
      · have := SG.ehi_lt (j - i) h0 (by omega); rw [e3, if_neg hsa] at *; omega
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [ce, add_sub_cancel_left] at *
    rw [chainLo_small hq hB1 h0 (by omega), chainHi_small hq hB1 h0 (by omega)]
    have hBq : ω.period ≤ B * ω.period := by nlinarith
    refine ⟨⟨h0, by omega, h2, h3⟩, by omega, ?_⟩
    by_cases hsa : s ≤ j - i
    · have := SG.ehi_ge (j - i) hsa (by omega); rw [e3] at h5; rw [if_pos hsa]; omega
    · have := SG.ehi_lt (j - i) h0 (by omega); rw [e3] at h5; rw [if_neg hsa]; omega

/-- **`lem:regroup`, legality for a row outer.**  For a legal ordinary case-(a) mark `ω` with a
nonempty copy and a row `V` of `B` cells, the regrouped mark on `G = V ∘_ω E` is legal. -/
theorem regroup_isLegal_row (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hca : ω.case = .a)
    {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + (0, (j : ℤ)))
    (hvH : vH V = (0, (B : ℤ))) : (regroupMark ω V).IsLegal ∧ (regroupMark ω V).W.Nonempty := by
  have hL : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hord : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  obtain ⟨s, t, hp, SG⟩ := slotGeom_of_legal hL hca
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have hDS := chain_diagSet hL hord hB hV SG
  have hSG := chain_slotGeom SG hB1
  have hM := SlotGeom.mark_isLegal hDS hSG
  have hlow := chain_lowerCopy hL hord hB hV SG
  have hWr := lower_copy_regroup hω hW hord hB hV hvH
  have hlatv : ω.lat (vH V) = (B : ℤ) • ω.v := by
    rw [hvH]; unfold lat; ext <;> simp [content] <;> ring
  have heq : regroupMark ω V = (SlotGeom.mark (translate (-(ω.lat x₀ + (0, minContent ω.E))) (ω.compose V))
      ((B : ℤ) * ω.period) ω.widthZ s ((B : ℤ) * ω.rowShift)
      (chainHi ω.period B ω.rowShift ω.hi)).translate (ω.lat x₀ + (0, minContent ω.E)) := by
    simp only [SlotGeom.mark, SkewGluing.MarkedInner.translate, regroupMark, SkewGluing.MarkedInner.mk.injEq]
    refine ⟨?_, ?_, ?_, hca⟩
    · rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
    · rw [hlow, SkewGluing.translate_translate]
      have := hWr
      simp only [regroupMark] at this
      rw [this]
      congr 1
      ext <;> simp
    · rw [hlatv, MarkedInner.v_eq]
      ext <;> simp [SlotGeom.disp] <;> ring
  rw [heq]
  refine ⟨isLegal_translate _ hM, ?_⟩
  have := SlotGeom.mark_nonempty hDS hSG
  simp only [SkewGluing.MarkedInner.translate_W]
  exact this.image _

end SkewRibbonPeriod
