-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupLegalCol.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupLegalCol.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupLegalCol.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupLegal
import SkewRibbonPeriod.Reduction.RegroupDiagCol

/-!
# Legality of the regrouped mark of a column

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`): the regrouped mark on `G = V_B ∘_ω E` is legal for a column
`V_B` and an ordinary case-(a) mark.

The copies of `E` are spaced by `v - e`; `chain_slotGeom'` gives the slot geometry of period `B q`
and `SlotGeom.mark_isLegal` applies.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewGluing.OrdinaryFold

variable {ω : MarkedInner} {V : Diagram}

/-- The lower copy of a slot-geometry mark is the intersection with its displaced translate. -/
theorem lowerCopy_iff {G : Diagram} {q w τ σ v₁ : ℤ} {lo hi : ℤ → ℤ}
    (hG : DiagSet G 0 (q + w - 1) lo hi) (SG : SlotGeom q w τ σ v₁ lo hi) (z : ℤ × ℤ) :
    z ∈ SlotGeom.lowerCopy G w σ hi ↔ z ∈ G ∧ z + SlotGeom.disp q v₁ ∈ G := by
  obtain ⟨i, j⟩ := z
  have hjk : (i, j) = (i, i + (j - i)) := by ext <;> simp
  have hw := SG.w_pos
  have hwq := SG.w_lt
  have hd : (i, j) + SlotGeom.disp q v₁ = (i + v₁, i + v₁ + (j - i + q)) := by
    ext <;> simp [SlotGeom.disp] <;> ring
  unfold SlotGeom.lowerCopy
  rw [Finset.mem_filter, hd, hjk, hG, hG]
  simp only [content, add_sub_cancel_left]
  have e3 : j - i + q = q + (j - i) := by ring
  rw [e3]
  have e4 : i + (j - i) - i = j - i := by ring
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩
    refine ⟨⟨h0, h1, h2, h3⟩, by omega, by omega, ?_, ?_⟩
    · by_cases hat : j - i < τ
      · have := SG.elo_lt (j - i) h0 hat; omega
      · have := SG.elo_ge (j - i) (by omega) (by omega); omega
    · by_cases hsa : σ ≤ j - i
      · have := SG.ehi_ge (j - i) hsa (by omega); rw [if_pos hsa] at h5; omega
      · have := SG.ehi_lt (j - i) h0 (by omega); rw [if_neg hsa] at h5; omega
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h4', h5, h6⟩
    refine ⟨⟨h0, h1, h2, h3⟩, by omega, ?_⟩
    by_cases hsa : σ ≤ j - i
    · have := SG.ehi_ge (j - i) hsa (by omega); rw [if_pos hsa]; omega
    · have := SG.ehi_lt (j - i) h0 (by omega); rw [if_neg hsa]; omega

theorem lat_col (hos : ω.ordSign = 1) (x₀ : ℤ × ℤ) (B j : ℕ) (hj : j < B) :
    ω.lat (x₀ + ((j : ℤ), 0)) =
      ω.lat (x₀ + (((B : ℤ) - 1), 0)) + ((B - 1 - j : ℕ) : ℤ) • (ω.v - eCell) := by
  have hc : (((B - 1 - j : ℕ)) : ℤ) = (B : ℤ) - 1 - j := by omega
  unfold lat
  rw [hos, hc]
  ext <;> simp [content, eCell] <;> ring

/-- The cells of `ω ∘ V` for an ordinary mark of case (a) and a column `V` of `B` cells. -/
theorem mem_compose_col (hω : ¬ ω.case.IsMixed) (hos : ω.ordSign = 1) {x₀ : ℤ × ℤ} {B : ℕ}
    (hB : 0 < B) (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + ((j : ℤ), 0)) {y : ℤ × ℤ} :
    y ∈ ω.compose V ↔ ∃ m : ℕ, m < B ∧
      y - (ω.lat (x₀ + (((B : ℤ) - 1), 0)) + (m : ℤ) • (ω.v - eCell)) ∈ ω.E := by
  have hVne : V.Nonempty := ⟨x₀, (hV x₀).2 ⟨0, hB, by simp⟩⟩
  rw [mem_compose hVne]
  have hnr : ∀ d, ¬ ω.SameRibbon V d := by
    intro d h
    unfold MarkedInner.SameRibbon at h
    unfold AttachCase.IsMixed at hω
    cases hc : ω.case <;> simp_all
  simp only [hnr, false_and, and_false, mem_translate]
  simp only [exists_false, or_false]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨j, hj, rfl⟩ := (hV d).1 hd
    refine ⟨B - 1 - j, by omega, ?_⟩
    rw [origin_eq_lat hω] at h
    rw [← lat_col hos x₀ B j hj]
    exact h
  · rintro ⟨m, hm, h⟩
    refine ⟨x₀ + (((B - 1 - m : ℕ) : ℤ), 0), (hV _).2 ⟨B - 1 - m, by omega, rfl⟩, ?_⟩
    rw [origin_eq_lat hω, lat_col hos x₀ B (B - 1 - m) (by omega)]
    have : B - 1 - (B - 1 - m) = m := by omega
    rw [this]
    exact h

theorem slot_hcapW (hL : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t)
    (hs : s = ω.widthZ) : ω.hi (ω.widthZ - 1) = ω.hi ω.widthZ := by
  have hw := hL.width_pos
  have h1 := hL.lower_caps_H (hL.attach.1 hc).1
  have h2 := slot_dHi_eq hL hc hp (a := ω.widthZ - 1) (by omega) le_rfl
  rw [if_neg (by omega)] at h2
  omega

theorem chain_diagSet' (hL : ω.IsLegalNonempty) (hord : ¬ ω.case.IsMixed) (hos : ω.ordSign = 1)
    {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + ((j : ℤ), 0))
    {s t : ℤ} (SG : SlotGeom ω.period ω.widthZ t s ω.rowShift ω.lo ω.hi) :
    DiagSet (translate (-(ω.lat (x₀ + (((B : ℤ) - 1), 0)) + (0, minContent ω.E))) (ω.compose V)) 0
      ((B : ℤ) * ω.period + ω.widthZ - 1) (chainLo' ω.period B (ω.rowShift - 1) ω.lo)
      (chainHi' ω.period B s (ω.rowShift - 1) ω.hi) := by
  intro i k
  rw [mem_translate, sub_neg_eq_add, mem_compose_col hord hos hB hV]
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have key := chain_mem_iff' SG (p' := ω.rowShift - 1) (by ring) hB1 k i
  have hcell : ∀ m : ℕ, ((i, i + k) + (ω.lat (x₀ + (((B : ℤ) - 1), 0)) + (0, minContent ω.E)) -
      (ω.lat (x₀ + (((B : ℤ) - 1), 0)) + (m : ℤ) • (ω.v - eCell))) =
      ω.cell (k - m * ω.period) (i - m * (ω.rowShift - 1)) := by
    intro m
    have hv := ω.v_eq
    rw [hv]
    ext <;> simp [cell, eCell] <;> ring
  constructor
  · rintro ⟨j, hj, h⟩
    rw [hcell, hL.mem_E] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact key.mp ⟨j, by positivity, by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    obtain ⟨j, hj0, hjB, h1, h2, h3, h4⟩ := key.mpr h
    refine ⟨j.toNat, by omega, ?_⟩
    have hj : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hj0
    rw [hcell, hL.mem_E, hj]
    exact ⟨h1, h2, by omega, by omega⟩

/-- **`lem:regroup`, legality for a column outer.**  For a legal ordinary case-(a) mark `ω` with a
nonempty copy and a column `V` of `B` cells with top cell `x₀`, the regrouped mark is legal. -/
theorem regroup_isLegal_col (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hca : ω.case = .a)
    {x₀ : ℤ × ℤ} {B : ℕ} (hB : 0 < B)
    (hV : ∀ x, x ∈ V ↔ ∃ j : ℕ, j < B ∧ x = x₀ + ((j : ℤ), 0))
    (hvH : vH V = (1 - (B : ℤ), 1)) : (regroupMark ω V).IsLegal ∧ (regroupMark ω V).W.Nonempty := by
  have hL : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hord : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  have hos : ω.ordSign = 1 := by unfold ordSign; simp [hca]
  obtain ⟨s, t, hp, SG⟩ := slotGeom_of_legal hL hca
  have hB1 : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have hcapW : s = ω.widthZ → ω.hi (ω.widthZ - 1) = ω.hi ω.widthZ :=
    fun hs => slot_hcapW hL hca hp hs
  have hDS := chain_diagSet' hL hord hos hB hV SG
  have hSG := chain_slotGeom' SG (p' := ω.rowShift - 1) (by ring) hB1 hcapW
  have hM := SlotGeom.mark_isLegal hDS hSG
  set u := ω.lat (x₀ + (((B : ℤ) - 1), 0)) + (0, minContent ω.E) with hu
  have hlat : ω.lat (vH V) = SlotGeom.disp ((B : ℤ) * ω.period) ((B : ℤ) * (ω.rowShift - 1) + 1) := by
    rw [hvH]; unfold lat; rw [hos, MarkedInner.v_eq]
    ext <;> simp [content, eCell, SlotGeom.disp, period_eq, rowShift] <;> ring
  have heq : regroupMark ω V = (SlotGeom.mark (translate (-u) (ω.compose V))
      ((B : ℤ) * ω.period) ω.widthZ s ((B : ℤ) * (ω.rowShift - 1) + 1)
      (chainHi' ω.period B s (ω.rowShift - 1) ω.hi)).translate u := by
    simp only [SlotGeom.mark, SkewGluing.MarkedInner.translate, regroupMark,
      SkewGluing.MarkedInner.mk.injEq]
    refine ⟨?_, ?_, ?_, hca⟩
    · rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]
    · ext y
      rw [mem_translate, lowerCopy_iff hDS hSG, Finset.mem_filter, mem_translate, mem_translate,
        ← hlat]
      have e : y - u + ω.lat (vH V) - -u = y + ω.lat (vH V) := by abel
      rw [sub_neg_eq_add, e, sub_add_cancel]
    · rw [hlat]
  rw [heq]
  refine ⟨isLegal_translate _ hM, ?_⟩
  have := SlotGeom.mark_nonempty hDS hSG
  simp only [SkewGluing.MarkedInner.translate_W]
  exact this.image _

end SkewRibbonPeriod
