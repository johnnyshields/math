-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/SeamBandShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/SeamBandShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/SeamBandShape.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.SeamInteriorRows

/-!
# The interior of the source on a seam band

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, `lem:hat-dual`): "At an original source seam, the horizontal step contributes
class `B` and the vertical step class `A`".

On the contents `[m, m + u - 1]` of the seam band `i A`, the interior of the coincident source is a
translate of the full hat of the mark when the step of the outer at `i` has bit `0`, and a
translate of the mark `W` when it has bit `1`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Coincident.Hat Finset

/-- The step bits of a connected outer are `0` or `1` at an internal index. -/
theorem wordA_zero_or_one {D : Diagram} (hD : IsConnectedSkew D) {i : ℕ} (hi1 : 1 ≤ i)
    (him : i < span D) : wordA D (i : ℤ) = 0 ∨ wordA D (i : ℤ) = 1 := by
  have hs := isConnectedSkew_iff_diagonal.mp hD
  have hsp := span_eq_of_isConnectedSkew hD
  have k1 : minContent D + (i : ℤ) ∈ contents D := hs.mem_contents_iff.mpr (by omega)
  have k2 : minContent D + (i : ℤ) - 1 ∈ contents D := hs.mem_contents_iff.mpr (by omega)
  have := (hs.2.2.2.1 _ k1 k2).1
  unfold wordA
  simpa using this

/-- **The interior window of a seam band.** -/
theorem seam_interior_window {S : Diagram} {χS : Chart} {A g u : ℕ}
    (hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) u (span χS.D)) (hug : u < g) (hA : 0 < A)
    (hu : 0 < u) {i : ℕ} (hi1 : 1 ≤ i) (him : i < span χS.D) :
    ∃ V : ℤ × ℤ, ∀ z : ℤ × ℤ,
      (z ∈ interior S ∧ minContent S + (((i * A) * g : ℕ) : ℤ) ≤ content z ∧
        content z ≤ minContent S + (((i * A) * g : ℕ) : ℤ) + u - 1) ↔
      z - V ∈ (if wordA χS.D (i : ℤ) = 0 then hatMarkWindow χS.ω else χS.ω.W) := by
  obtain ⟨V, hV, hmem⟩ := seam_window_mem hcf hug hA hi1 him
  have hD : IsConnectedSkew χS.D := hcf.minimal.1.1
  have hb := wordA_zero_or_one hD hi1 him
  have hω : χS.ω.IsLegal := hcf.minimal.1.2.2.2
  have hwu : χS.ω.width = u := hcf.width
  have hW : χS.ω.W.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : χS.ω.width = 0 := by simp [MarkedInner.width, span, contents, h]
    omega
  have hl : χS.ω.IsLegalNonempty := ⟨hω, hW⟩
  have hc : χS.ω.case = .a := hcf.case_a
  have hwz : χS.ω.widthZ = (u : ℤ) := by unfold MarkedInner.widthZ; rw [hwu]
  refine ⟨V, fun z => ?_⟩
  set m := minContent S + (((i * A) * g : ℕ) : ℤ) with hm
  obtain ⟨a, r, hzr⟩ : ∃ a r, z - V = χS.ω.cell a r := χS.ω.exists_cell _
  have hca : content z - content V = minContent χS.ω.E + a := by
    rw [← content_sub, hzr, content_cell]
  have hze : z + eCell - V = χS.ω.cell a (r + 1) := by
    rw [← cell_add_e, ← hzr]; abel
  have hcz : content (z + eCell) = content z := content_eCell_add z
  have hintm : z ∈ interior S ↔ z ∈ S ∧ z + eCell ∈ S := by
    unfold interior; rw [Finset.mem_filter]
  have hb1 : ¬ wordA χS.D (i : ℤ) = 0 → wordA χS.D (i : ℤ) = 1 := fun h => hb.resolve_left h
  by_cases hb0 : wordA χS.D (i : ℤ) = 0
  · rw [if_pos hb0, hzr, hintm]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have ha0 : 0 ≤ a := by omega
      have ha1 : a ≤ χS.ω.widthZ - 1 := by omega
      have e1 := (hmem z (by omega) (by omega)).mp h1
      have e2 := (hmem (z + eCell) (by omega) (by omega)).mp h2
      rw [hb0, zero_smul, sub_zero, hzr] at e1
      rw [hb0, zero_smul, sub_zero, hze] at e2
      exact (rows_union_hat hl hc ha0 ha1).mp ⟨e1, e2⟩
    · intro hY
      have hr := (mem_hatMarkWindow hl hc).mp hY
      obtain ⟨ha0, ha1, -, -⟩ := hr
      have := (rows_union_hat hl hc ha0 ha1).mpr hY
      refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
      · rw [hmem z (by omega) (by omega), hb0, zero_smul, sub_zero, hzr]; exact this.1
      · rw [hmem (z + eCell) (by omega) (by omega), hb0, zero_smul, sub_zero, hze]; exact this.2
  · rw [if_neg hb0, hzr, hintm]
    have hb1' := hb1 hb0
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have ha0 : 0 ≤ a := by omega
      have ha1 : a ≤ χS.ω.widthZ - 1 := by omega
      have e1 := (hmem z (by omega) (by omega)).mp h1
      have e2 := (hmem (z + eCell) (by omega) (by omega)).mp h2
      rw [hb1', one_smul, hzr] at e1
      rw [hb1', one_smul, hze] at e2
      exact (rows_union_W hl hc ha0 ha1).mp ⟨e1, e2⟩
    · intro hY
      have hr := (hl.mem_W).mp hY
      obtain ⟨ha0, ha1, -⟩ := hr
      have := (rows_union_W hl hc ha0 ha1).mpr hY
      refine ⟨⟨?_, ?_⟩, by omega, by omega⟩
      · rw [hmem z (by omega) (by omega), hb1', one_smul, hzr]; exact this.1
      · rw [hmem (z + eCell) (by omega) (by omega), hb1', one_smul, hze]; exact this.2

end SkewRibbonPeriod
