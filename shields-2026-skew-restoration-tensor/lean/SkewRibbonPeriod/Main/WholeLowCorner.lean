-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/WholeLowCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/WholeLowCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/WholeLowCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeParent
import SkewRibbonPeriod.Reduction.LowCornerHeights
import SkewMarkedFactor.GeneratorSpan

/-!
# The whole-parent structure, in full

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `prop:whole-structure`, `eq:low-corner`).

In the hard domain the two whole cores have `𝒯(g, c)`, the two original parents have `𝒫(g, c)`,
every component of the proper interior of each of the four has span less than `g`, and the corner
function `κ(S) = s_{S^-}` of either parent lies in `ℚ[h_1, …, h_{g-1}]` (`whole_structure`).

The height increment at `k` is `A_k - B_k` (`height_succ_words`), so `𝒫(D, v)`, which fixes the
increments on the open middle and makes the diagonal `v` and `v + D` singletons, fixes the heights
there too (`HasP.hasPHeights`).  The singleton diagonals then cut every component of the corner
below `g` (`lowCorner_of_hasPHeights`), and the component product of `s_{S^-}` has every
Jacobi--Trudi entry of index below `g` (`kappa_mem_smallGens`).

**Differs from the paper's route.**  The paper propagates the component span bound up the factor
chains together with `𝒯`; here it is read off the singleton diagonals, as in
`lowCorner_of_hasPHeights`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- The height increment at `n + 1` is `A_{n+1} - B_{n+1}`. -/
theorem height_succ_words (S : Diagram) (n : ℕ) :
    SkewGluing.height S (minContent S + ((n + 1 : ℕ) : ℤ)) =
      SkewGluing.height S (minContent S + (n : ℤ)) + wordA S ((n + 1 : ℕ) : ℤ) -
        wordB S ((n + 1 : ℕ) : ℤ) := by
  unfold SkewGluing.height wordA wordB bitA bitB
  have e : minContent S + ((n + 1 : ℕ) : ℤ) - 1 = minContent S + n := by push_cast; ring
  rw [e]; ring

/-- `𝒫(D, v)` fixes the heights on the open middle. -/
theorem HasP.hasPHeights {S : Diagram} {D v : ℕ} (h : HasP S D v) : HasPHeights S D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  refine ⟨hS, hvD, hN, ?_, hsing⟩
  set L := span S / D with hL
  have key : ∀ i : ℕ, v + i + D < L * D →
      SkewGluing.height S (minContent S + ((v + i + D : ℕ) : ℤ)) =
        SkewGluing.height S (minContent S + ((v + i : ℕ) : ℤ)) := by
    intro i
    induction i with
    | zero =>
      intro hlt
      have hL2 : 1 < L := by
        by_contra hc
        have : L * D ≤ 1 * D := Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨s0, -⟩ := hsing 0 (by omega)
      obtain ⟨s1, -⟩ := hsing 1 hL2
      rw [isSingletonAt_iff_height] at s0 s1
      simp only [zero_mul, add_zero, one_mul] at s0 s1
      simp only [add_zero]
      rw [s0, s1]
    | succ i ih =>
      intro hlt
      have h1 := ih (by omega)
      have hs1 := height_succ_words S (v + i + D)
      have hs2 := height_succ_words S (v + i)
      have hp := hper (v + i + 1) (by omega) (by omega)
      rw [show v + i + D + 1 = v + i + 1 + D by ring] at hs1
      rw [show v + (i + 1) + D = v + i + 1 + D by ring, show v + (i + 1) = v + i + 1 by ring,
        hs1, hs2, h1]
      linarith
  intro k hk1 hk2
  obtain ⟨i, rfl⟩ : ∃ i, k = v + (i + 1) := ⟨k - v - 1, by omega⟩
  have := key (i + 1) (by omega)
  push_cast at this ⊢
  linarith

/-- `𝒯(D, v)` gives `𝒫(D, v)` on the same diagram. -/
theorem HasT.hasP {S : Diagram} {D v : ℕ} (h : HasT S D v) : HasP S D v := by
  obtain ⟨hS, hvD, hN, hper, hsing⟩ := h
  exact ⟨hS, hvD, hN, fun k a b => by rw [(hper k a b).1, (hper k a b).2], hsing⟩

theorem isSkew_interior {S : Diagram} (hS : IsSkew S) : IsSkew (interior S) :=
  CornerGluing.IsSkew.interior hS

/-- **`eq:low-corner`.**  If every component of the corner has span below `g`, the corner function
`s_{S^-}` lies in `ℚ[h_1, …, h_{g-1}]`. -/
theorem kappa_mem_smallGens {S : Diagram} (hS : IsSkew S) {g : ℕ} (h : LowCorner S g) :
    cellSchur (interior S) ∈ smallGens (g - 1) := by
  have hI := isSkew_interior hS
  rw [cellSchur_eq_prod hI]
  refine Subalgebra.prod_mem _ fun C hC => ?_
  have hCc := isConnectedSkew_component hI hC
  have hlt := h C hC
  obtain ⟨v, hv⟩ := hCc.exists_translate_cells
  have hx : (span C : ℤ) = (cellProfile C).2.xi 0 := by
    have e := congrArg span hv
    rw [span_translate] at e
    rw [e]; exact (cellProfile C).2.span_cells
  refine smallGens_mono (N := ((cellProfile C).2.xi 0).toNat) ?_ (profile_schur_mem _)
  omega

/-- **`prop:whole-structure`.**  In the hard domain the whole cores have `𝒯(g, c)` and the
original parents `𝒫(g, c)`; every component of the proper interior of each has span below `g`;
and the corner function of either parent lies in `ℚ[h_1, …, h_{g-1}]`. -/
theorem whole_structure {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {A B g L r : ℕ} (hd1 : markKind χ.ω = .distinct) (hd2 : markKind χ'.ω = .distinct)
    (hDl : IsLine χ.D) (hCl : IsLine χ'.D) (hpA : c.p = A * g) (hqB : c.q = B * g)
    (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B) (hspan : span F = L * g + r) (hr0 : 0 < r)
    (hrg : r < g) :
    (HasT (coreDiagram F) g r ∧ HasT (coreDiagram H) g r) ∧
      (HasP χ.parent g r ∧ HasP χ'.parent g r) ∧
      (LowCorner (coreDiagram F) g ∧ LowCorner (coreDiagram H) g) ∧
      (LowCorner χ.parent g ∧ LowCorner χ'.parent g) ∧
      (cellSchur (interior χ.parent) ∈ smallGens (g - 1) ∧
        cellSchur (interior χ'.parent) ∈ smallGens (g - 1)) := by
  obtain ⟨hP, hP'⟩ := wholeParentP_both c hd1 hd2 hDl hCl hpA hqB hB2 hcop hspan hr0 hrg
  have hS := connected_of_chart_parent c.minF.1
  have hS' := connected_of_chart_parent c.minH.1
  have core : ∀ {G : Diagram} {ρ : Chart}, ρ.IsProperLegal → ρ.IsChartOf G →
      coreDiagram G = coreDiagram ρ.parent := by
    intro G ρ hρ hρG
    obtain ⟨t, rfl⟩ := hρG
    exact coreDiagram_translate (connected_of_chart_parent hρ) t
  have hT : HasT (coreDiagram F) g r := by
    rw [core c.minF.1 c.minF.2.1]; exact (hasT_coreDiagram_iff hS).mpr hP
  have hT' : HasT (coreDiagram H) g r := by
    rw [core c.minH.1 c.minH.2.1]; exact (hasT_coreDiagram_iff hS').mpr hP'
  have lc : LowCorner χ.parent g := lowCorner_of_hasPHeights hP.hasPHeights hrg
  have lc' : LowCorner χ'.parent g := lowCorner_of_hasPHeights hP'.hasPHeights hrg
  exact ⟨⟨hT, hT'⟩, ⟨hP, hP'⟩,
    ⟨lowCorner_of_hasPHeights hT.hasP.hasPHeights hrg,
      lowCorner_of_hasPHeights hT'.hasP.hasPHeights hrg⟩, ⟨lc, lc'⟩,
    ⟨kappa_mem_smallGens hS.1 lc, kappa_mem_smallGens hS'.1 lc'⟩⟩

end SkewRibbonPeriod
