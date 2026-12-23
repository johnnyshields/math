/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/ChartHeads.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ChartPrivate
import SkewRestorationClock.Ribbon.CapSuffix
import SkewRestorationClock.Ribbon.HeadFlags

/-!
# The heads of the source of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:cap-table`, `eq:ports`): for a proper legal chart with ribbon
outer `D` of length `M` and the source words `X`, `Y` of `PF.cells`, there are an attachment type
`cs`, phases `s, t ≤ w` and base lists `R, C ⊆ [0, w]` (the head at the outer bits `(1, 1)`) such that
the head `j` is `slotHead cs s t R C (X_D j) (Y_D j)`: the initial head at `(0, 1)`, the terminal head at
`(1, 0)`, and every internal head `1 ≤ j < M` is the neutral head `Z_0` or `Z_1`, since a ribbon has
all heights one, so `X_D j = Y_D j` (`chart_heads`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

theorem slotHead_subset {cs : AttachCase} {s t w : ℕ} (hs : s ≤ w) (ht : t ≤ w) {R₀ C₀ : Finset ℕ}
    (hR : R₀ ⊆ Finset.range (w + 1)) (hC : C₀ ⊆ Finset.range (w + 1)) (x y : ℤ) :
    (slotHead cs s t R₀ C₀ x y).1 ⊆ Finset.range (w + 1) ∧
      (slotHead cs s t R₀ C₀ x y).2 ⊆ Finset.range (w + 1) := by
  constructor
  · intro r hr
    simp only [slotHead, Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · exact hR h
    · have := rowSlots_le hs ht h; simp; omega
  · intro r hr
    simp only [slotHead, Finset.mem_union, Finset.mem_filter] at hr
    rcases hr with ⟨h, -⟩ | ⟨h, -⟩
    · exact hC h
    · have := colSlots_le hs ht h; simp; omega

/-- **The heads of a ribbon chart.** -/
theorem chart_heads {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) :
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), s ≤ χ.ω.width ∧ t ≤ χ.ω.width ∧
      IsBase cs s t R C ∧ (s ≠ t ∨ ¬ cs.IsMixed) ∧ R ⊆ Finset.range (χ.ω.width + 1) ∧
      C ⊆ Finset.range (χ.ω.width + 1) ∧ diagramVariesSet PF.cells p = portSlots cs s t ∧
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
      headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width (span χ.D) = slotHead cs s t R C 1 0 ∧
      (∀ j, 1 ≤ j → j < span χ.D →
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
        headLists (wordX PF.cells) (wordY PF.cells) p χ.ω.width j = slotHead cs s t R C 1 1) := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hB := PF.isConnectedSkew_cells
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hN : span PF.cells = span χ.D * p + χ.ω.width := by rw [Prof.span_cells]; exact hspanP
  have hV := varies_le_two_of_chartOf hχ hF hB v hFeq
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, rfl⟩ := hF
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1)
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells v (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  obtain ⟨-, χ', h1, h2, h3, h4, hDM, -, -, -, -, -, hf3, -, s, t, hph, hs, ht, hset, hports⟩ :=
    prop_two_slots hB hp hM hw hN hV
  set w := χ.ω.width with hww
  have hcw := closedWord_wordX_wordY hB
  have hmix : s ≠ t ∨ ¬ χ'.ω.case.IsMixed := by
    obtain ⟨⟨-, -, -, -⟩, -, -, hm, -, -⟩ := MarkedInner.HasPhases.facts h1.2.2.2 hph
    by_cases hc : χ'.ω.case.IsMixed
    · exact Or.inl (by have := hm hc; omega)
    · exact Or.inr hc
  have hpb : ∀ j, j ≤ span χ.D → j * p + w ≤ span PF.cells := fun j hj => by
    have : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hj
    omega
  have hrep : ∀ j, j ≤ span χ.D → ∀ r, r ≤ w →
      (r ∉ rowSlots χ'.ω.case s t → wordX PF.cells (j * p + r) = wordX PF.cells r) ∧
      (r ∉ colSlots χ'.ω.case s t → wordY PF.cells (j * p + r) = wordY PF.cells r) := by
    intro j hj r hr
    have hmod : (j * p + r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have key : ∀ ℓ : Label, (ℓ, r) ∉ portSlots χ'.ω.case s t →
        word (wordX PF.cells) (wordY PF.cells) ℓ (j * p + r) =
          word (wordX PF.cells) (wordY PF.cells) ℓ r := by
      intro ℓ hℓ
      have hnv : ¬ Varies (span PF.cells) p (wordX PF.cells) (wordY PF.cells) ℓ r := fun hv => hℓ (by
        rw [← hset]; exact mem_variesSet.mpr ⟨by omega, hv⟩)
      exact not_varies_iff.mp hnv (j * p + r) r (by have := hpb j hj; omega) (by omega) hmod
        (Nat.mod_eq_of_lt (by omega))
    exact ⟨fun h => key .X (by rwa [← mem_rowSlots_iff]), fun h => key .Y (by
      rwa [← mem_colSlots_iff])⟩
  have h0 : PortEquations χ'.ω.case (wordX PF.cells) (wordY PF.cells) p s t 0 0 1 := by
    have := hports 0 (by omega)
    simpa [wordX_zero, wordY_zero] using this
  have hMp : PortEquations χ'.ω.case (wordX PF.cells) (wordY PF.cells) p s t (span χ.D) 1 0 := by
    have := hports (span χ.D) le_rfl
    have e1 := wordX_span h1.1
    have e2 := wordY_span h1.1
    rw [hDM] at e1 e2
    rwa [e1, e2] at this
  obtain ⟨hb, hI, hT⟩ := endHeads_eq (cs := χ'.ω.case) (M := span χ.D) hs ht hmix
    (fun j hj r hr => hrep j (by rcases hj with rfl | rfl <;> omega) r hr) h0 hMp
  set R := (slotHead χ'.ω.case s t (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
    (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 1 1).1 with hR
  set C := (slotHead χ'.ω.case s t (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
    (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 1 1).2 with hC
  have hRC : slotHead χ'.ω.case s t R C = slotHead χ'.ω.case s t
      (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1
      (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2 := by
    funext x y
    exact slotHead_slotHead χ'.ω.case s t _ _ 1 1 x y
  have hsub := slotHead_subset (cs := χ'.ω.case) (w := w) hs ht (R₀ := (headLists (wordX PF.cells) (wordY PF.cells) p w 0).1)
    (C₀ := (headLists (wordX PF.cells) (wordY PF.cells) p w 0).2) (by
      intro r hr; simp only [headLists, Finset.mem_filter] at hr; exact hr.1) (by
      intro r hr; simp only [headLists, Finset.mem_filter] at hr; exact hr.1) 1 1
  refine ⟨χ'.ω.case, s, t, R, C, hs, ht, hb, hmix, hsub.1, hsub.2, hset, hI, hT, fun j hj1 hj2 => ?_⟩
  -- internal heads are neutral
  have hx := blockHead_eq (cs := χ'.ω.case) (j := j) (x := wordX χ'.D j) (y := wordY χ'.D j) hs ht
    hmix (hrep j hj2.le) (hports j hj2.le)
  rw [← hRC] at hx
  -- the outer bits are equal and binary
  have hh : ∀ k, k < span χ.D → heightB χ'.D k = 1 := fun k hk => by
    rw [(hf3 k hk).1, hhF _ (by
      have := Nat.mul_le_mul_right p (show k + 1 ≤ span χ.D by omega)
      rw [hspanP]; nlinarith), ← (hfacts k hk).1]
    exact hD.2 k hk
  have hxy : wordX χ'.D j = wordY χ'.D j := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have e1 := hh k (by omega)
    have e2 := hh (k + 1) hj2
    have e3 := wordHeight_succ (wordX χ'.D) (wordY χ'.D) k
    change heightB χ'.D (k + 1) = _ at e2
    change heightB χ'.D k = _ at e1
    unfold heightB at e1 e2
    omega
  have hbin := (closedWord_wordX_wordY h1.1).binary_le (k := j) (by rw [hDM]; exact hj2.le)
  rcases hbin.1 with h | h
  · left; rw [hx, h, ← hxy, h]
  · right; rw [hx, h, ← hxy, h]

end SkewRestorationClock.Ribbon
