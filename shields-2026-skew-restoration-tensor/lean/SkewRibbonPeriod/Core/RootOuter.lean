-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/RootOuter.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/RootOuter.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/RootOuter.lean (dependency closure of the cell admission)
import SkewGluing.OrdinaryFold.Realize

/-!
# The root of a slot form, with its outer

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`SlotWords.exists_root_outer` is `SkewGluing.OrdinaryFold.SlotWords.exists_root` with the extra
conclusion that the outer of the chart is the diagram `fromBits M (outerWord A g τ)
(outerWord B g σ)` read from the slots of the words.  The construction is the same.

Sorry-free.
-/

namespace SkewGluing
namespace OrdinaryFold

open OrdinaryDrift

variable {A B A0 B0 : ℕ → ℤ} {N g M wg τ σ : ℕ}

namespace SlotWords

theorem exists_root_outer (h : SlotWords A B A0 B0 N g M wg τ σ) {F : Diagram}
    (hF : IsConnectedSkew F) (hspF : span F = N)
    (hFA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F k = A k)
    (hFB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F k = B k) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ χ.ω.case = .a ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = wg ∧
      χ.D = fromBits M (outerWord A g τ) (outerWord B g σ) := by
  have hN := h.N_eq
  have hM2 := h.M_ge
  have hwg := h.wg_lt
  have hwg1 := h.wg_pos
  have hτ := h.τ_lt
  have hσ := h.σ_le
  have hσ1 := h.σ_pos
  have hg2 : 2 ≤ g := by omega
  set AG := innerA A0 g τ with hAG
  set BG := innerB B0 g wg σ with hBG
  have hbd := h.isBitData_inner
  have hsw : heightWord AG BG wg = 1 := by
    rw [h.height_first hwg]; exact h.pinch_wg
  have hsq : heightWord AG BG (g - 1) = 1 := by
    rw [h.height_first (by omega)]; exact h.pinch_g
  have hpos : ∀ r, r < wg → 1 + (if σ ≤ r then 1 else 0) ≤ heightWord AG BG r := by
    intro r hr
    rw [h.height_first (by omega)]
    exact h.pos r hr
  have sg := slotGeom_of_generic hwg1 hwg hτ hσ1 hσ h.delta h.rho hbd hsw hsq hpos h.A_wg h.B_zero
  set v₁ := A0 τ - ∑ j ∈ Finset.range g, A0 j with hv₁
  set Gd := fromBits (g + wg) AG BG with hGd
  have hG : DiagSet Gd 0 ((g : ℤ) + wg - 1) (loZ AG) (loZ BG) := by
    have := diagSet_fromBits hbd
    have e1 : ((g + wg : ℕ) : ℤ) - 1 = (g : ℤ) + wg - 1 := by push_cast; ring
    rw [e1] at this
    exact this
  set ω := SlotGeom.mark Gd (g : ℤ) (wg : ℤ) (σ : ℤ) v₁ (loZ BG) with hω
  have hleg : ω.IsLegal := SlotGeom.mark_isLegal hG sg
  have hnon : ω.W.Nonempty := SlotGeom.mark_nonempty hG sg
  have hmf : MarkFacts ω AG BG g wg τ σ := by
    refine ⟨⟨hleg, hnon⟩, rfl, SlotGeom.mark_phases hG sg, SlotGeom.mark_period, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact SlotGeom.mark_width hG sg
    · exact hG.minContent_eq sg.shape
    · intro a ha
      have := SlotGeom.mark_lo hG sg (a := (a : ℤ)) (by omega) (by omega)
      rw [this, loZ_natCast]
    · intro a ha
      have := SlotGeom.mark_hi hG sg (a := (a : ℤ)) (by omega) (by omega)
      rw [this, loZ_natCast]
    · intro z hz
      have hW := SlotGeom.diagSet_lowerCopy hG sg.w_pos sg.w_lt (σ := (σ : ℤ))
        (hi := loZ BG)
      have hmin : minContent ω.E = 0 := hG.minContent_eq sg.shape
      rw [hmin, zero_add]
      change diagLo (SlotGeom.lowerCopy Gd (wg : ℤ) (σ : ℤ) (loZ BG)) (z : ℤ) = ω.lo z
      rw [hW.diagLo_eq (SlotGeom.shape_lowerCopy sg) (by omega) (by omega)]
      rw [SlotGeom.mark_lo hG sg (by omega) (by omega)]
    · intro z hz
      have hW := SlotGeom.diagSet_lowerCopy hG sg.w_pos sg.w_lt (σ := (σ : ℤ))
        (hi := loZ BG)
      have hmin : minContent ω.E = 0 := hG.minContent_eq sg.shape
      rw [hmin, zero_add]
      change diagHi (SlotGeom.lowerCopy Gd (wg : ℤ) (σ : ℤ) (loZ BG)) (z : ℤ) = ω.hi z -
        if σ ≤ z then 1 else 0
      rw [hW.diagHi_eq (SlotGeom.shape_lowerCopy sg) (by omega) (by omega)]
      rw [SlotGeom.mark_hi hG sg (by omega) (by omega)]
      unfold SlotGeom.hiW
      simp only [Nat.cast_le]
  -- the outer
  have hDbd := h.isBitData_outer
  set Dd := fromBits M (outerWord A g τ) (outerWord B g σ) with hDd
  have hDcs : IsConnectedSkew Dd := isConnectedSkew_fromBits hDbd
  have hm0 : minContent Dd = 0 := minContent_fromBits hDbd
  have hM : maxContent Dd = (M : ℤ) - 1 := maxContent_fromBits hDbd
  have hspD : span Dd = M := span_fromBits hDbd
  have hAD : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ M → bitA Dd j = A (j * g + τ) := by
    intro j hj1 hj2
    have := bitA_fromBits hDbd hj1 (by omega)
    rw [hm0, zero_add] at this
    exact this
  have hBD : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ M → bitB Dd j = B (j * g + σ) := by
    intro j hj1 hj2
    have := bitB_fromBits hDbd hj1 (by omega)
    rw [hm0, zero_add] at this
    exact this
  have hspan : (span (ω.compose Dd) : ℤ) = N := by
    rw [MarkedInner.span_compose hDcs hleg, hspD, SlotGeom.mark_period (G := Gd) (q := (g : ℤ))
      (w := (wg : ℤ)) (σ := (σ : ℤ)) (v₁ := v₁) (hi := loZ BG)]
    have := SlotGeom.mark_width hG sg
    rw [hN]
    push_cast
    have e : ((ω.width : ℕ) : ℤ) = wg := this
    rw [e]
  have hcsF' : IsConnectedSkew (ω.compose Dd) := hleg.isConnectedSkew_compose hDcs
  have hwA := h.wordA_compose hAG hmf hDcs hm0 hM hAD hspan
  have hwB := h.wordB_compose hBG hmf hDcs hm0 hM hBD hspan
  have hspN : span (ω.compose Dd) = N := by exact_mod_cast hspan
  obtain ⟨t, ht⟩ := eq_translate_of_bits hcsF' hF (by rw [hspN, hspF])
    (fun k hk1 hk2 => by
      have e1 := hwA k hk1 (by omega)
      have e2 := hFA k hk1 (by omega)
      unfold wordA at e1 e2
      rw [e1, e2])
    (fun k hk1 hk2 => by
      have e1 := hwB k hk1 (by omega)
      have e2 := hFB k hk1 (by omega)
      unfold wordB at e1 e2
      rw [e1, e2])
  refine ⟨⟨Dd, ω⟩, ⟨hDcs, ?_, ?_, hleg⟩, ⟨t, ht⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change 2 ≤ Dd.card
    have h1 : span Dd ≤ Dd.card := Finset.card_image_le
    omega
  · change 2 ≤ Gd.card
    have h1 : span Gd ≤ Gd.card := Finset.card_image_le
    have h2 : span Gd = g + wg := span_fromBits hbd
    omega
  · exact SlotGeom.mark_period
  · rfl
  · exact hnon
  · have := SlotGeom.mark_width hG sg
    exact_mod_cast this
  · rfl

end SlotWords

end OrdinaryFold
end SkewGluing
