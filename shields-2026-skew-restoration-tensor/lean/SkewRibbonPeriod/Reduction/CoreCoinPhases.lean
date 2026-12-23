-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreCoinPhases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreCoinPhases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreCoinPhases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreCoinFull

/-!
# The core chart of a coincident mark keeps its phases

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Core construction retains the two phase
positions".

`SlotWords.exists_root_outer_phases` is `SlotWords.exists_root_outer` with the phases `(σ, τ)` of
the constructed mark exposed, and `core_chart_coin_phases` is `core_chart_coin_full` with the phases
`(s, t)` of the original mark carried to the core chart.  The constructions are the same.

Sorry-free.
-/

namespace SkewGluing
namespace OrdinaryFold

open OrdinaryDrift

variable {A B A0 B0 : ℕ → ℤ} {N g M wg τ σ : ℕ}

namespace SlotWords

theorem exists_root_outer_phases (h : SlotWords A B A0 B0 N g M wg τ σ) {F : Diagram}
    (hF : IsConnectedSkew F) (hspF : span F = N)
    (hFA : ∀ k : ℕ, 1 ≤ k → k < N → wordA F k = A k)
    (hFB : ∀ k : ℕ, 1 ≤ k → k < N → wordB F k = B k) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = g ∧ χ.ω.case = .a ∧
      χ.ω.W.Nonempty ∧ χ.ω.width = wg ∧
      χ.D = fromBits M (outerWord A g τ) (outerWord B g σ) ∧ χ.ω.IsPhases σ τ := by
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
  refine ⟨⟨Dd, ω⟩, ⟨hDcs, ?_, ?_, hleg⟩, ⟨t, ht⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · exact hmf.phases

end SlotWords

end OrdinaryFold
end SkewGluing

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem core_chart_coin_phases (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s = t) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .a ∧ χ.ω.W.Nonempty ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u (coreDiagram D)) ∧ χ.ω.IsPhases s t := by
  obtain ⟨A0, B0, hsw⟩ := core_slotWords_coin hl hD hD2 hca hph hst
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hsw.exists_root_outer_phases
    (F := coreDiagram (ω.compose D)) (coreDiagram_isConnectedSkew hP) (span_coreDiagram hP)
    (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
    (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.period = (ω.period.toNat : ℤ) := by rw [h3]
    rw [← hpc]; exact this
  have hDC : IsConnectedSkew (coreDiagram D) := coreDiagram_isConnectedSkew hD
  have hspC := span_coreDiagram hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have ht : ((t.toNat : ℕ) : ℤ) = t := by omega
  have hsd : ((s.toNat : ℕ) : ℤ) = s := by omega
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hN := hl.span_compose_nat hD
  have hspD := span_eq_of_isConnectedSkew hD
  obtain ⟨hWlo, hWhi⟩ := hWlo_hWhi hl hca hph
  have hbnd : ∀ k : ℕ, 1 ≤ k → k < span D → 1 ≤ k * ω.period.toNat + t.toNat ∧
      1 ≤ k * ω.period.toNat + s.toNat ∧
      k * ω.period.toNat + t.toNat < span (ω.compose D) ∧
      k * ω.period.toNat + s.toNat < span (ω.compose D) ∧
      (k * ω.period.toNat + t.toNat) % ω.period.toNat = t.toNat ∧
      (k * ω.period.toNat + s.toNat) % ω.period.toNat = s.toNat := by
    intro k h1 h2
    have hkp : (k + 1) * ω.period.toNat ≤ span D * ω.period.toNat :=
      Nat.mul_le_mul_right _ h2
    have hwp := hl.width_lt_period
    have hcp := hl.1.period_toNat_cast
    have hk1 : 1 * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ h1
    have ht' : t.toNat < ω.period.toNat := by omega
    have hs' : s.toNat < ω.period.toNat := by omega
    refine ⟨by omega, by omega, by nlinarith, by nlinarith, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs']
  have hsA : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordA (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = wordA D (k : ℤ) := by
    intro k h1 h2
    have := hl.wordA_slot hD hca hph hWlo (J := minContent D + k) (by omega) (by omega)
    have e : ((minContent D + k - minContent D) * ω.period + t) =
        ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) := by
      push_cast; rw [hl.1.period_toNat_cast, ht]; ring
    rw [e] at this; exact this
  have hsB : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordB (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = wordB D (k : ℤ) := by
    intro k h1 h2
    have := hl.wordB_slot hD hca hph hWhi (J := minContent D + k) (by omega) (by omega)
    have e : ((minContent D + k - minContent D) * ω.period + s) =
        ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) := by
      push_cast; rw [hl.1.period_toNat_cast, hsd]; ring
    rw [e] at this; exact this
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u (coreDiagram D) := by
    have hbd := hsw.isBitData_outer
    have hDc := isConnectedSkew_fromBits hbd
    have hspO := span_fromBits hbd
    obtain ⟨v, hv⟩ := eq_translate_of_bits hDC hDc (by rw [hspO, hspC])
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by rw [hspC] at hk2; exact hk2
        have e1 : bitA (coreDiagram D) (minContent (coreDiagram D) + k) =
            wordA (coreDiagram D) (k : ℤ) := rfl
        rw [e1, bitA_fromBits hbd hk1 (by rw [hspC] at hk2; exact hk2),
          wordA_coreDiagram hD hk1 hk2']
        change coreA D k = coreA (ω.compose D) (k * ω.period.toNat + t.toNat)
        obtain ⟨b1, -, b2, -, b4, -⟩ := hbnd k hk1 hk2'
        change max (wordA D (k : ℤ) - wordB D (k : ℤ)) 0 =
          max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0
        have hB' : wordB (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) =
            wordB D (k : ℤ) := by
          have := hsB k hk1 hk2'
          have hse : s.toNat = t.toNat := by omega
          rwa [hse] at this
        rw [hB', hsA k hk1 hk2'])
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by rw [hspC] at hk2; exact hk2
        have e1 : bitB (coreDiagram D) (minContent (coreDiagram D) + k) =
            wordB (coreDiagram D) (k : ℤ) := rfl
        rw [e1, bitB_fromBits hbd hk1 (by rw [hspC] at hk2; exact hk2),
          wordB_coreDiagram hD hk1 hk2']
        change coreB D k = coreB (ω.compose D) (k * ω.period.toNat + s.toNat)
        obtain ⟨-, b1, -, b3, -, b5⟩ := hbnd k hk1 hk2'
        change max (wordB D (k : ℤ) - wordA D (k : ℤ)) 0 =
          max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0
        have hA' : wordA (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) =
            wordA D (k : ℤ) := by
          have := hsA k hk1 hk2'
          have hse : s.toNat = t.toNat := by omega
          rwa [← hse] at this
        rw [hsB k hk1 hk2', hA'])
    rw [h7]
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  refine ⟨χ, h1, h2, hper, h4, h5, h6, ?_, ⟨u, hu⟩, ?_⟩
  · obtain ⟨t', ht'⟩ := h2
    exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper h6 (by rw [hu, span_translate, hspC]) ⟨t', ht'⟩
  · have e1 : ((s.toNat : ℕ) : ℤ) = s := by omega
    have e2 : ((t.toNat : ℕ) : ℤ) = t := by omega
    rw [← e1, ← e2]
    exact h8

end SkewRibbonPeriod
