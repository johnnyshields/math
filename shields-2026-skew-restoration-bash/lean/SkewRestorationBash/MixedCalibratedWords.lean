/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedMarkLegality
import SkewGluing.Decoder
import SkewGluing.Local.ComposeD

/-!
# Closed words of the calibrated mixed inner

The two end windows of case (d) have different column flags.  The lower tail
inserts its actual column at `s`; the upper tail deletes its actual column at
`t`.  The two pins, including an empty tail at either pin, are read separately.
Case (c) uses the opposite directed read, not the same exceptional word.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewRibbonPeriod (indicator)

private def prefixLo (Y : Finset ℤ) (a : ℤ) : ℤ := 1 - ((Y.filter (· ≤ a)).card : ℤ)
private def prefixHi (X : Finset ℤ) (a : ℤ) : ℤ := -(↑(X.filter (· ≤ a)).card : ℤ)

private theorem prefixLo_step (Y : Finset ℤ) (a : ℤ) :
    prefixLo Y (a - 1) - prefixLo Y a = indicator Y a := by
  have h := SkewRibbonPeriod.card_filter_le_step Y a
  unfold prefixLo
  omega

private theorem prefixHi_step (X : Finset ℤ) (a : ℤ) :
    prefixHi X (a - 1) - prefixHi X a = indicator X a := by
  have h := SkewRibbonPeriod.card_filter_le_step X a
  unfold prefixHi
  omega

private theorem mem_flag_cell {w : ℕ} {X Y : Finset ℤ} (a i : ℤ) :
    (i, i + a) ∈ mixedFlagCells w X Y ↔ 0 ≤ a ∧ a < w ∧ prefixLo Y a ≤ i ∧ i ≤ prefixHi X a := by
  change (i, i + a) ∈ mixedIntervalCells w (prefixLo Y) (prefixHi X) ↔ _
  simp only [mixedIntervalCells, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, j, hj, rfl, he⟩
    have : b = a := by omega
    subst b
    exact ⟨hb.1, hb.2, hj.1, hj.2⟩
  · rintro ⟨h0, hw, hlo, hhi⟩
    exact ⟨a, ⟨h0, hw⟩, i, ⟨hlo, hhi⟩, rfl, rfl⟩

private theorem flag_diags {w : ℕ} {X Y : Finset ℤ} (h : MixedMarkedFlagProfile X Y w)
    {a : ℤ} (h0 : 0 ≤ a) (ha : a < w) :
    diagLo (mixedFlagCells w X Y) a = prefixLo Y a ∧
    diagHi (mixedFlagCells w X Y) a = prefixHi X a := by
  have hpos := h.positive a h0 ha
  have hle : prefixLo Y a ≤ prefixHi X a := by
    unfold SkewRibbonPeriod.height at hpos
    unfold prefixLo prefixHi
    omega
  constructor
  · exact diagLo_eq_of ((mem_flag_cell a _).mpr ⟨h0, ha, le_rfl, hle⟩)
      (fun i hi => ((mem_flag_cell a i).mp hi).2.2.1)
  · exact diagHi_eq_of ((mem_flag_cell a _).mpr ⟨h0, ha, hle, le_rfl⟩)
      (fun i hi => ((mem_flag_cell a i).mp hi).2.2.2)

private theorem min_flag_cells {w : ℕ} {X Y : Finset ℤ}
    (h : MixedMarkedFlagProfile X Y w) (hw : 0 < w) :
    minContent (mixedFlagCells w X Y) = 0 := by
  have hpos := h.positive 0 le_rfl (by exact_mod_cast hw)
  have hle : prefixLo Y 0 ≤ prefixHi X 0 := by
    unfold SkewRibbonPeriod.height at hpos
    unfold prefixLo prefixHi
    omega
  have hmem : (prefixLo Y 0, prefixLo Y 0 + 0) ∈ mixedFlagCells w X Y :=
    (mem_flag_cell 0 _).mpr ⟨le_rfl, by exact_mod_cast hw, le_rfl, hle⟩
  have he : (0 : ℤ) ∈ contents (mixedFlagCells w X Y) :=
    mem_contents_iff.mpr ⟨prefixLo Y 0, hmem⟩
  apply le_antisymm (minContent_le he)
  obtain ⟨i, hi⟩ := mem_contents_iff.mp (minContent_mem ⟨_, hmem⟩)
  exact ((mem_flag_cell _ i).mp hi).1

private theorem step_ge_indicator (a s : ℤ) :
    (if s ≤ a then (1 : ℤ) else 0) - (if s ≤ a - 1 then 1 else 0) =
      (if a = s then 1 else 0) := by
  split_ifs <;> omega

private theorem step_lt_indicator (a t : ℤ) :
    (if a < t then (1 : ℤ) else 0) - (if a - 1 < t then 1 else 0) =
      -(if a = t then 1 else 0) := by
  split_ifs <;> omega

/-- The native closed steps of a legal case-(d) inner obtained from the actual marked
and private flag profiles.  The formula is independent of any mate or Schur identity. -/
theorem mixed_d_inner_word_atlas {ω : MarkedInner} {p w : ℕ} {s t : ℤ}
    {X Y U V : Finset ℤ}
    (hω : ω.IsLegalNonempty) (hd : ω.case = .d) (hph : ω.IsPhases s t)
    (hp : ω.period = p) (hw : ω.width = w)
    (hMark : MixedMarkedFlagProfile X Y w)
    (hPriv : MixedMarkedFlagProfile U V (p - w : ℕ))
    (hW : ω.W = mixedFlagCells w X Y)
    {v : ℤ × ℤ} (hv : content v = w)
    (hV : ∀ x, (x ∈ ω.E ∧ (w : ℤ) ≤ content x ∧ content x < p) ↔
      x ∈ translate v (mixedFlagCells (p - w) U V)) :
    (∀ r : ℤ, 0 < r → r < w →
      Xw ω.E r = indicator X r ∧ Yw ω.E r = indicator Y r + (if r = s then 1 else 0)) ∧
    (Xw ω.E w = 1 ∧ Yw ω.E w = (if s = (w : ℤ) then 1 else 0)) ∧
    (∀ r : ℤ, (w : ℤ) < r → r < p →
      Xw ω.E r = indicator U (r - w) ∧ Yw ω.E r = indicator V (r - w)) ∧
    (Xw ω.E p = 0 ∧ Yw ω.E p = (if 0 < t then 1 else 0)) ∧
    (∀ r : ℤ, 0 < r → r < w →
      Xw ω.E ((p : ℤ) + r) = indicator X r ∧
      Yw ω.E ((p : ℤ) + r) = indicator Y r - (if r = t then 1 else 0)) := by
  have hwz : ω.widthZ = (w : ℤ) := by unfold widthZ; rw [hw]
  have hw0 : (0 : ℤ) < w := by have := hω.width_pos; omega
  have hpw : (w : ℤ) < p := by simpa only [hp, hwz] using hω.width_lt_period
  have hspan : (span ω.E : ℤ) = (p : ℤ) + w := by simpa only [hp, hwz] using hω.span_eq
  have hmin : minContent ω.E = 0 := by
    rw [← hω.minContent_W, hW, min_flag_cells hMark (by exact_mod_cast hw0)]
  have hs : s ≤ (w : ℤ) := hph.2.1.trans_eq hwz
  have ht : 0 ≤ t := hph.2.2.1
  have hts : t < s := hω.phases_lt (Or.inr hd) hph
  have hD (a : ℤ) (ha : 0 ≤ a) (haw : a < w) :
      ω.lo a = prefixLo Y a - (if s ≤ a then 1 else 0) ∧
      ω.hi a = prefixHi X a ∧
      ω.lo (a + ω.period) - ω.rowShift = prefixLo Y a - (if a < t then 1 else 0) ∧
      ω.hi (a + ω.period) - ω.rowShift = prefixHi X a := by
    have hb : a ≤ ω.widthZ - 1 := by omega
    obtain ⟨hhi, hlo₀, hlo₁, h₁, h₂, h₃, h₄⟩ := d_E_facts hω hd hph ha hb
    have hmlo := hω.diagLo_W ha hb
    have hmhi := hω.diagHi_W ha hb
    obtain ⟨hL, hR⟩ := flag_diags hMark ha haw
    rw [hmin, zero_add, hW, hL] at hmlo
    rw [hmin, zero_add, hW, hR] at hmhi
    unfold dHi at hhi
    unfold dLo at hlo₀ hlo₁ h₁ h₂ h₃ h₄
    have he' : ω.hi (a + ω.period) - ω.rowShift = ω.hi a := by omega
    rw [he', min_self] at hmhi
    refine ⟨?_, hmhi.symm, ?_, he'.trans hmhi.symm⟩
    · by_cases hc : s ≤ a
      · have hd₀ := h₃ hc
        rw [max_eq_right (by omega)] at hmlo
        rw [ite_eq_left hc]
        omega
      · have hd₀ := h₄ (lt_of_not_ge hc)
        rw [max_eq_left (by omega)] at hmlo
        rw [ite_eq_right hc]
        omega
    · by_cases hc : a < t
      · have hd₀ := h₁ hc
        rw [max_eq_left (by omega)] at hmlo
        rw [ite_eq_left hc]
        omega
      · have hd₀ := h₂ (le_of_not_gt hc)
        rw [max_eq_right (by omega)] at hmlo
        rw [ite_eq_right hc]
        omega
  have hP (a : ℤ) (ha : (w : ℤ) ≤ a) (hap : a < p) :
      ω.lo a = v.1 + prefixLo V (a - w) ∧ ω.hi a = v.1 + prefixHi U (a - w) := by
    have hb : a - (w : ℤ) < ((p - w : ℕ) : ℤ) := by omega
    have hx := hPriv.positive (a - w) (by omega) hb
    have hle : prefixLo V (a - w) ≤ prefixHi U (a - w) := by
      unfold SkewRibbonPeriod.height at hx
      unfold prefixLo prefixHi
      omega
    have hmem (i : ℤ) : (i, i + a) ∈ ω.E ↔
        v.1 + prefixLo V (a - w) ≤ i ∧ i ≤ v.1 + prefixHi U (a - w) := by
      have hc : content (i, i + a) = a := by simp [content]
      have he : (i, i + a) - v = (i - v.1, (i - v.1) + (a - (w : ℤ))) := by
        apply Prod.ext
        · rfl
        · change i + a - v.2 = _
          change v.2 - v.1 = (w : ℤ) at hv
          omega
      have hh := hV (i, i + a)
      rw [hc, mem_translate, he, mem_flag_cell] at hh
      constructor
      · intro hi
        have := (hh.mp ⟨hi, ha, hap⟩).2.2
        omega
      · intro hi
        exact (hh.mpr ⟨by omega, hb, by omega, by omega⟩).1
    unfold lo hi
    rw [hmin, zero_add]
    exact ⟨diagLo_eq_of ((hmem _).mpr ⟨le_rfl, by omega⟩) (fun _ hh => ((hmem _).mp hh).1),
      diagHi_eq_of ((hmem _).mpr ⟨by omega, le_rfl⟩) (fun _ hh => ((hmem _).mp hh).2)⟩
  have hbits (r : ℤ) (hr : 0 < r) (hrN : r < (span ω.E : ℤ)) :
      Xw ω.E r = ω.hi (r - 1) - ω.hi r ∧ Yw ω.E r = ω.lo (r - 1) - ω.lo r := by
    rw [Xw_of_mem (by omega) hrN, Yw_of_mem (by omega) hrN]
    unfold wordA wordB bitA bitB hi lo
    rw [show minContent ω.E + r - 1 = minContent ω.E + (r - 1) by ring]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr hrw
    have ha := hD r hr.le hrw
    have hb := hD (r - 1) (by omega) (by omega)
    obtain ⟨hx, hy⟩ := hbits r hr (by omega)
    rw [hx, hy, ha.1, ha.2.1, hb.1, hb.2.1, prefixHi_step]
    have hL := prefixLo_step Y r
    have hS := step_ge_indicator r s
    constructor <;> omega
  · have hcap := (d_caps hω hd).1
    obtain ⟨hx, hy⟩ := hbits w hw0 (by omega)
    obtain ⟨_, hlo, hhi, _, hT, hS, hnS⟩ :=
      d_E_facts hω hd hph (a := ω.widthZ - 1) (by omega) le_rfl
    rw [hwz] at hlo hhi hT hS hnS
    have hstep := hcap.2.2
    rw [hwz] at hstep
    rw [hwz] at hcap
    rw [hx, hy, hcap.2.1]
    by_cases hb : s = (w : ℤ)
    · have hn := hnS (by omega)
      have hp' := hT (by omega)
      rw [ite_eq_left hb]
      exact ⟨rfl, by omega⟩
    · have hn := hS (by omega)
      rw [ite_eq_right hb]
      exact ⟨rfl, by omega⟩
  · intro r hr hrp
    have ha := hP r hr.le hrp
    have hb := hP (r - 1) (by omega) (by omega)
    obtain ⟨hx, hy⟩ := hbits r (by omega) (by omega)
    rw [hx, hy, ha.1, ha.2, hb.1, hb.2,
      show r - 1 - (w : ℤ) = r - w - 1 by ring]
    have hX := prefixHi_step U (r - w)
    have hY := prefixLo_step V (r - w)
    constructor <;> omega
  · have hcap := (d_caps hω hd).2
    obtain ⟨hx, hy⟩ := hbits p (by omega) (by omega)
    obtain ⟨_, hlo, hhi, hT, hnT, _, hnS⟩ :=
      d_E_facts hω hd hph (a := 0) le_rfl (by omega)
    have hstep := hcap.2.2
    rw [hp] at hstep
    rw [hp] at hcap
    rw [hx, hy, hcap.2.1]
    by_cases ht' : 0 < t
    · have hn := hT ht'
      rw [ite_eq_left ht']
      exact ⟨by omega, by omega⟩
    · have hn := hnT (le_of_not_gt ht')
      have hm := hnS (by omega)
      rw [ite_eq_right ht']
      exact ⟨by omega, by omega⟩
  · intro r hr hrw
    have ha := hD r hr.le hrw
    have hb := hD (r - 1) (by omega) (by omega)
    obtain ⟨hx, hy⟩ := hbits ((p : ℤ) + r) (by omega) (by omega)
    rw [hx, hy, show (p : ℤ) + r - 1 = r - 1 + ω.period by rw [hp]; ring,
      show (p : ℤ) + r = r + ω.period by rw [hp]; ring]
    have hL := prefixLo_step Y r
    have hR := prefixHi_step X r
    have hT := step_lt_indicator r t
    constructor <;> omega

end SkewRestorationBash
