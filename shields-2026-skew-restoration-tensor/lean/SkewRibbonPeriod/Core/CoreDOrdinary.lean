-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreDOrdinary.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreDOrdinary.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreDOrdinary.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreDStart
import SkewRibbonPeriod.Core.RootOuter
import SkewRibbonPeriod.Core.CoreSlotsB

/-!
# The core of a case-(d) composite, free slot bits `(0, 1)` and `(1, 0)`: ordinary charts

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a starting mark of case (d) with phases `t < s`.  When
exactly one generic southeast bit at the slots is one, core deletion moves that free bit to the
southeast boundary and complements it, and the core is ordinary:

* `B_t = 0`, `B_s = 1`: the core words are in slot form with holes `t` (northwest), `s`
  (southeast), and `core_chart_d01_full` gives a case-(a) chart;
* `B_t = 1`, `B_s = 0`: the antitransposed core words are in slot form, and `core_chart_d10_full`
  gives a case-(b) chart.

In both, the period, the width, the inner (the core of `E`) and the outer (`D`) are retained, up to
translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- The generic words over one period sum to one: the first period ends on a private singleton. -/
theorem sum_g_window (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) :
    ∑ j ∈ Finset.range ω.period.toNat, (gA (ω.compose D) j - gB (ω.compose D) j) = 1 := by
  have hpc := hl.1.period_toNat_cast
  have hwp := hl.width_lt_period
  have hw1 := hl.width_pos
  have hp : 0 < ω.period.toNat := by omega
  have hpm : ω.period.toNat = (ω.period.toNat - 1) + 1 := by omega
  have hh := (hl.parent_heights hD hD2).2.1
  unfold heightWord at hh
  simp only [ordFold_wA, ordFold_wB] at hh
  rw [hpm, Finset.sum_range_succ', Finset.sum_sub_distrib]
  have e1 : ∀ m ∈ Finset.range (ω.period.toNat - 1),
      gA (ω.compose D) (m + 1) = wordA (ω.compose D) ((m + 1 : ℕ) : ℤ) :=
    fun m _ => by simp [gA]
  have e2 : ∀ m ∈ Finset.range (ω.period.toNat - 1),
      gB (ω.compose D) (m + 1) = wordB (ω.compose D) ((m + 1 : ℕ) : ℤ) :=
    fun m _ => by simp [gB]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  rw [Finset.sum_sub_distrib] at hh
  simp only [gA, gB, if_true]
  omega

/-- **Case (d), free slot bits `(0, 1)`: slot form.**  When `B_t = 0` and `B_s = 1`, the core words
are in slot form with northwest hole `t` and southeast hole `s`. -/
theorem core_slotWords_d01 (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hBs : gB (ω.compose D) s.toNat = 1) :
    ∃ A0 B0 : ℕ → ℤ, SlotWords (coreA (ω.compose D)) (coreB (ω.compose D)) A0 B0
      (span (ω.compose D)) ω.period.toNat (span D) ω.width t.toNat s.toNat := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hpc := hl.1.period_toNat_cast
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp : 0 < ω.period.toNat := by omega
  have hN := hl.span_compose_nat hD
  have hbd := isBitData_core hP
  have hwd := ordFold_wordData_wA_wB hP
  have hph' := hl.parent_heights hD hD2
  have hsum := sum_g_window hl hD hD2
  obtain ⟨gAt, gAs⟩ := gA_slot_d hl hD hD2 hcd hph hp
  rw [← hF] at gAt gAs
  obtain ⟨cap1, cap2, cap3, cap4, cap5, cap6⟩ := hl.caps_d hD hcd hph
  have hBgen : ∀ x : ℕ, 1 ≤ x → x < span F → wordB F (x : ℤ) = gB F (x % ω.period.toNat) :=
    fun x h1 h2 => wordB_gen_d hl hD hD2 hcd hph h1 h2
  have hAgen : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ t.toNat →
      x % ω.period.toNat ≠ s.toNat → wordA F (x : ℤ) = gA F (x % ω.period.toNat) :=
    fun x h1 h2 h3 h4 => wordA_gen_d hl hD hD2 hcd hph h1 h2 h3 h4
  have hpos := fun r (hr : r < ω.width) => posE_d hl hD hcd hph (r := r) hr
  have hwAB : s.toNat < ω.width → wordA F (ω.width : ℤ) = 0 ∧ wordB F (ω.width : ℤ) = 1 :=
    fun h => wordAB_w_d hl hD hD2 hcd hph h
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, t = τ := ⟨t.toNat, by omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ, s = σ := ⟨s.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hBt hBs gAt gAs hAgen hpos hwAB ⊢
  have hτσ : τ < σ := by exact_mod_cast hlt
  have hpN : ω.period.toNat ≤ span F := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hbitA : ∀ k : ℕ, 1 ≤ k → k < span F → wordA F (k : ℤ) = 0 ∨ wordA F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).1
  have hbitB : ∀ k : ℕ, 1 ≤ k → k < span F → wordB F (k : ℤ) = 0 ∨ wordB F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).2
  have hgAbit : ∀ a : ℕ, a < ω.period.toNat → gA F a = 0 ∨ gA F a = 1 := by
    intro a ha
    unfold gA
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]; exact hbitA a (by omega) (by omega)
  have hgBbit : ∀ a : ℕ, a < ω.period.toNat → gB F a = 0 ∨ gB F a = 1 := by
    intro a ha
    unfold gB
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]; exact hbitB a (by omega) (by omega)
  let A0 : ℕ → ℤ := fun j => if j = τ then 0 else max (gA F j - gB F j) 0
  let B0 : ℕ → ℤ := fun j => if j = σ then 0 else max (gB F j - gA F j) 0
  have hmodlt : ∀ x : ℕ, x % ω.period.toNat < ω.period.toNat := fun x => Nat.mod_lt _ hp
  have hGA : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ τ →
      coreA F x = A0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
    simp only [A0, hne, if_false]
    rw [hBgen x h1 h2]
    by_cases hσx : x % ω.period.toNat = σ
    · have ha := hbitA x h1 h2
      rw [hσx, hBs, gAs]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · rw [hAgen x h1 h2 hne hσx]
  have hGB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ σ →
      coreB F x = B0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
    simp only [B0, hne, if_false]
    rw [hBgen x h1 h2]
    by_cases hτx : x % ω.period.toNat = τ
    · have ha := hbitA x h1 h2
      rw [hτx, hBt, gAt]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · rw [hAgen x h1 h2 hτx hne]
  have hτp : τ < ω.period.toNat := by omega
  have hσp : σ < ω.period.toNat := by omega
  have hwdef : ω.widthZ = (ω.width : ℤ) := rfl
  have hcastN : ∀ y : ℕ, (((span F - ω.width + y : ℕ)) : ℤ) = (span F : ℤ) - ω.widthZ + y := by
    intro y
    have : ω.width ≤ span F := by omega
    push_cast [Nat.cast_sub this]; rw [hwdef]
  have hHcore : ∀ n : ℕ, heightWord (coreA F) (coreB F) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := fun n => heightWord_core F n
  have hMw : span F - ω.width = span D * ω.period.toNat := by rw [hN, Nat.add_sub_cancel]
  refine ⟨A0, B0, ?_⟩
  refine
    { N_eq := hN.trans (by ring)
      M_ge := hD2
      wg_pos := by omega
      wg_lt := by omega
      τ_lt := by omega
      σ_pos := by omega
      σ_le := by omega
      words := ⟨hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
      A0_bit := ?_
      B0_bit := ?_
      delta := ?_
      rho := by simp [A0, B0]
      genA := hGA
      genB := hGB
      capA_init := ?_
      capB_init := ?_
      capA_term := ?_
      capB_term := ?_
      pinch_wg := by rw [hHcore]; exact hph'.1
      pinch_g := by rw [hHcore]; exact hph'.2.1
      pinch_Ng := by rw [hHcore]; exact hph'.2.2.1
      pinch_Nwg := by rw [hHcore]; exact hph'.2.2.2
      pos := fun r hr => by rw [hHcore]; exact hpos r hr
      A_wg := ?_
      B_zero := by simp [B0, gA, gB, show (0 : ℕ) ≠ σ by omega]
      A_zero := ?_ }
  · intro j hj
    have a := hgAbit j hj
    have b := hgBbit j hj
    simp only [A0]
    split_ifs <;> omega
  · intro j hj
    have a := hgAbit j hj
    have b := hgBbit j hj
    simp only [B0]
    split_ifs <;> omega
  · -- delta
    have hdiff : ∀ j, j < ω.period.toNat →
        A0 j - B0 j = (gA F j - gB F j) - (if j = τ then 1 else 0) := by
      intro j hj
      have a := hgAbit j hj
      have b := hgBbit j hj
      by_cases hjτ : j = τ
      · subst hjτ
        simp only [A0, B0, ite_true, show j ≠ σ by omega, ite_false, gAt, hBt]
        norm_num
      · by_cases hjσ : j = σ
        · subst hjσ
          simp only [A0, B0, hjτ, if_false, if_true, gAs, hBs]
          norm_num
        · simp only [A0, B0, hjτ, hjσ, if_false]
          omega
    have hs : ∑ j ∈ Finset.range ω.period.toNat, (A0 j - B0 j) = 0 := by
      rw [Finset.sum_congr rfl fun j hj => hdiff j (Finset.mem_range.1 hj),
        Finset.sum_sub_distrib, hsum]
      rw [Finset.sum_ite_eq' (Finset.range ω.period.toNat) τ (fun _ => (1 : ℤ))]
      simp [hτp]
    rw [Finset.sum_sub_distrib] at hs
    linarith
  · intro h1
    show max (wordA F (τ : ℤ) - wordB F (τ : ℤ)) 0 = 1
    have hb : wordB F (τ : ℤ) = 0 := by
      have := hBgen τ h1 (by omega); rw [Nat.mod_eq_of_lt hτp, hBt] at this; exact this
    rw [cap1 (by exact_mod_cast h1), hb]; norm_num
  · show max (wordB F (σ : ℤ) - wordA F (σ : ℤ)) 0 = 0
    have := hbitB σ (by omega) (by omega)
    rw [cap2]; omega
  · show max (wordA F ((span F - ω.width + τ : ℕ) : ℤ) -
      wordB F ((span F - ω.width + τ : ℕ) : ℤ)) 0 = 0
    have hb := hbitB (span F - ω.width + τ) (by omega) (by omega)
    rw [hcastN] at hb ⊢
    rw [cap3]; omega
  · intro hσw
    show max (wordB F ((span F - ω.width + σ : ℕ) : ℤ) -
      wordA F ((span F - ω.width + σ : ℕ) : ℤ)) 0 = 1
    have hmod : (span F - ω.width + σ) % ω.period.toNat = σ := by
      rw [hMw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hσp]
    have hB := hBgen (span F - ω.width + σ) (by omega) (by omega)
    rw [hmod, hBs] at hB
    have hA := cap4 (by rw [hwdef]; exact_mod_cast hσw)
    rw [hcastN] at hB ⊢
    rw [hA, hB]; norm_num
  · -- A_wg
    show (if ω.width = τ then 0 else max (gA F ω.width - gB F ω.width) 0) = 0
    rw [if_neg (by omega)]
    by_cases hσw : σ = ω.width
    · rw [← hσw, gAs, hBs]; norm_num
    · obtain ⟨hAw, hBw⟩ := hwAB (by omega)
      simp only [gA, gB, show ω.width ≠ 0 by omega, if_false]
      rw [hAw, hBw]; norm_num
  · intro h1
    simp [A0, gA, gB, show (0 : ℕ) ≠ τ by omega]

/-- **Case (d), free slot bits `(1, 0)`: slot form.**  When `B_t = 1` and `B_s = 0`, the
antitransposed core words are in slot form with northwest hole `t` and southeast hole `s`. -/
theorem core_slotWords_d10 (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hBs : gB (ω.compose D) s.toNat = 0) :
    ∃ A0 B0 : ℕ → ℤ, SlotWords (coreA' (ω.compose D)) (coreB' (ω.compose D)) A0 B0
      (span (ω.compose D)) ω.period.toNat (span D) ω.width t.toNat s.toNat := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hlt := hl.phases_lt (Or.inr hcd) hph
  have hpc := hl.1.period_toNat_cast
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp : 0 < ω.period.toNat := by omega
  have hN := hl.span_compose_nat hD
  have hbd := isBitData_core hP
  have hwd := ordFold_wordData_wA_wB hP
  have hph' := hl.parent_heights hD hD2
  have hsum := sum_g_window hl hD hD2
  obtain ⟨gAt, gAs⟩ := gA_slot_d hl hD hD2 hcd hph hp
  rw [← hF] at gAt gAs
  obtain ⟨cap1, cap2, cap3, cap4, cap5, cap6⟩ := hl.caps_d hD hcd hph
  have hBgen : ∀ x : ℕ, 1 ≤ x → x < span F → wordB F (x : ℤ) = gB F (x % ω.period.toNat) :=
    fun x h1 h2 => wordB_gen_d hl hD hD2 hcd hph h1 h2
  have hAgen : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ t.toNat →
      x % ω.period.toNat ≠ s.toNat → wordA F (x : ℤ) = gA F (x % ω.period.toNat) :=
    fun x h1 h2 h3 h4 => wordA_gen_d hl hD hD2 hcd hph h1 h2 h3 h4
  have hpos := fun r (hr : r < ω.width) => posE_d hl hD hcd hph (r := r) hr
  have hσw : s.toNat < ω.width := by
    by_contra hc
    have hσe : s.toNat = ω.width := by omega
    have e : gB F s.toNat = wordB F (ω.width : ℤ) := by
      unfold gB; rw [if_neg (by omega), hσe]
    rw [e] at hBs
    change wordB F (ω.width : ℤ) = 1 at cap5
    rw [hBs] at cap5
    exact absurd cap5 (by norm_num)
  obtain ⟨hAw, hBw⟩ := wordAB_w_d hl hD hD2 hcd hph hσw
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, t = τ := ⟨t.toNat, by omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ, s = σ := ⟨s.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hBt hBs gAt gAs hAgen hpos hσw ⊢
  have hτσ : τ < σ := by exact_mod_cast hlt
  have hpN : ω.period.toNat ≤ span F := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hbitA : ∀ k : ℕ, 1 ≤ k → k < span F → wordA F (k : ℤ) = 0 ∨ wordA F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).1
  have hbitB : ∀ k : ℕ, 1 ≤ k → k < span F → wordB F (k : ℤ) = 0 ∨ wordB F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).2
  have hgAbit : ∀ a : ℕ, a < ω.period.toNat → gA F a = 0 ∨ gA F a = 1 := by
    intro a ha
    unfold gA
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]; exact hbitA a (by omega) (by omega)
  have hgBbit : ∀ a : ℕ, a < ω.period.toNat → gB F a = 0 ∨ gB F a = 1 := by
    intro a ha
    unfold gB
    by_cases h0 : a = 0
    · simp [h0]
    · simp only [h0, if_false]; exact hbitB a (by omega) (by omega)
  let A0 : ℕ → ℤ := fun j => if j = τ then 0 else 1 - max (gB F j - gA F j) 0
  let B0 : ℕ → ℤ := fun j => if j = σ then 0 else 1 - max (gA F j - gB F j) 0
  have hGA : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ τ →
      coreA' F x = A0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    show 1 - max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
    simp only [A0, hne, if_false]
    rw [hBgen x h1 h2]
    by_cases hσx : x % ω.period.toNat = σ
    · have ha := hbitA x h1 h2
      rw [hσx, hBs, gAs]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · rw [hAgen x h1 h2 hne hσx]
  have hGB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ σ →
      coreB' F x = B0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    show 1 - max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
    simp only [B0, hne, if_false]
    rw [hBgen x h1 h2]
    by_cases hτx : x % ω.period.toNat = τ
    · have ha := hbitA x h1 h2
      rw [hτx, hBt, gAt]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · rw [hAgen x h1 h2 hτx hne]
  have hτp : τ < ω.period.toNat := by omega
  have hσp : σ < ω.period.toNat := by omega
  have hwdef : ω.widthZ = (ω.width : ℤ) := rfl
  have hcastN : ∀ y : ℕ, (((span F - ω.width + y : ℕ)) : ℤ) = (span F : ℤ) - ω.widthZ + y := by
    intro y
    have : ω.width ≤ span F := by omega
    push_cast [Nat.cast_sub this]; rw [hwdef]
  have hHcore : ∀ n : ℕ, heightWord (coreA F) (coreB F) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := fun n => heightWord_core F n
  have hHA' : ∀ n : ℕ, heightWord (coreA' F) (coreB' F) n = heightWord (coreA F) (coreB F) n := by
    intro n
    unfold heightWord
    rw [Finset.sum_congr rfl (fun i _ => (by simp only [coreA', coreB']; ring :
      coreA' F (i + 1) - coreB' F (i + 1) = coreA F (i + 1) - coreB F (i + 1)))]
  have hMw : span F - ω.width = span D * ω.period.toNat := by rw [hN, Nat.add_sub_cancel]
  have hbd' : IsBitData (span F) (coreA' F) (coreB' F) := by
    refine ⟨hbd.1, fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
    · have := hbd.2.1 k h1 h2
      simp only [coreA', coreB']
      omega
    · rw [hHA']; exact hbd.2.2.1 k hk
    · rw [hHA']; exact hbd.2.2.2
  refine ⟨A0, B0, ?_⟩
  refine
    { N_eq := hN.trans (by ring)
      M_ge := hD2
      wg_pos := by omega
      wg_lt := by omega
      τ_lt := by omega
      σ_pos := by omega
      σ_le := by omega
      words := ⟨hbd'.2.1, hbd'.2.2.1, hbd'.2.2.2⟩
      A0_bit := ?_
      B0_bit := ?_
      delta := ?_
      rho := by simp [A0, B0]
      genA := hGA
      genB := hGB
      capA_init := ?_
      capB_init := ?_
      capA_term := ?_
      capB_term := ?_
      pinch_wg := by rw [hHA', hHcore]; exact hph'.1
      pinch_g := by rw [hHA', hHcore]; exact hph'.2.1
      pinch_Ng := by rw [hHA', hHcore]; exact hph'.2.2.1
      pinch_Nwg := by rw [hHA', hHcore]; exact hph'.2.2.2
      pos := fun r hr => by rw [hHA', hHcore]; exact hpos r hr
      A_wg := ?_
      B_zero := by simp [B0, gA, gB, show (0 : ℕ) ≠ σ by omega]
      A_zero := ?_ }
  · intro j hj
    have a := hgAbit j hj
    have b := hgBbit j hj
    simp only [A0]
    split_ifs <;> omega
  · intro j hj
    have a := hgAbit j hj
    have b := hgBbit j hj
    simp only [B0]
    split_ifs <;> omega
  · -- delta
    have hdiff : ∀ j, j < ω.period.toNat →
        A0 j - B0 j = (gA F j - gB F j) - (if j = τ then 1 else 0) := by
      intro j hj
      have a := hgAbit j hj
      have b := hgBbit j hj
      by_cases hjτ : j = τ
      · subst hjτ
        simp only [A0, B0, ite_true, show j ≠ σ by omega, ite_false, gAt, hBt]
        norm_num
      · by_cases hjσ : j = σ
        · subst hjσ
          simp only [A0, B0, hjτ, if_false, if_true, gAs, hBs]
          norm_num
        · simp only [A0, B0, hjτ, hjσ, if_false]
          omega
    have hs : ∑ j ∈ Finset.range ω.period.toNat, (A0 j - B0 j) = 0 := by
      rw [Finset.sum_congr rfl fun j hj => hdiff j (Finset.mem_range.1 hj),
        Finset.sum_sub_distrib, hsum]
      rw [Finset.sum_ite_eq' (Finset.range ω.period.toNat) τ (fun _ => (1 : ℤ))]
      simp [hτp]
    rw [Finset.sum_sub_distrib] at hs
    linarith
  · intro h1
    show 1 - max (wordB F (τ : ℤ) - wordA F (τ : ℤ)) 0 = 1
    have hb : wordB F (τ : ℤ) = 1 := by
      have := hBgen τ h1 (by omega); rw [Nat.mod_eq_of_lt hτp, hBt] at this; exact this
    rw [cap1 (by exact_mod_cast h1), hb]; norm_num
  · show 1 - max (wordA F (σ : ℤ) - wordB F (σ : ℤ)) 0 = 0
    have hb : wordB F (σ : ℤ) = 0 := by
      have := hBgen σ (by omega) (by omega); rw [Nat.mod_eq_of_lt hσp, hBs] at this; exact this
    rw [cap2, hb]; norm_num
  · show 1 - max (wordB F ((span F - ω.width + τ : ℕ) : ℤ) -
      wordA F ((span F - ω.width + τ : ℕ) : ℤ)) 0 = 0
    have hmod : (span F - ω.width + τ) % ω.period.toNat = τ := by
      rw [hMw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτp]
    have hB := hBgen (span F - ω.width + τ) (by omega) (by omega)
    rw [hmod, hBt] at hB
    rw [hcastN] at hB ⊢
    rw [cap3, hB]; norm_num
  · intro hσw'
    show 1 - max (wordA F ((span F - ω.width + σ : ℕ) : ℤ) -
      wordB F ((span F - ω.width + σ : ℕ) : ℤ)) 0 = 1
    have hb := hbitB (span F - ω.width + σ) (by omega) (by omega)
    have hA := cap4 (by rw [hwdef]; exact_mod_cast hσw')
    rw [hcastN] at hb ⊢
    rw [hA]; omega
  · -- A_wg
    show (if ω.width = τ then 0 else 1 - max (gB F ω.width - gA F ω.width) 0) = 0
    rw [if_neg (by omega)]
    simp only [gA, gB, show ω.width ≠ 0 by omega, if_false]
    rw [hAw, hBw]; norm_num
  · intro h1
    simp [A0, gA, gB, show (0 : ℕ) ≠ τ by omega]

/-- **`lem:marked-core`, case (d), free slot bits `(0, 1)`.**  The core of `D ∘_ω E` has a proper
legal case-(a) chart of the period and width of `ω`, whose inner is the core of `E` and whose outer
is `D`, each up to translation. -/
theorem core_chart_d01_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hBs : gB (ω.compose D) s.toNat = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .a ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u D) := by
  obtain ⟨A0, B0, hsw⟩ := core_slotWords_d01 hl hD hD2 hcd hph hBt hBs
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  obtain ⟨χ, h1, h2, h3, h4, -, h6, h7⟩ := hsw.exists_root_outer
    (F := coreDiagram (ω.compose D)) (coreDiagram_isConnectedSkew hP) (span_coreDiagram hP)
    (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
    (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.period = (ω.period.toNat : ℤ) := by rw [h3]
    rw [← hpc]; exact this
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hwd := ordFold_wordData_wA_wB hP
  have hbnd : ∀ k : ℕ, 1 ≤ k → k < span D → ∀ y : ℕ, y < ω.period.toNat →
      1 ≤ k * ω.period.toNat + y ∧ k * ω.period.toNat + y < span (ω.compose D) ∧
        (k * ω.period.toNat + y) % ω.period.toNat = y :=
    fun k h1 h2 y hy => slot_bounds hl hD h1 h2 hy
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwp := hl.width_lt_period
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u D := by
    have hbd := hsw.isBitData_outer
    have hDc := isConnectedSkew_fromBits hbd
    have hspO := span_fromBits hbd
    obtain ⟨v, hv⟩ := eq_translate_of_bits hD hDc (by rw [hspO])
      (fun k hk1 hk2 => by
        have e1 : bitA D (minContent D + k) = wordA D (k : ℤ) := rfl
        rw [e1, bitA_fromBits hbd hk1 hk2]
        show wordA D (k : ℤ) = max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0
        obtain ⟨b1, b2, b3⟩ := hbnd k hk1 hk2 t.toNat (by omega)
        have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
        rw [b3, hBt] at hB
        rw [hB, (interface_d_nat hl hD hcd hph hk1 hk2).1]
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        have : wordA D (k : ℤ) = bitA D (minContent D + k) := rfl
        omega)
      (fun k hk1 hk2 => by
        have e1 : bitB D (minContent D + k) = wordB D (k : ℤ) := rfl
        rw [e1, bitB_fromBits hbd hk1 hk2]
        show wordB D (k : ℤ) = max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0
        obtain ⟨b1, b2, b3⟩ := hbnd k hk1 hk2 s.toNat (by omega)
        have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
        rw [b3, hBs] at hB
        rw [hB, (interface_d_nat hl hD hcd hph hk1 hk2).2]
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        have : wordB D (k : ℤ) = bitB D (minContent D + k) := rfl
        omega)
    rw [h7]
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  refine ⟨χ, h1, h2, hper, h4, h6, ?_, ⟨u, hu⟩⟩
  obtain ⟨t', ht'⟩ := h2
  exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper h6 (by rw [hu]; exact span_translate _) ⟨t', ht'⟩

/-- **`lem:marked-core`, case (d), free slot bits `(1, 0)`.**  The core of `D ∘_ω E` has a proper
legal case-(b) chart of the period and width of `ω`, whose inner is the core of `E` and whose outer
is `D`, each up to translation. -/
theorem core_chart_d10_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hBs : gB (ω.compose D) s.toNat = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .b ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u D) := by
  obtain ⟨A0, B0, hsw⟩ := core_slotWords_d10 hl hD hD2 hcd hph hBt hBs
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hX : IsConnectedSkew (coreDiagram (ω.compose D)) := coreDiagram_isConnectedSkew hP
  have hsp := span_coreDiagram hP
  obtain ⟨χ', h1, h2, h3, h4, h5, h6, h7⟩ := hsw.exists_root_outer
    (F := antitranspose (coreDiagram (ω.compose D))) (isConnectedSkew_antitranspose hX)
    (by rw [span_antitranspose, hsp])
    (fun k hk1 hk2 => by
      rw [ordFold_wordA_antitranspose hX (by exact_mod_cast hk1) (by
        rw [hsp]; exact_mod_cast hk2), wordB_coreDiagram hP hk1 hk2]; rfl)
    (fun k hk1 hk2 => by
      rw [ordFold_wordB_antitranspose hX (by exact_mod_cast hk1) (by
        rw [hsp]; exact_mod_cast hk2), wordA_coreDiagram hP hk1 hk2]; rfl)
  have hord : ¬ χ'.ω.case.IsMixed := by simp [h4, AttachCase.IsMixed]
  have hpc := hl.1.period_toNat_cast
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hwd := ordFold_wordData_wA_wB hP
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwp := hl.width_lt_period
  have hbnd : ∀ k : ℕ, 1 ≤ k → k < span D → ∀ y : ℕ, y < ω.period.toNat →
      1 ≤ k * ω.period.toNat + y ∧ k * ω.period.toNat + y < span (ω.compose D) ∧
        (k * ω.period.toNat + y) % ω.period.toNat = y :=
    fun k h1 h2 y hy => slot_bounds hl hD h1 h2 hy
  have hout : ∃ u : ℤ × ℤ, χ'.D = translate u D := by
    have hbd := hsw.isBitData_outer
    have hDc := isConnectedSkew_fromBits hbd
    have hspO := span_fromBits hbd
    obtain ⟨v, hv⟩ := eq_translate_of_bits hD hDc (by rw [hspO])
      (fun k hk1 hk2 => by
        have e1 : bitA D (minContent D + k) = wordA D (k : ℤ) := rfl
        rw [e1, bitA_fromBits hbd hk1 hk2]
        show wordA D (k : ℤ) = 1 - max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0
        obtain ⟨b1, b2, b3⟩ := hbnd k hk1 hk2 t.toNat (by omega)
        have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
        rw [b3, hBt] at hB
        rw [hB, (interface_d_nat hl hD hcd hph hk1 hk2).1]
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        have : wordA D (k : ℤ) = bitA D (minContent D + k) := rfl
        omega)
      (fun k hk1 hk2 => by
        have e1 : bitB D (minContent D + k) = wordB D (k : ℤ) := rfl
        rw [e1, bitB_fromBits hbd hk1 hk2]
        show wordB D (k : ℤ) = 1 - max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0
        obtain ⟨b1, b2, b3⟩ := hbnd k hk1 hk2 s.toNat (by omega)
        have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
        rw [b3, hBs] at hB
        rw [hB, (interface_d_nat hl hD hcd hph hk1 hk2).2]
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        have : wordB D (k : ℤ) = bitB D (minContent D + k) := rfl
        omega)
    rw [h7]
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  have hchart : χ'.at.IsChartOf (coreDiagram (ω.compose D)) := by
    have := Chart.IsChartOf.at h1 hord h2
    rwa [antitranspose_antitranspose] at this
  have hproper : χ'.at.IsProperLegal := h1.at h5
  have hperat : χ'.at.ω.period = ω.period := by
    have : χ'.period = (ω.period.toNat : ℤ) := by rw [h3]
    have h8 : χ'.at.ω.period = χ'.ω.period := MarkedInner.period_anti χ'.ω
    rw [h8, ← hpc]; exact this
  have hwat : χ'.at.ω.width = ω.width := by
    change χ'.ω.anti.width = ω.width
    rw [MarkedInner.width_anti]; exact h6
  refine ⟨χ'.at, hproper, hchart, hperat, ?_, hwat, ?_, ⟨u, hu⟩⟩
  · change χ'.ω.case.anti = .b
    simp [h4, AttachCase.anti]
  · obtain ⟨t', ht'⟩ := hchart
    exact inner_core_eq hl.1 hproper.2.2.2 hD hproper.1 hperat hwat
      (by rw [show χ'.at.D = χ'.D from rfl, hu]; exact span_translate _) ⟨t', ht'⟩

end SkewRibbonPeriod
