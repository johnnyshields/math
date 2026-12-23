-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreSlotsB.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreSlotsB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreSlotsB.lean (dependency closure of the cell admission)
import SkewGluing.OrdinaryFold
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# The antitransposed core words of an ordinary composite are in slot form

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a) when both free slot bits of the core move to the
other boundary (`gB t = 1`, `gA s = 1`): the core words `(1 - coreB, 1 - coreA)` are in the slot
form of case (a), so the core has a case-(b) chart.  The slot `s` is then below the width.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift SkewGluing.MarkedInner

namespace MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- The antitransposed core words. -/
def coreA' (S : Diagram) (k : ℕ) : ℤ := 1 - coreB S k

def coreB' (S : Diagram) (k : ℕ) : ℤ := 1 - coreA S k

theorem core_slotWords_b (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hAs : gA (ω.compose D) s.toNat = 1) :
    ∃ A0 B0 : ℕ → ℤ, SlotWords (coreA' (ω.compose D)) (coreB' (ω.compose D)) A0 B0
      (span (ω.compose D)) ω.period.toNat (span D) ω.width t.toNat s.toNat := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hpc := hl.1.period_toNat_cast
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hp : 0 < ω.period.toNat := by omega
  have hN := hl.span_compose_nat hD
  have hbd := isBitData_core hP
  have hwd := ordFold_wordData_wA_wB hP
  have hcaps := hl.caps_a hD hca hph
  have hrw := hl.rootWords hD hD2 (by simp [AttachCase.IsMixed, hca]) hph
  have hph' := hl.parent_heights hD hD2
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, t = τ := ⟨t.toNat, by omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ, s = σ := ⟨s.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hBt hAs ⊢
  have hτσ : σ ≠ τ := fun h => hst (by rw [h])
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
  have hmodlt : ∀ x : ℕ, x % ω.period.toNat < ω.period.toNat := fun x => Nat.mod_lt _ hp
  obtain ⟨cap1, cap2, cap3, cap4⟩ := hcaps
  have hgAτ : gA F τ = 1 := by
    unfold gA
    by_cases h0 : τ = 0
    · simp [h0]
    · simp only [h0, if_false]; exact cap1 (by omega)
  have hgBσ : gB F σ = 0 := by
    unfold gB
    have : σ ≠ 0 := by omega
    simp only [this, if_false]; exact cap2
  have hτp : τ < ω.period.toNat := by omega
  have hσp : σ < ω.period.toNat := by omega
  have hwdef : ω.widthZ = (ω.width : ℤ) := rfl
  have hcastN : ∀ y : ℕ, (((span F - ω.width + y : ℕ)) : ℤ) = (span F : ℤ) - ω.widthZ + y := by
    intro y
    have : ω.width ≤ span F := by omega
    push_cast [Nat.cast_sub this]; rw [hwdef]
  have hfirstA : ∀ k : ℕ, 1 ≤ k → k < ω.period.toNat →
      wordA F (k : ℤ) = wordA ω.E (k : ℤ) := fun k h1 h2 =>
    (FoldSupplied.wordA_E_eq_compose hl hD h1 h2).symm
  have hfirstB : ∀ k : ℕ, 1 ≤ k → k < ω.period.toNat →
      wordB F (k : ℤ) = wordB ω.E (k : ℤ) := fun k h1 h2 =>
    (FoldSupplied.wordB_E_eq_compose hl hD h1 h2).symm
  have hHcore : ∀ n : ℕ, heightWord (coreA F) (coreB F) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := fun n => heightWord_core F n
  have hMw : span F - ω.width = span D * ω.period.toNat := by rw [hN, Nat.add_sub_cancel]
  have hposF : ∀ r : ℕ, r < ω.width → 1 + (if σ ≤ r then 1 else 0) ≤
      heightWord (coreA F) (coreB F) r := by
    intro r hr
    rw [hHcore]
    have hE := hl.isConnectedSkew_E
    have hspE : r < span ω.E := by have := hl.span_eq; omega
    have h1 : heightWord (ordFold_wA F) (ordFold_wB F) r =
        heightWord (ordFold_wA ω.E) (ordFold_wB ω.E) r := by
      unfold heightWord
      have hcg : ∀ m ∈ Finset.range r, (ordFold_wA F (m + 1) - ordFold_wB F (m + 1)) =
          (ordFold_wA ω.E (m + 1) - ordFold_wB ω.E (m + 1)) := by
        intro m hm
        have hm' := Finset.mem_range.1 hm
        simp only [ordFold_wA, ordFold_wB]
        rw [hfirstA (m + 1) (by omega) (by omega), hfirstB (m + 1) (by omega) (by omega)]
      rw [Finset.sum_congr rfl hcg]
    rw [h1, ordFold_heightWord_wA_wB hE r hspE]
    obtain ⟨hlo, hhi⟩ := hWlo_hWhi hl hca hph
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hrw : (r : ℤ) < ω.widthZ := by omega
    have hmem : minContent ω.E + (r : ℤ) ∈ contents ω.W := by
      obtain ⟨y, hy⟩ := hl.exists_W hr0 (by omega)
      have := content_mem_contents hy
      simpa [content, MarkedInner.cell] using this
    have hle := diagLo_le_diagHi hmem
    rw [hlo r hr0 hrw, hhi r hr0 hrw] at hle
    unfold height
    change 1 + (if σ ≤ r then 1 else 0) ≤ ω.hi r - ω.lo r + 1
    by_cases hσr : σ ≤ r
    · have : (σ : ℤ) ≤ r := by exact_mod_cast hσr
      simp only [hσr, if_true, this] at hle ⊢
      omega
    · have : ¬ (σ : ℤ) ≤ r := by exact_mod_cast hσr
      simp only [hσr, if_false, this] at hle ⊢
      omega
  have hHA' : ∀ n : ℕ, heightWord (coreA' F) (coreB' F) n = heightWord (coreA F) (coreB F) n := by
    intro n
    unfold heightWord
    rw [Finset.sum_congr rfl (fun i _ => (by simp only [coreA', coreB']; ring :
      coreA' F (i + 1) - coreB' F (i + 1) = coreA F (i + 1) - coreB F (i + 1)))]
  have hw0 : ω.width ≠ 0 := by omega
  have hpos1 := hwd.pos (ω.width - 1) (by omega)
  have hs1 := heightWord_succ (ordFold_wA F) (ordFold_wB F) (ω.width - 1)
  rw [show ω.width - 1 + 1 = ω.width by omega, hph'.1] at hs1
  simp only [ordFold_wA, ordFold_wB] at hs1 hpos1
  have hwA := hbitA ω.width (by omega) (by omega)
  have hwB := hbitB ω.width (by omega) (by omega)
  have hσw : σ < ω.width := by
    by_contra hcon
    have hσe : σ = ω.width := by omega
    have e1 : wordA F (σ : ℤ) = 1 := by
      have := hAs; unfold gA at this; simpa [show σ ≠ 0 by omega] using this
    have e2 : wordA F (ω.width : ℤ) = 1 := by rw [← hσe]; exact e1
    have e3 : wordB F (ω.width : ℤ) = 0 := by rw [← hσe]; exact cap2
    rw [e2, e3] at hs1
    omega
  have hH2 := hposF (ω.width - 1) (by omega)
  rw [hHcore] at hH2
  try simp only [ordFold_wA, ordFold_wB] at hH2
  have hσle : σ ≤ ω.width - 1 := by omega
  simp only [hσle, if_true] at hH2
  have hAw : wordA F (ω.width : ℤ) = 0 := by omega
  have hBw : wordB F (ω.width : ℤ) = 1 := by omega
  let A0 : ℕ → ℤ := fun j => if j = τ then 0 else 1 - max (gB F j - gA F j) 0
  let B0 : ℕ → ℤ := fun j => if j = σ then 0 else 1 - max (gA F j - gB F j) 0
  have hGA : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ τ →
      coreA' F x = A0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    have hxA := wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hne)
    show 1 - max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
    simp only [A0, hne, if_false]
    by_cases hσx : x % ω.period.toNat = σ
    · have hb := hbitB x h1 h2
      have hgs : gA F (x % ω.period.toNat) = 1 := by rw [hσx]; exact hAs
      have hgb := hgBbit _ (hmodlt x)
      rw [hxA, hgs]
      rcases hb with hb | hb <;> rcases hgb with hg' | hg' <;> rw [hb, hg'] <;> norm_num
    · have hxB := wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hσx)
      rw [hxA, hxB]
  have hGB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ σ →
      coreB' F x = B0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    have hxB := wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hne)
    show 1 - max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
    simp only [B0, hne, if_false]
    by_cases hτx : x % ω.period.toNat = τ
    · have ha := hbitA x h1 h2
      have hgt : gB F (x % ω.period.toNat) = 1 := by rw [hτx]; exact hBt
      have hgat : gA F (x % ω.period.toNat) = 1 := by rw [hτx]; exact hgAτ
      rw [hxB, hgt, hgat]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · have hxA := wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hτx)
      rw [hxA, hxB]
  refine ⟨A0, B0, ?_⟩
  refine
    { N_eq := hN.trans (by ring)
      M_ge := hD2
      wg_pos := by omega
      wg_lt := by omega
      τ_lt := by omega
      σ_pos := by omega
      σ_le := by omega
      words := ⟨fun k h1 h2 => ?_, fun k hk => ?_, ?_⟩
      A0_bit := ?_
      B0_bit := ?_
      delta := ?_
      rho := ?_
      genA := hGA
      genB := hGB
      capA_init := ?_
      capB_init := ?_
      capA_term := ?_
      capB_term := ?_
      pinch_wg := ?_
      pinch_g := ?_
      pinch_Ng := ?_
      pinch_Nwg := ?_
      pos := ?_
      A_wg := ?_
      B_zero := ?_
      A_zero := ?_ }
  · have := hbd.2.1 k h1 h2
    obtain ⟨h3, h4⟩ := this
    simp only [coreA', coreB']
    omega
  · rw [hHA']; exact hbd.2.2.1 k hk
  · rw [hHA']; exact hbd.2.2.2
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
  · have hpm : ω.period.toNat = (ω.period.toNat - 1) + 1 := by omega
    have hdiff : ∀ j, j < ω.period.toNat →
        A0 j - B0 j = (gA F j - gB F j) - (if j = τ then 1 else 0) := by
      intro j hj
      have a := hgAbit j hj
      have b := hgBbit j hj
      by_cases hjτ : j = τ
      · subst hjτ
        simp only [A0, B0, if_true, hτσ.symm, if_false, hgAτ, hBt]
        norm_num
      · by_cases hjσ : j = σ
        · subst hjσ
          simp only [A0, B0, hjτ, if_false, if_true, hAs, hgBσ]
          norm_num
        · simp only [A0, B0, hjτ, hjσ, if_false]
          omega
    have hsum : ∑ j ∈ Finset.range ω.period.toNat, (A0 j - B0 j) = 0 := by
      rw [Finset.sum_congr rfl fun j hj => hdiff j (Finset.mem_range.1 hj),
        Finset.sum_sub_distrib]
      rw [Finset.sum_ite_eq' (Finset.range ω.period.toNat) τ (fun _ => (1 : ℤ))]
      simp only [Finset.mem_range, hτp, if_true]
      rw [hpm, Finset.sum_range_succ']
      have hh := hph'.2.1
      unfold heightWord at hh
      simp only [ordFold_wA, ordFold_wB] at hh
      rw [Finset.sum_sub_distrib]
      have e1 : ∀ m ∈ Finset.range (ω.period.toNat - 1),
          gA F (m + 1) = wordA F ((m + 1 : ℕ) : ℤ) := fun m _ => by simp [gA]
      have e2 : ∀ m ∈ Finset.range (ω.period.toNat - 1),
          gB F (m + 1) = wordB F ((m + 1 : ℕ) : ℤ) := fun m _ => by simp [gB]
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
      rw [Finset.sum_sub_distrib] at hh
      simp only [gA, gB, if_true]
      rw [← hF] at hh
      omega
    rw [Finset.sum_sub_distrib] at hsum
    linarith
  · simp [A0, B0]
  · intro h1
    show 1 - coreB F τ = 1
    have hτ0 : τ ≠ 0 := by omega
    have hb := hbitB τ (by omega) (by omega)
    show 1 - max (wordB F (τ : ℤ) - wordA F (τ : ℤ)) 0 = 1
    rw [cap1 (by exact_mod_cast h1)]
    omega
  · show 1 - max (wordA F (σ : ℤ) - wordB F (σ : ℤ)) 0 = 0
    have e1 : wordA F (σ : ℤ) = 1 := by
      have := hAs; unfold gA at this; simpa [show σ ≠ 0 by omega] using this
    rw [cap2, e1]; norm_num
  · show 1 - max (wordB F ((span F - ω.width + τ : ℕ) : ℤ) -
      wordA F ((span F - ω.width + τ : ℕ) : ℤ)) 0 = 0
    have hmod : (span F - ω.width + τ) % ω.period.toNat = τ := by
      rw [hMw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτp]
    have hB := wordB_gen hl hD hD2 hca hph (x := span F - ω.width + τ) (by omega) (by omega)
      (by rw [hmod]; simpa using hτσ.symm)
    rw [hmod, hBt] at hB
    rw [hcastN] at hB ⊢
    rw [hB, cap3]; norm_num
  · intro hσw'
    show 1 - max (wordA F ((span F - ω.width + σ : ℕ) : ℤ) -
      wordB F ((span F - ω.width + σ : ℕ) : ℤ)) 0 = 1
    have hb := cap4 (by rw [hwdef]; exact_mod_cast hσw')
    have ha := hbitA (span F - ω.width + σ) (by omega) (by omega)
    rw [hcastN] at ha ⊢
    rw [hb]; omega
  · rw [hHA', hHcore]; exact hph'.1
  · rw [hHA', hHcore]; exact hph'.2.1
  · rw [hHA', hHcore]; exact hph'.2.2.1
  · rw [hHA', hHcore]; exact hph'.2.2.2
  · intro r hr
    rw [hHA']; exact hposF r hr
  · show (if ω.width = τ then 0 else 1 - max (gB F ω.width - gA F ω.width) 0) = 0
    have hwτ : ω.width ≠ τ := by omega
    rw [if_neg hwτ]
    simp only [gA, gB, hw0, if_false]
    rw [hAw, hBw]; norm_num
  · simp [B0, gA, gB, show (0 : ℕ) ≠ σ by omega]
  · intro h1
    simp [A0, gA, gB, show (0 : ℕ) ≠ τ by omega]

/-- **`lem:marked-core`, case (a), both free slot bits moving.**  The zero-free core of `D ∘_ω E`
has a proper legal chart of period `p` and width `w` with attachment case (b). -/
theorem core_chart_b (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hAs : gA (ω.compose D) s.toNat = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.period = ω.period.toNat ∧ χ.ω.case = .b ∧ χ.ω.W.Nonempty ∧ χ.ω.width = ω.width := by
  obtain ⟨A0, B0, hsw⟩ := core_slotWords_b hl hD hD2 hca hph hst hBt hAs
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hX : IsConnectedSkew (coreDiagram (ω.compose D)) := coreDiagram_isConnectedSkew hP
  have hsp := span_coreDiagram hP
  obtain ⟨χ', h1, h2, h3, h4, h5, h6⟩ := hsw.exists_root
    (F := antitranspose (coreDiagram (ω.compose D))) (isConnectedSkew_antitranspose hX)
    (by rw [span_antitranspose, hsp])
    (fun k hk1 hk2 => by
      rw [ordFold_wordA_antitranspose hX (by exact_mod_cast hk1) (by
        rw [hsp]; exact_mod_cast hk2), wordB_coreDiagram hP hk1 hk2]; rfl)
    (fun k hk1 hk2 => by
      rw [ordFold_wordB_antitranspose hX (by exact_mod_cast hk1) (by
        rw [hsp]; exact_mod_cast hk2), wordA_coreDiagram hP hk1 hk2]; rfl)
  have hord : ¬ χ'.ω.case.IsMixed := by simp [h4, AttachCase.IsMixed]
  refine ⟨χ'.at, h1.at h5, ?_, ?_, ?_, ?_, ?_⟩
  · have := Chart.IsChartOf.at h1 hord h2
    rwa [antitranspose_antitranspose] at this
  · rw [Chart.at_period]; exact h3
  · change χ'.ω.case.anti = .b
    simp [h4, AttachCase.anti]
  · exact antitranspose_nonempty_iff.mpr h5
  · change χ'.ω.anti.width = ω.width
    rw [MarkedInner.width_anti]; exact h6

end MarkedInnerFacts

end SkewRibbonPeriod
