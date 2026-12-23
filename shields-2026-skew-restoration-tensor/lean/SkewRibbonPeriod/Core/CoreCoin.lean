-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreCoin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreCoin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreCoin.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreOuterA

/-!
# The core words of a positive coincident ordinary composite are in slot form

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a) with `s = t`: the two outer bits sit at one residue,
and the core outer is the core of `D`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift SkewGluing.MarkedInner

namespace MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

theorem core_slotWords_coin (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s = t) :
    ∃ A0 B0 : ℕ → ℤ, SlotWords (coreA (ω.compose D)) (coreB (ω.compose D)) A0 B0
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
  have hστ : σ = τ := by omega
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
    have hxA := wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hne)
    show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
    simp only [A0, hne, if_false]
    have hσx : x % ω.period.toNat ≠ σ := by rw [hστ]; exact hne
    have hxB := wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hσx)
    rw [hxA, hxB]
  have hGB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ σ →
      coreB F x = B0 (x % ω.period.toNat) := by
    intro x h1 h2 hne
    have hxB := wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hne)
    show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
    simp only [B0, hne, if_false]
    have hτx : x % ω.period.toNat ≠ τ := by rw [← hστ]; exact hne
    have hxA := wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hτx)
    rw [hxA, hxB]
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
  have hgBτ : gB F τ = 0 := by rw [← hστ]; exact hgBσ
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
    have hpm : ω.period.toNat = (ω.period.toNat - 1) + 1 := by omega
    have hdiff : ∀ j, j < ω.period.toNat →
        A0 j - B0 j = (gA F j - gB F j) - (if j = τ then 1 else 0) := by
      intro j hj
      have a := hgAbit j hj
      have b := hgBbit j hj
      by_cases hjτ : j = τ
      · subst hjτ
        simp only [A0, B0, if_true, hστ, hgAτ, hgBτ]
        norm_num
      · have hjσ : j ≠ σ := by rw [hστ]; exact hjτ
        simp only [A0, B0, hjτ, hjσ, if_false]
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
    have hτ0 : τ ≠ 0 := by omega
    show max (wordA F (τ : ℤ) - wordB F (τ : ℤ)) 0 = 1
    have hb : wordB F (τ : ℤ) = 0 := by
      have := hgBτ; unfold gB at this; simpa [hτ0] using this
    rw [cap1 (by exact_mod_cast h1), hb]; norm_num
  · show max (wordB F (σ : ℤ) - wordA F (σ : ℤ)) 0 = 0
    have := hbitA σ (by omega) (by omega)
    rw [cap2]; omega
  · show max (wordA F ((span F - ω.width + τ : ℕ) : ℤ) -
      wordB F ((span F - ω.width + τ : ℕ) : ℤ)) 0 = 0
    have hb := hbitB (span F - ω.width + τ) (by omega) (by omega)
    rw [hcastN] at hb ⊢
    rw [cap3]; omega
  · intro hσw
    show max (wordB F ((span F - ω.width + σ : ℕ) : ℤ) -
      wordA F ((span F - ω.width + σ : ℕ) : ℤ)) 0 = 1
    have hA : wordA F ((span F - ω.width + σ : ℕ) : ℤ) = 0 := by
      rw [hστ, hcastN]; exact cap3
    have hB := cap4 (by rw [hwdef]; exact_mod_cast hσw)
    rw [hcastN] at hA ⊢
    rw [hA, hB]; norm_num
  · rw [hHcore]; exact hph'.1
  · rw [hHcore]; exact hph'.2.1
  · rw [hHcore]; exact hph'.2.2.1
  · rw [hHcore]; exact hph'.2.2.2
  · intro r hr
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
  · -- A_wg
    show (if ω.width = τ then 0 else max (gA F ω.width - gB F ω.width) 0) = 0
    have hwτ : ω.width ≠ τ := by omega
    rw [if_neg hwτ]
    have hw0 : ω.width ≠ 0 := by omega
    have hpos := hwd.pos (ω.width - 1) (by omega)
    have hs := heightWord_succ (ordFold_wA F) (ordFold_wB F) (ω.width - 1)
    rw [show ω.width - 1 + 1 = ω.width by omega, hph'.1] at hs
    simp only [ordFold_wA, ordFold_wB, gA, gB, hw0, if_false] at hs ⊢
    skip
    omega
  · simp [B0, gA, gB, show (0 : ℕ) ≠ σ by omega]
  · intro h1
    simp [A0, gA, gB, show (0 : ℕ) ≠ τ by omega]


end MarkedInnerFacts

end SkewRibbonPeriod
