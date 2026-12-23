-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreMixedD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreMixedD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreMixedD.lean (dependency closure of the cell admission)
import SkewGluing.MixedFold.Root
import SkewRibbonPeriod.Core.CoreSlotsB

/-!
# The core words of an ordinary composite, free slot bits `(0, 1)`: case (d) word data

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a) when the free slot bit at `t` stays on the northwest
boundary and the one at `s` moves there: the core words are the word data `MixFoldFold` of a
case-(d) root, with exceptional classes `min (t, s) < max (t, s)`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift SkewGluing.MarkedInner

namespace MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

theorem core_mixFold_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hAs : gA (ω.compose D) s.toNat = 1) :
    MixFoldFold (wordA (coreDiagram (ω.compose D))) (wordB (coreDiagram (ω.compose D)))
      (span (coreDiagram (ω.compose D))) ω.period.toNat (span D) ω.width
      ((min t.toNat s.toNat : ℕ) : ℤ) ((max t.toNat s.toNat : ℕ) : ℤ) := by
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
  have hXc : IsConnectedSkew (coreDiagram F) := coreDiagram_isConnectedSkew hP
  have hXsp : span (coreDiagram F) = span F := span_coreDiagram hP
  have hWA : ∀ k : ℕ, 1 ≤ k → k < span F → wordA (coreDiagram F) (k : ℤ) = coreA F k :=
    fun k h1 h2 => wordA_coreDiagram hP h1 h2
  have hWB : ∀ k : ℕ, 1 ≤ k → k < span F → wordB (coreDiagram F) (k : ℤ) = coreB F k :=
    fun k h1 h2 => wordB_coreDiagram hP h1 h2
  have hLcb : ∀ x : ℕ, 1 ≤ x → x < span F →
      coreB F x = max (gB F (x % ω.period.toNat) - gA F (x % ω.period.toNat)) 0 := by
    intro x h1 h2
    show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
    by_cases hτx : x % ω.period.toNat = τ
    · have ha := hbitA x h1 h2
      have hxB := wordB_gen hl hD hD2 hca hph h1 h2 (by rw [hτx]; simpa using hτσ.symm)
      rw [hxB, hτx, hBt, hgAτ]
      rcases ha with ha | ha <;> rw [ha] <;> norm_num
    · by_cases hσx : x % ω.period.toNat = σ
      · have hb := hbitB x h1 h2
        have hxA := wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hτx)
        rw [hxA, hσx, hAs, hgBσ]
        rcases hb with hb | hb <;> rw [hb] <;> norm_num
      · rw [wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hτx),
          wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hσx)]
  have hLca : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ τ → x % ω.period.toNat ≠ σ →
      coreA F x = max (gA F (x % ω.period.toNat) - gB F (x % ω.period.toNat)) 0 := by
    intro x h1 h2 hτx hσx
    show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
    rw [wordA_gen hl hD hD2 hca hph h1 h2 (by simpa using hτx),
      wordB_gen hl hD hD2 hca hph h1 h2 (by simpa using hσx)]
  have hcA1 : ∀ a : ℕ, (a = τ ∨ a = σ) → 1 ≤ a → coreA F a = 1 := by
    intro a ha h1
    have hap : a < ω.period.toNat := by omega
    show max (wordA F (a : ℤ) - wordB F (a : ℤ)) 0 = 1
    rcases ha with rfl | rfl
    · have hb : wordB F (a : ℤ) = 0 := by
        have := hBt; unfold gB at this; simpa [show a ≠ 0 by omega] using this
      rw [cap1 (by exact_mod_cast h1), hb]; norm_num
    · have e1 : wordA F (a : ℤ) = 1 := by
        have := hAs; unfold gA at this; simpa [show a ≠ 0 by omega] using this
      rw [cap2, e1]; norm_num
  have hcA0 : ∀ a : ℕ, (a = τ ∨ a = σ) → a < ω.width →
      coreA F (span D * ω.period.toNat + a) = 0 := by
    intro a ha haw
    have hpos : span F - ω.width + a = span D * ω.period.toNat + a := by rw [hMw]
    have h1 : 1 ≤ span D * ω.period.toNat + a := by
      have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
    have h2 : span D * ω.period.toNat + a < span F := by omega
    show max (wordA F ((span D * ω.period.toNat + a : ℕ) : ℤ) -
      wordB F ((span D * ω.period.toNat + a : ℕ) : ℤ)) 0 = 0
    have hb := hbitB _ h1 h2
    rw [← hpos, hcastN] at hb ⊢
    rcases ha with rfl | rfl
    · rw [cap3]; omega
    · have hmod : (span F - ω.width + a) % ω.period.toNat = a := by
        rw [hMw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hA := wordA_gen hl hD hD2 hca hph (x := span F - ω.width + a) (by omega) (by omega)
        (by rw [hmod]; simpa using hτσ)
      rw [hmod, hAs] at hA
      rw [hcastN] at hA
      rw [hA, cap4 (by rw [hwdef]; exact_mod_cast haw)]; norm_num
  have hHX : ∀ n : ℕ, n < span F → mixFold_ht (wordA (coreDiagram F)) (wordB (coreDiagram F)) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := by
    intro n hn
    rw [← hHcore]
    unfold mixFold_ht heightWord
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun m hm => ?_)
    have hm' := Finset.mem_range.1 hm
    show wordA (coreDiagram F) ((m + 1 : ℕ) : ℤ) - wordB (coreDiagram F) ((m + 1 : ℕ) : ℤ) =
      coreA F (m + 1) - coreB F (m + 1)
    rw [hWA (m + 1) (by omega) (by omega), hWB (m + 1) (by omega) (by omega)]
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hD2
  have hmin : min τ σ < max τ σ := by omega
  have hN' : span F = span D * ω.period.toNat + ω.width := hN
  have hpltN : ω.period.toNat < span F := by
    rw [hN']; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  refine
    { hN := by rw [hXsp, hN']
      hv0 := by omega
      hvg := by omega
      hM := hD2
      hα := by positivity
      hαβ := by exact_mod_cast hmin
      hβv := by have : max τ σ ≤ ω.width := by omega
                exact_mod_cast this
      perB := ?_
      perA := ?_
      capα := ?_
      capβ := ?_
      termα := ?_
      termβ := ?_
      Bv := ?_
      Bg := ?_
      Hv := ?_
      Hg := ?_
      HNg := ?_
      block := ?_
      Amg := ?_
      Av := ?_ }
  · -- perB
    intro x hx _
    rw [Finset.mem_Icc] at hx
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have e : ((n : ℤ) + (ω.period.toNat : ℤ)) = ((n + ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
    rw [e, hWB n (by omega) (by omega), hWB (n + ω.period.toNat) (by omega) (by omega),
      hLcb n (by omega) (by omega), hLcb _ (by omega) (by omega), Nat.add_mod_right]
  · -- perA
    intro x hx1 hx2 hα hβ
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have e : ((n : ℤ) + (ω.period.toNat : ℤ)) = ((n + ω.period.toNat : ℕ) : ℤ) := by push_cast; ring
    have hmn : (((n : ℤ) % (ω.period.toNat : ℤ)) = ((n % ω.period.toNat : ℕ) : ℤ)) :=
      (Int.natCast_mod n _).symm
    rw [hmn] at hα hβ
    have h1 : n % ω.period.toNat ≠ min τ σ := fun h => hα (by rw [h])
    have h2 : n % ω.period.toNat ≠ max τ σ := fun h => hβ (by rw [h])
    rw [e, hWA n (by omega) (by omega), hWA (n + ω.period.toNat) (by omega) (by omega),
      hLca n (by omega) (by omega) (by omega) (by omega),
      hLca _ (by omega) (by omega) (by rw [Nat.add_mod_right]; omega)
        (by rw [Nat.add_mod_right]; omega), Nat.add_mod_right]
  · intro h1
    have h1' : 1 ≤ min τ σ := by exact_mod_cast h1
    rw [hWA _ h1' (by omega)]
    exact hcA1 _ (by omega) h1'
  · have h1' : 1 ≤ max τ σ := by omega
    rw [hWA _ h1' (by omega)]
    exact hcA1 _ (by omega) h1'
  · have e : ((span D : ℤ) * (ω.period.toNat : ℤ) + ((min τ σ : ℕ) : ℤ)) =
        ((span D * ω.period.toNat + min τ σ : ℕ) : ℤ) := by push_cast; ring
    have h1 : 1 ≤ span D * ω.period.toNat + min τ σ := by
      have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
    rw [e, hWA _ h1 (by omega)]
    exact hcA0 _ (by omega) (by omega)
  · intro hβ
    have e : ((span D : ℤ) * (ω.period.toNat : ℤ) + ((max τ σ : ℕ) : ℤ)) =
        ((span D * ω.period.toNat + max τ σ : ℕ) : ℤ) := by push_cast; ring
    have h1 : 1 ≤ span D * ω.period.toNat + max τ σ := by
      have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
    have hβ' : max τ σ < ω.width := by exact_mod_cast hβ
    rw [e, hWA _ h1 (by omega)]
    exact hcA0 _ (by omega) hβ'
  · rw [hWB _ (by omega) (by omega)]
    show max (wordB F (ω.width : ℤ) - wordA F (ω.width : ℤ)) 0 = 1
    rw [hAw, hBw]; norm_num
  · rw [hWB _ hp hpltN, hLcb _ hp hpltN, Nat.mod_self]
    simp [gA, gB]
  · rw [hHX _ (by omega)]; exact hph'.1
  · rw [hHX _ (by omega)]; exact hph'.2.1
  · rw [hXsp, hHX _ (by omega)]; exact hph'.2.2.1
  · -- block
    set p := ω.period.toNat with hpdef
    set a1 : ℤ := wordA F ((p + τ : ℕ) : ℤ) with ha1
    set b1 : ℤ := wordB F ((p + σ : ℕ) : ℤ) with hb1
    have hpτ : p + τ < span F := by omega
    have hpσ : p + σ < span F := by omega
    have hmodτ : (p + τ) % p = τ := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hτp]
    have hmodσ : (p + σ) % p = σ := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hσp]
    have hbitA1 := hbitA (p + τ) (by omega) hpτ
    have hbitB1 := hbitB (p + σ) (by omega) hpσ
    have hBτ : wordB F ((p + τ : ℕ) : ℤ) = 0 := by
      have := wordB_gen hl hD hD2 hca hph (x := p + τ) (by omega) hpτ
        (by rw [hmodτ]; simpa using hτσ.symm)
      rw [hmodτ, hBt] at this; exact this
    have hAσ : wordA F ((p + σ : ℕ) : ℤ) = 1 := by
      have := wordA_gen hl hD hD2 hca hph (x := p + σ) (by omega) hpσ
        (by rw [hmodσ]; simpa using hτσ)
      rw [hmodσ, hAs] at this; exact this
    have hAXτ : wordA (coreDiagram F) ((p + τ : ℕ) : ℤ) = a1 := by
      rw [hWA _ (by omega) hpτ]
      show max (wordA F ((p + τ : ℕ) : ℤ) - wordB F ((p + τ : ℕ) : ℤ)) 0 = a1
      rw [hBτ]; omega
    have hAXσ : wordA (coreDiagram F) ((p + σ : ℕ) : ℤ) = 1 - b1 := by
      rw [hWA _ (by omega) hpσ]
      show max (wordA F ((p + σ : ℕ) : ℤ) - wordB F ((p + σ : ℕ) : ℤ)) 0 = 1 - b1
      rw [hAσ]; omega
    have hsymm : wordA (coreDiagram F) ((p : ℤ) + ((min τ σ : ℕ) : ℤ)) +
        wordA (coreDiagram F) ((p : ℤ) + ((max τ σ : ℕ) : ℤ)) =
        wordA (coreDiagram F) ((p + τ : ℕ) : ℤ) + wordA (coreDiagram F) ((p + σ : ℕ) : ℤ) := by
      rcases le_total τ σ with h | h
      · rw [min_eq_left h, max_eq_right h]; push_cast; ring
      · rw [min_eq_right h, max_eq_left h]; push_cast; ring
    rw [hsymm, hAXτ, hAXσ]
    have hlhs : mixFold_ht (wordA (coreDiagram F)) (wordB (coreDiagram F)) (p + ω.width) =
        heightWord (ordFold_wA F) (ordFold_wB F) (p + ω.width) := hHX _ (by omega)
    have hrhs : mixFold_ht (wordA (coreDiagram F)) (wordB (coreDiagram F)) ω.width =
        heightWord (ordFold_wA F) (ordFold_wB F) ω.width := hHX _ (by omega)
    rw [hlhs, hrhs, Nat.add_comm]
    -- the window sum
    have hpm : p = (p - 1) + 1 := by omega
    have hu1 : ∑ j ∈ Finset.range p, (gA F j - gB F j) = 1 := by
      have hh := hph'.2.1
      unfold heightWord at hh
      simp only [ordFold_wA, ordFold_wB] at hh
      rw [hpm, Finset.sum_range_succ', Finset.sum_sub_distrib]
      have e1 : ∀ m ∈ Finset.range (p - 1), gA F (m + 1) = wordA F ((m + 1 : ℕ) : ℤ) :=
        fun m _ => by simp [gA]
      have e2 : ∀ m ∈ Finset.range (p - 1), gB F (m + 1) = wordB F ((m + 1 : ℕ) : ℤ) :=
        fun m _ => by simp [gB]
      rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
      rw [Finset.sum_sub_distrib] at hh
      simp only [gA, gB, if_true]
      rw [← hF] at hh
      omega
    let f : ℕ → ℤ := fun k => wordA F (k : ℤ) - wordB F (k : ℤ)
    have hsplit : heightWord (ordFold_wA F) (ordFold_wB F) (ω.width + p) =
        heightWord (ordFold_wA F) (ordFold_wB F) ω.width +
          ∑ i ∈ Finset.range p, f (ω.width + i + 1) := by
      unfold heightWord
      rw [Finset.sum_range_add]
      simp only [ordFold_wA, ordFold_wB, f]
      ring
    have hS := Finset.sum_range_add (fun i : ℕ => f (ω.width + i + 1)) (p - ω.width - 1)
      (ω.width + 1)
    rw [show p - ω.width - 1 + (ω.width + 1) = p by omega] at hS
    have hU := Finset.sum_range_add (fun i : ℕ => gA F i - gB F i) (ω.width + 1)
      (p - ω.width - 1)
    rw [show ω.width + 1 + (p - ω.width - 1) = p by omega] at hU
    have hf1 : ∀ i ∈ Finset.range (p - ω.width - 1),
        f (ω.width + i + 1) = gA F (ω.width + 1 + i) - gB F (ω.width + 1 + i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have e : ω.width + i + 1 = ω.width + 1 + i := by omega
      show wordA F ((ω.width + i + 1 : ℕ) : ℤ) - wordB F ((ω.width + i + 1 : ℕ) : ℤ) = _
      rw [e]
      simp [gA, gB, show ω.width + 1 + i ≠ 0 by omega]
    have hf2 : ∀ i ∈ Finset.range (ω.width + 1),
        f (ω.width + (p - ω.width - 1 + i) + 1) =
          (gA F i - gB F i) + (if i = τ then a1 - 1 else 0) - (if i = σ then b1 else 0) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have e : ω.width + (p - ω.width - 1 + i) + 1 = p + i := by omega
      show wordA F ((ω.width + (p - ω.width - 1 + i) + 1 : ℕ) : ℤ) -
        wordB F ((ω.width + (p - ω.width - 1 + i) + 1 : ℕ) : ℤ) = _
      rw [e]
      have hpi : p + i < span F := by omega
      have hmod : (p + i) % p = i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      by_cases hiτ : i = τ
      · subst hiτ
        have hB' := wordB_gen hl hD hD2 hca hph (x := p + i) (by omega) hpi
          (by rw [hmod]; simpa using hτσ.symm)
        rw [hmod, hBt] at hB'
        rw [hB']
        simp only [if_true, hτσ.symm, if_false, hgAτ, hBt]
        rw [ha1]; ring
      · by_cases hiσ : i = σ
        · subst hiσ
          have hA' := wordA_gen hl hD hD2 hca hph (x := p + i) (by omega) hpi
            (by rw [hmod]; simpa using hiτ)
          rw [hmod, hAs] at hA'
          rw [hA']
          simp only [hiτ, if_true, if_false, hAs, hgBσ]
          rw [hb1]; ring
        · have hA' := wordA_gen hl hD hD2 hca hph (x := p + i) (by omega) hpi
            (by rw [hmod]; simpa using hiτ)
          have hB' := wordB_gen hl hD hD2 hca hph (x := p + i) (by omega) hpi
            (by rw [hmod]; simpa using hiσ)
          rw [hmod] at hA' hB'
          rw [hA', hB']
          simp only [hiτ, hiσ, if_false]
          ring
    rw [Finset.sum_congr rfl hf1] at hS
    rw [Finset.sum_congr rfl hf2] at hS
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_range, show τ < ω.width + 1 by omega, show σ < ω.width + 1 by omega,
      if_true] at hS hU hu1
    rw [hsplit, hS]
    omega
  · intro h1
    have h1' : 1 ≤ min τ σ := by exact_mod_cast h1
    have e : ((span D : ℤ) * (ω.period.toNat : ℤ)) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
      push_cast; ring
    have hm0 : 1 ≤ span D * ω.period.toNat := by
      have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
    have hmod : (span D * ω.period.toNat) % ω.period.toNat = 0 := Nat.mul_mod_left _ _
    rw [e, hWA _ hm0 (by omega), hLca _ hm0 (by omega) (by rw [hmod]; omega)
      (by rw [hmod]; omega), hmod]
    simp [gA, gB]
  · intro hβ
    rw [hWA _ (by omega) (by omega)]
    show max (wordA F (ω.width : ℤ) - wordB F (ω.width : ℤ)) 0 = 0
    rw [hAw, hBw]; norm_num

/-- **`lem:marked-core`, case (a), free slot bits `(0, 1)`.**  The zero-free core of `D ∘_ω E` has
a proper legal chart of period `p` and width `w` with attachment case (d). -/
theorem core_chart_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hAs : gA (ω.compose D) s.toNat = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period.toNat = ω.period.toNat ∧ χ.ω.case = .d ∧ χ.ω.width = ω.width :=
  (core_mixFold_d hl hD hD2 hca hph hst hBt hAs).exists_chart
    (coreDiagram_isConnectedSkew (hl.1.isConnectedSkew_compose hD))

end MarkedInnerFacts

end SkewRibbonPeriod
