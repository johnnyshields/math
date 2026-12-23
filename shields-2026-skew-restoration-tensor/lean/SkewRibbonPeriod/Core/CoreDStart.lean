-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreDStart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreDStart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreDStart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.GenericWordsD
import SkewRibbonPeriod.Core.MixedRootOuter
import SkewRibbonPeriod.Core.InnerIdentification
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# The core of a case-(d) composite: shared facts, and free slot bits `(0, 0)`

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a starting mark of case (d) with phases `t < s`, both
slots on the northwest word.  The free bits sit in the northwest word at the residues `t`, `s`; the
fixed bits beside them are the generic southeast bits `B_t`, `B_s`.

* `posE_d`: on the marked residues the composite has height at least one, and at least two from
  `s` on, because the overlap `W` carries the lower copy shifted by one row there;
* `wordAB_w_d`: when `s < w`, the parent has `A_w = 0`, `B_w = 1`;
* `core_mixFold_dd`: when `B_t = B_s = 0`, the core words are the word data `MixFoldFold` of a
  case-(d) root with exceptional classes `t < s`;
* `core_chart_dd_full`: the core then has a proper legal case-(d) chart with the period and width
  of `ω`, inner the core of `E` and outer `D`, each up to translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- On the marked residues the case-(d) composite has height at least one, and at least two from
the phase `s` on. -/
theorem posE_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hcd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) {r : ℕ} (hr : r < ω.width) :
    1 + (if s.toNat ≤ r then 1 else 0) ≤
      heightWord (ordFold_wA (ω.compose D)) (ordFold_wB (ω.compose D)) r := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hpc := hl.1.period_toNat_cast
  have hwp := hl.width_lt_period
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hE := hl.isConnectedSkew_E
  have hspE : r < span ω.E := by have := hl.span_eq; omega
  have h1 : heightWord (ordFold_wA (ω.compose D)) (ordFold_wB (ω.compose D)) r =
      heightWord (ordFold_wA ω.E) (ordFold_wB ω.E) r := by
    unfold heightWord
    have hcg : ∀ m ∈ Finset.range r,
        (ordFold_wA (ω.compose D) (m + 1) - ordFold_wB (ω.compose D) (m + 1)) =
          (ordFold_wA ω.E (m + 1) - ordFold_wB ω.E (m + 1)) := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      simp only [ordFold_wA, ordFold_wB]
      rw [FoldSupplied.wordA_E_eq_compose hl hD (k := m + 1) (by omega) (by omega),
        FoldSupplied.wordB_E_eq_compose hl hD (k := m + 1) (by omega) (by omega)]
    rw [Finset.sum_congr rfl hcg]
  rw [h1, ordFold_heightWord_wA_wB hE r hspE]
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hrw : (r : ℤ) ≤ ω.widthZ - 1 := by omega
  have hmem : minContent ω.E + (r : ℤ) ∈ contents ω.W := by
    obtain ⟨y, hy⟩ := hl.exists_W hr0 hrw
    have := content_mem_contents hy
    simpa [content, MarkedInner.cell] using this
  have hle := diagLo_le_diagHi hmem
  rw [hl.diagLo_W hr0 hrw, hl.diagHi_W hr0 hrw] at hle
  have hlo1 := (le_max_left _ _).trans (hle.trans (min_le_left _ _))
  have hlo2 := (le_max_right _ _).trans (hle.trans (min_le_left _ _))
  have f := d_E_facts hl hcd hph hr0 hrw
  unfold dLo dHi at f
  unfold height
  change 1 + (if s.toNat ≤ r then 1 else 0) ≤ ω.hi r - ω.lo r + 1
  by_cases hsr : s.toNat ≤ r
  · have h2 := f.2.2.2.2.2.1 (by omega)
    simp only [hsr, ite_true]
    omega
  · simp only [hsr, ite_false]
    omega

/-- When `s < w`, the parent of a case-(d) mark has `A_w = 0` and `B_w = 1`. -/
theorem wordAB_w_d (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) (hsw : s.toNat < ω.width) :
    wordA (ω.compose D) (ω.width : ℤ) = 0 ∧ wordB (ω.compose D) (ω.width : ℤ) = 1 := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := ordFold_wordData_wA_wB hP
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hN := hl.span_compose_nat hD
  have hph' := hl.parent_heights hD hD2
  have hs1 := heightWord_succ (ordFold_wA (ω.compose D)) (ordFold_wB (ω.compose D))
    (ω.width - 1)
  rw [show ω.width - 1 + 1 = ω.width by omega, hph'.1] at hs1
  have hpos := posE_d hl hD hcd hph (r := ω.width - 1) (by omega)
  simp only [show s.toNat ≤ ω.width - 1 by omega, ite_true] at hpos
  have hwB : wordB (ω.compose D) (ω.width : ℤ) = 1 := by
    have := (hl.caps_d hD hcd hph).2.2.2.2.1
    rwa [hwz] at this
  have hpN : ω.width < span (ω.compose D) := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hbA := (hwd.bits ω.width (by omega) hpN).1
  simp only [ordFold_wA, ordFold_wB] at hs1 hbA hpos
  refine ⟨?_, hwB⟩
  rw [hwB] at hs1
  omega

/-- **`lem:marked-core`, case (d), free slot bits `(0, 0)`: word data.**  When the generic
southeast bits at both slots are zero, the core words keep both free northwest bits and are the
word data of a case-(d) root with exceptional classes `t < s`. -/
theorem core_mixFold_dd (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hBs : gB (ω.compose D) s.toNat = 0) :
    MixFoldFold (wordA (coreDiagram (ω.compose D))) (wordB (coreDiagram (ω.compose D)))
      (span (coreDiagram (ω.compose D))) ω.period.toNat (span D) ω.width
      ((t.toNat : ℕ) : ℤ) ((s.toNat : ℕ) : ℤ) := by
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
  have hwd := ordFold_wordData_wA_wB hP
  have hph' := hl.parent_heights hD hD2
  obtain ⟨cap1, cap2, cap3, cap4, cap5, cap6⟩ := hl.caps_d hD hcd hph
  have hx := hl.mixFold_extra hD hD2 hcd hph
  have hBgen : ∀ x : ℕ, 1 ≤ x → x < span F → wordB F (x : ℤ) = gB F (x % ω.period.toNat) :=
    fun x h1 h2 => wordB_gen_d hl hD hD2 hcd hph h1 h2
  have hAgen : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ t.toNat →
      x % ω.period.toNat ≠ s.toNat → wordA F (x : ℤ) = gA F (x % ω.period.toNat) :=
    fun x h1 h2 h3 h4 => wordA_gen_d hl hD hD2 hcd hph h1 h2 h3 h4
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
  simp only [Int.toNat_natCast] at hBt hBs hAgen hσw ⊢
  have hτσ : τ < σ := by exact_mod_cast hlt
  have hbitA : ∀ k : ℕ, 1 ≤ k → k < span F → wordA F (k : ℤ) = 0 ∨ wordA F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).1
  have hbitB : ∀ k : ℕ, 1 ≤ k → k < span F → wordB F (k : ℤ) = 0 ∨ wordB F (k : ℤ) = 1 :=
    fun k h1 h2 => (hwd.bits k h1 h2).2
  have hXc : IsConnectedSkew (coreDiagram F) := coreDiagram_isConnectedSkew hP
  have hXsp : span (coreDiagram F) = span F := span_coreDiagram hP
  have hWA : ∀ k : ℕ, 1 ≤ k → k < span F → wordA (coreDiagram F) (k : ℤ) = coreA F k :=
    fun k h1 h2 => wordA_coreDiagram hP h1 h2
  have hWB : ∀ k : ℕ, 1 ≤ k → k < span F → wordB (coreDiagram F) (k : ℤ) = coreB F k :=
    fun k h1 h2 => wordB_coreDiagram hP h1 h2
  have hHcore : ∀ n : ℕ, heightWord (coreA F) (coreB F) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := fun n => heightWord_core F n
  have hHX : ∀ n : ℕ, n < span F → mixFold_ht (wordA (coreDiagram F)) (wordB (coreDiagram F)) n =
      mixFold_ht (wordA F) (wordB F) n := by
    intro n hn
    change _ = heightWord (ordFold_wA F) (ordFold_wB F) n
    rw [← hHcore]
    unfold mixFold_ht heightWord
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun m hm => ?_)
    have hm' := Finset.mem_range.1 hm
    show wordA (coreDiagram F) ((m + 1 : ℕ) : ℤ) - wordB (coreDiagram F) ((m + 1 : ℕ) : ℤ) =
      coreA F (m + 1) - coreB F (m + 1)
    rw [hWA (m + 1) (by omega) (by omega), hWB (m + 1) (by omega) (by omega)]
  have hMp : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hD2
  have hN' : span F = span D * ω.period.toNat + ω.width := hN
  have hpltN : ω.period.toNat < span F := by omega
  have hcast : ∀ y : ℕ, ((span D * ω.period.toNat + y : ℕ) : ℤ) =
      (span F : ℤ) - ω.widthZ + y := by
    intro y; rw [hwz, hN']; push_cast; ring
  have hres : ∀ y : ℕ, y < ω.period.toNat → ∀ j : ℕ, (j * ω.period.toNat + y) % ω.period.toNat = y :=
    fun y hy j => by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  -- core bits at a slot residue with fixed southeast bit zero
  have hslotA : ∀ x : ℕ, 1 ≤ x → x < span F → (x % ω.period.toNat = τ ∨ x % ω.period.toNat = σ) →
      coreA F x = wordA F (x : ℤ) ∧ coreB F x = 0 := by
    intro x h1 h2 hh
    have hb := hBgen x h1 h2
    have hg : gB F (x % ω.period.toNat) = 0 := by rcases hh with h | h <;> rw [h] <;> assumption
    rw [hg] at hb
    have ha := hbitA x h1 h2
    constructor
    · show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
      rw [hb]; omega
    · show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
      rw [hb]; omega
  have hgenAB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ τ →
      x % ω.period.toNat ≠ σ →
      coreA F x = max (gA F (x % ω.period.toNat) - gB F (x % ω.period.toNat)) 0 ∧
        coreB F x = max (gB F (x % ω.period.toNat) - gA F (x % ω.period.toNat)) 0 := by
    intro x h1 h2 h3 h4
    refine ⟨?_, ?_⟩
    · show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = _
      rw [hAgen x h1 h2 h3 h4, hBgen x h1 h2]
    · show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = _
      rw [hAgen x h1 h2 h3 h4, hBgen x h1 h2]
  refine
    { hN := by rw [hXsp, hN']
      hv0 := by omega
      hvg := by omega
      hM := hD2
      hα := by positivity
      hαβ := by exact_mod_cast hτσ
      hβv := by exact_mod_cast (show σ ≤ ω.width by omega)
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
    have e : ((n : ℤ) + (ω.period.toNat : ℤ)) = ((n + ω.period.toNat : ℕ) : ℤ) := by
      push_cast; ring
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + ω.period.toNat < span F := by omega
    rw [e, hWB n hn1 (by omega), hWB (n + ω.period.toNat) (by omega) hn2]
    have hm : (n + ω.period.toNat) % ω.period.toNat = n % ω.period.toNat := Nat.add_mod_right _ _
    by_cases hh : n % ω.period.toNat = τ ∨ n % ω.period.toNat = σ
    · rw [(hslotA n hn1 (by omega) hh).2, (hslotA _ (by omega) hn2 (by rw [hm]; exact hh)).2]
    · push Not at hh
      rw [(hgenAB n hn1 (by omega) hh.1 hh.2).2,
        (hgenAB _ (by omega) hn2 (by rw [hm]; exact hh.1) (by rw [hm]; exact hh.2)).2, hm]
  · -- perA
    intro x hx1 hx2 hα hβ
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    have e : ((n : ℤ) + (ω.period.toNat : ℤ)) = ((n + ω.period.toNat : ℕ) : ℤ) := by
      push_cast; ring
    have hmn : (((n : ℤ) % (ω.period.toNat : ℤ)) = ((n % ω.period.toNat : ℕ) : ℤ)) :=
      (Int.natCast_mod n _).symm
    rw [hmn] at hα hβ
    have h1 : n % ω.period.toNat ≠ τ := fun h => hα (by rw [h])
    have h2 : n % ω.period.toNat ≠ σ := fun h => hβ (by rw [h])
    have hn1 : 1 ≤ n := by omega
    have hn2 : n + ω.period.toNat < span F := by omega
    have hm : (n + ω.period.toNat) % ω.period.toNat = n % ω.period.toNat := Nat.add_mod_right _ _
    rw [e, hWA n hn1 (by omega), hWA (n + ω.period.toNat) (by omega) hn2,
      (hgenAB n hn1 (by omega) h1 h2).1,
      (hgenAB _ (by omega) hn2 (by rw [hm]; exact h1) (by rw [hm]; exact h2)).1, hm]
  · -- capα
    intro h1
    have h1' : 1 ≤ τ := by exact_mod_cast h1
    rw [hWA _ h1' (by omega), (hslotA τ h1' (by omega) (Or.inl (Nat.mod_eq_of_lt (by omega)))).1]
    exact cap1 h1
  · -- capβ
    have h1' : 1 ≤ σ := by omega
    rw [hWA _ h1' (by omega), (hslotA σ h1' (by omega) (Or.inr (Nat.mod_eq_of_lt (by omega)))).1]
    exact cap2
  · -- termα
    have e : ((span D : ℤ) * (ω.period.toNat : ℤ) + ((τ : ℕ) : ℤ)) =
        ((span D * ω.period.toNat + τ : ℕ) : ℤ) := by push_cast; ring
    have h1 : 1 ≤ span D * ω.period.toNat + τ := by omega
    rw [e, hWA _ h1 (by omega),
      (hslotA _ h1 (by omega) (Or.inl (hres τ (by omega) _))).1,
      hcast]
    exact cap3
  · -- termβ
    intro hβ
    have hβ' : σ < ω.width := by exact_mod_cast hβ
    have e : ((span D : ℤ) * (ω.period.toNat : ℤ) + ((σ : ℕ) : ℤ)) =
        ((span D * ω.period.toNat + σ : ℕ) : ℤ) := by push_cast; ring
    have h1 : 1 ≤ span D * ω.period.toNat + σ := by omega
    rw [e, hWA _ h1 (by omega),
      (hslotA _ h1 (by omega) (Or.inr (hres σ (by omega) _))).1,
      hcast]
    exact cap4 (by rw [hwz]; exact_mod_cast hβ')
  · -- Bv
    rw [hWB _ (by omega) (by omega)]
    show max (wordB F (ω.width : ℤ) - wordA F (ω.width : ℤ)) 0 = 1
    rw [hAw, hBw]; norm_num
  · -- Bg
    rw [hWB _ hp hpltN]
    show max (wordB F (ω.period.toNat : ℤ) - wordA F (ω.period.toNat : ℤ)) 0 = 0
    have ha := hbitA _ hp hpltN
    rw [hpc, cap6]; rw [hpc] at ha; omega
  · rw [hHX _ (by omega)]; exact hph'.1
  · rw [hHX _ (by omega)]; exact hph'.2.1
  · rw [hXsp, hHX _ (by omega)]; exact hph'.2.2.1
  · -- block
    have hinter := hx.inter (by omega)
    rw [hHX _ (by omega), hHX _ (by omega), hinter]
    have hslot1 : ∀ y : ℕ, (y = τ ∨ y = σ) → wordA (coreDiagram F) ((ω.period.toNat : ℤ) + (y : ℤ)) =
        wordA F ((ω.period.toNat : ℤ) + (y : ℤ)) := by
      intro y hy
      have hyp : y < ω.period.toNat := by omega
      have e : ((ω.period.toNat : ℤ) + (y : ℤ)) = ((ω.period.toNat + y : ℕ) : ℤ) := by push_cast; ring
      have hm : (ω.period.toNat + y) % ω.period.toNat = y := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hyp]
      rw [e, hWA _ (by omega) (by omega), (hslotA _ (by omega) (by omega) (by rw [hm]; exact hy)).1]
    rw [hslot1 τ (Or.inl rfl), hslot1 σ (Or.inr rfl)]
  · -- Amg
    intro h1
    have h1' : 1 ≤ τ := by exact_mod_cast h1
    have e : ((span D : ℤ) * (ω.period.toNat : ℤ)) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
      push_cast; ring
    have hm0 : 1 ≤ span D * ω.period.toNat := by omega
    have hmod : (span D * ω.period.toNat) % ω.period.toNat = 0 := Nat.mul_mod_left _ _
    rw [e, hWA _ hm0 (by omega), (hgenAB _ hm0 (by omega) (by rw [hmod]; omega)
      (by rw [hmod]; omega)).1, hmod]
    simp [gA, gB]
  · -- Av
    intro hβ
    rw [hWA _ (by omega) (by omega)]
    show max (wordA F (ω.width : ℤ) - wordB F (ω.width : ℤ)) 0 = 0
    rw [hAw, hBw]; norm_num

/-- The slot positions `k p + y` of the composite, for an outer index `1 ≤ k < M` and a residue
`y < p`. -/
theorem slot_bounds (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) {k : ℕ} (h1 : 1 ≤ k)
    (h2 : k < span D) {y : ℕ} (hy : y < ω.period.toNat) :
    1 ≤ k * ω.period.toNat + y ∧ k * ω.period.toNat + y < span (ω.compose D) ∧
      (k * ω.period.toNat + y) % ω.period.toNat = y := by
  have hN := hl.span_compose_nat hD
  have hkp : (k + 1) * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ h2
  have hk1 : 1 * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ h1
  refine ⟨by omega, by rw [hN]; nlinarith, ?_⟩
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

/-- The slot bits of a case-(d) composite read the outer: `A_{kp+t} = A^D_k` and
`A_{kp+s} = 1 - B^D_k`, in natural-number indices. -/
theorem interface_d_nat (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hcd : ω.case = .d)
    {s t : ℤ} (hph : ω.IsPhases s t) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < span D) :
    wordA (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = wordA D (k : ℤ) ∧
      wordA (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = 1 - wordB D (k : ℤ) := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hpc := hl.1.period_toNat_cast
  have hi := hl.interface_d hD hcd hph (j := (k : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
  have e1 : ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = (k : ℤ) * ω.period + t := by
    push_cast; rw [hpc]; omega
  have e2 : ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = (k : ℤ) * ω.period + s := by
    push_cast; rw [hpc]; omega
  rw [e1, e2]; exact hi

/-- **`lem:marked-core`, case (d), free slot bits `(0, 0)`.**  The zero-free core of `D ∘_ω E` has
a proper legal chart of period `p`, width `w` and case (d), whose inner is the core of `E` and
whose outer is `D`, each up to translation. -/
theorem core_chart_dd_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hBs : gB (ω.compose D) s.toNat = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .d ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u D) := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hmf := core_mixFold_dd hl hD hD2 hcd hph hBt hBs
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hmf.exists_chart_outer (coreDiagram_isConnectedSkew hP)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.ω.period.toNat = ω.period.toNat := h3
    have h0 : 0 < χ.ω.period := h1.2.2.2.period_pos
    omega
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hN := hl.span_compose_nat hD
  have hwp := hl.width_lt_period
  have hwd := ordFold_wordData_wA_wB hP
  have hcoreBd := isBitData_of_isConnectedSkew (coreDiagram_isConnectedSkew hP)
  have hbdO := hmf.isBitData_outer hcoreBd
  have hspO : span χ.D = span D := by rw [h6]; exact span_fromBits hbdO
  have hbnd : ∀ k : ℕ, 1 ≤ k → k < span D → ∀ y : ℕ, y < ω.period.toNat →
      1 ≤ k * ω.period.toNat + y ∧ k * ω.period.toNat + y < span (ω.compose D) ∧
        (k * ω.period.toNat + y) % ω.period.toNat = y :=
    fun k h1 h2 y hy => slot_bounds hl hD h1 h2 hy
  -- the core bit at a slot equals the parent bit
  have hcoreSlot : ∀ k : ℕ, 1 ≤ k → k < span D → ∀ y : ℕ, (y = t.toNat ∨ y = s.toNat) →
      wordA (coreDiagram (ω.compose D)) ((k : ℤ) * (ω.period.toNat : ℤ) + (y : ℤ)) =
        wordA (ω.compose D) ((k * ω.period.toNat + y : ℕ) : ℤ) := by
    intro k h1 h2 y hy
    obtain ⟨b1, b2, b3⟩ := hbnd k h1 h2 y (by omega)
    have e : ((k : ℤ) * (ω.period.toNat : ℤ) + (y : ℤ)) = ((k * ω.period.toNat + y : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, wordA_coreDiagram hP b1 b2]
    show max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0 = _
    have hB := wordB_gen_d hl hD hD2 hcd hph b1 b2
    rw [b3] at hB
    have hg : gB (ω.compose D) y = 0 := by rcases hy with h | h <;> rw [h] <;> assumption
    rw [hB, hg]
    have := (hwd.bits _ b1 b2).1
    simp only [ordFold_wA] at this
    omega
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u D := by
    obtain ⟨v, hv⟩ := eq_translate_of_bits hD h1.1 (by rw [hspO])
      (fun k hk1 hk2 => by
        have e3 : bitA χ.D (minContent χ.D + k) = mixFoldOA (wordA (coreDiagram (ω.compose D)))
            ω.period.toNat ((t.toNat : ℕ) : ℤ) k := by
          rw [h6]; exact bitA_fromBits hbdO hk1 hk2
        rw [e3]
        show wordA D (k : ℤ) = wordA (coreDiagram (ω.compose D))
          ((k : ℤ) * (ω.period.toNat : ℤ) + ((t.toNat : ℕ) : ℤ))
        rw [hcoreSlot k hk1 hk2 _ (Or.inl rfl), (interface_d_nat hl hD hcd hph hk1 hk2).1])
      (fun k hk1 hk2 => by
        have e3 : bitB χ.D (minContent χ.D + k) = mixFoldOB (wordA (coreDiagram (ω.compose D)))
            ω.period.toNat ((s.toNat : ℕ) : ℤ) k := by
          rw [h6]; exact bitB_fromBits hbdO hk1 hk2
        rw [e3]
        show wordB D (k : ℤ) = 1 - wordA (coreDiagram (ω.compose D))
          ((k : ℤ) * (ω.period.toNat : ℤ) + ((s.toNat : ℕ) : ℤ))
        rw [hcoreSlot k hk1 hk2 _ (Or.inr rfl), (interface_d_nat hl hD hcd hph hk1 hk2).2]
        ring)
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  refine ⟨χ, h1, h2, hper, h4, h5, ?_, ⟨u, hu⟩⟩
  obtain ⟨t', ht'⟩ := h2
  exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper h5 (by rw [hu, span_translate]) ⟨t', ht'⟩

end SkewRibbonPeriod
