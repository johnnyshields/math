/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/HeadsEquiv.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.NonribbonHeads
import SkewRestorationClock.Operators.RibbonJoin

/-!
# The head sandwich and the populations follow from at most two varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, `thm:pitch` (`prop:two-slots`): the labeled
residues that vary have support `1` at the initial head and `0` at the terminal head.

`heads_of_varies_le_two` shows that for a connected diagram of span `M p + w` with `M ≥ 2`, `w < p`
and at most two varying labeled residues, the heads `j` lie between the terminal and the initial
head and the initial head has two more labeled residues in its support than the terminal head.
With `Ribbon.card_varies_le_two` this makes `NonribbonSandwich` and `NonribbonPopulations`, given
the private words, equivalent to the conclusion of `NonribbonStep`: they are a restatement of it,
not a weaker input.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

theorem heads_of_varies_le_two {B : Diagram} {p w M : ℕ} (hB : IsConnectedSkew B) (hp : 2 ≤ p)
    (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hV : (diagramVariesSet B p).card ≤ 2) :
    (∀ j, 1 ≤ j → j < M → headSupp B p w j ⊆ headSupp B p w 0 ∧
        headSupp B p w M ⊆ headSupp B p w j) ∧
      (headSupp B p w 0).card = (headSupp B p w M).card + 2 := by
  classical
  obtain ⟨⟨hc2, hvar, -, -⟩, -⟩ := prop_two_slots hB hp hM hw hN hV
  have hmem : ∀ j (ℓ : Label) r, (ℓ, r) ∈ headSupp B p w j ↔
      r ≤ w ∧ support (wordX B) (wordY B) ℓ (j * p + r) = 1 := fun j ℓ r => by
    simp only [headSupp, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hsupp01 : ∀ (ℓ : Label) k, support (wordX B) (wordY B) ℓ k = 0 ∨
      support (wordX B) (wordY B) ℓ k = 1 := fun ℓ k => by
    have := (word_binary hB k)
    cases ℓ <;> simp only [support] <;> omega
  -- a labeled residue that does not vary has constant support
  have hconst : ∀ (ℓ : Label) r, r < p → (ℓ, r) ∉ diagramVariesSet B p → ∀ j ≤ M, r ≤ w →
      support (wordX B) (wordY B) ℓ (j * p + r) = support (wordX B) (wordY B) ℓ r := by
    intro ℓ r hr hnv j hj hrw
    have hnv' : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun h =>
      hnv (mem_variesSet.mpr ⟨hr, h⟩)
    rw [varies_iff_support] at hnv'
    push Not at hnv'
    have h1 : j * p + r ∈ Finset.range (span B + 1) := by
      have := Nat.mul_le_mul_right p hj
      rw [Finset.mem_range]; omega
    have h2 : r ∈ Finset.range (span B + 1) := by rw [Finset.mem_range]; omega
    exact hnv' _ h1 _ h2 (by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])
      (Nat.mod_eq_of_lt hr)
  have hvar0 : ∀ a ∈ diagramVariesSet B p, a.2 ≤ w ∧
      support (wordX B) (wordY B) a.1 a.2 = 1 ∧ support (wordX B) (wordY B) a.1 (M * p + a.2) = 0 :=
    hvar
  have hsub : ∀ a, a ∈ diagramVariesSet B p → a ∈ headSupp B p w 0 ∧ a ∉ headSupp B p w M := by
    rintro ⟨ℓ, r⟩ ha
    obtain ⟨h1, h2, h3⟩ := hvar0 _ ha
    refine ⟨(hmem 0 ℓ r).mpr ⟨h1, by simpa using h2⟩, fun h => ?_⟩
    have := ((hmem M ℓ r).mp h).2
    simp only at h3
    omega
  have hsub' : ∀ a, a ∈ headSupp B p w 0 → a ∉ headSupp B p w M → a ∈ diagramVariesSet B p := by
    rintro ⟨ℓ, r⟩ h0 hM'
    by_contra hnv
    obtain ⟨hrw, h0'⟩ := (hmem 0 ℓ r).mp h0
    have hrp : r < p := by omega
    have := hconst ℓ r hrp hnv M le_rfl hrw
    exact hM' ((hmem M ℓ r).mpr ⟨hrw, by rw [this]; simpa using h0'⟩)
  have hMsub : ∀ a, a ∈ headSupp B p w M → a ∈ headSupp B p w 0 := by
    rintro ⟨ℓ, r⟩ h
    by_contra h0
    obtain ⟨hrw, hM1⟩ := (hmem M ℓ r).mp h
    by_cases hv : (ℓ, r) ∈ diagramVariesSet B p
    · exact (hsub _ hv).2 h |>.elim
    · have := hconst ℓ r (by omega) hv M le_rfl hrw
      exact h0 ((hmem 0 ℓ r).mpr ⟨hrw, by simpa using this.symm.trans hM1⟩)
  refine ⟨fun j hj1 hjM => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨ℓ, r⟩ h
    obtain ⟨hrw, hj⟩ := (hmem j ℓ r).mp h
    by_cases hv : (ℓ, r) ∈ diagramVariesSet B p
    · exact (hsub _ hv).1
    · have := hconst ℓ r (by omega) hv j hjM.le hrw
      exact (hmem 0 ℓ r).mpr ⟨hrw, by simpa using this.symm.trans hj⟩
  · rintro ⟨ℓ, r⟩ h
    obtain ⟨hrw, hM1⟩ := (hmem M ℓ r).mp h
    have hnv : (ℓ, r) ∉ diagramVariesSet B p := fun hv => (hsub _ hv).2 h
    have e1 := hconst ℓ r (by omega) hnv M le_rfl hrw
    have e2 := hconst ℓ r (by omega) hnv j hjM.le hrw
    exact (hmem j ℓ r).mpr ⟨hrw, by rw [e2, ← e1]; exact hM1⟩
  · have heq : headSupp B p w 0 \ headSupp B p w M = diagramVariesSet B p := by
      ext a
      rw [Finset.mem_sdiff]
      exact ⟨fun h => hsub' a h.1 h.2, fun h => hsub a h⟩
    have hss : headSupp B p w M ⊆ headSupp B p w 0 := hMsub
    have := Finset.card_sdiff_of_subset hss
    rw [heq, hc2] at this
    omega

/-- **`NonribbonHeads` from the conclusion of `NonribbonStep`**: the sandwich and the populations
are a restatement of at most two varying residues. -/
theorem nonribbonHeads_of_step (h : NonribbonStep) : NonribbonHeads := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  exact heads_of_varies_le_two hH hp2 hM hw hspH (h n ih F χ p hχ hF hn hD H hH hS)

open SkewRestorationClock.Operators in
/-- **The window inclusions of `lem:include` for the mate of a nonribbon outer.**  The statement of
`Ribbon.RibbonSelIncl` for the mate profile `PH` of the chart's parent, without the ribbon
hypothesis: at every internal head `j` the plus reading (selection of the window `0` in that of the
window `j p`, `Incl`) and the turned reading at `(M - j) p`.  `Cell.incl_first_head` and
`Ribbon.incl_of_lower` give `Incl` from the strict lower triangularity of the deviation of
`lem:enter`. -/
def NonribbonSelIncl : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))

open SkewRestorationClock.Operators in
/-- **`NonribbonSandwich` from the window inclusions.** -/
theorem nonribbonSandwich_of_selIncl (h : NonribbonSelIncl) : NonribbonSandwich := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  obtain ⟨m, P, v, hHeq⟩ := hH.exists_profile
  have hrows : numRows H = m + 1 := by rw [hHeq]; exact numRows_translate_cells P v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- a single row: at most two varying residues, so the heads statements follow
    have hpN : p ≤ (P.xi 0).toNat := by
      have h1 := Prof.span_cells (P := P)
      have h0 := P.xi_pos 0
      have hs : Prof.span P = (P.xi 0).toNat := rfl
      have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
      have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
      omega
    have hvar : diagramVariesSet H p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
      rw [hHeq, diagramVariesSet_translate P.isConnectedSkew_cells v p]
      exact variesSet_row (by omega) hpN
    have hle : (diagramVariesSet H p).card ≤ 2 := by
      rw [hvar]; exact Finset.card_le_two
    exact (heads_of_varies_le_two hH hp2 hM hw hspH hle).1 j hj1 hjM
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
      have := Prof.span_cells (P := P)
      have h0 := P.xi_pos 0
      have hs : Prof.span P = (P.xi 0).toNat := rfl
      have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
      have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
      omega
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    obtain ⟨hA, hB⟩ := h F χ p hχ hF hD H hH hS P v hHeq hM' hw0
    have hN : Prof.span P = (M' + 1) * p + χ.ω.width := by
      have h1 := Prof.span_cells (P := P)
      have h0 := P.xi_pos 0
      have hs : Prof.span P = (P.xi 0).toNat := rfl
      have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
      rw [← hM']; omega
    have hincl := headSupp_incl_of_sel P (by omega) P.isConnectedSkew_cells hN hw0
      (fun j h1 h2 hws => hA j h1 h2 hws)
      (fun j h1 h2 hws => hB j h1 h2 hws)
    have hwX : ∀ k, wordX H k = wordX P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordX_translate v P.isConnectedSkew_cells k
    have hwY : ∀ k, wordY H k = wordY P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordY_translate v P.isConnectedSkew_cells k
    have heq : ∀ j, headSupp H p χ.ω.width j = headSupp P.cells p χ.ω.width j := fun j => by
      simp only [headSupp, show wordX H = wordX P.cells from funext hwX,
        show wordY H = wordY P.cells from funext hwY]
    rw [heq, heq, heq]
    have e : span χ.D = M' + 1 := hM'
    rw [e] at hjM ⊢
    exact hincl j hj1 hjM

open SkewRestorationClock.Operators in
/-- **The populations from the two end cuts.**  For a profile `PH` of span `M p + w` whose proper
padded inverse is cut at `w + 1` and at `M p`, the initial head has two more labeled residues in
its support than the terminal head (`Ribbon.headSupp_pop` for an arbitrary mate profile). -/
theorem headSupp_pop_of_cuts {r : ℕ} (PH : Profile (r + 1)) {p w M : ℕ} (hM : 1 ≤ M) (hp : 1 ≤ p)
    (hN : Prof.span PH = M * p + w)
    (c0 : IsCut (Prof.properPaddedInverse PH) (w + 1))
    (cM : IsCut (Prof.properPaddedInverse PH) (M * p)) :
    (headSupp PH.cells p w 0).card = (headSupp PH.cells p w M).card + 2 := by
  have hN' : SkewGluing.span PH.cells = M * p + w := by rw [← hN]; exact Prof.span_cells (P := PH)
  have hword : ∀ k, (wordX PH.cells k = 0 ∨ wordX PH.cells k = 1) ∧
      (wordY PH.cells k = 0 ∨ wordY PH.cells k = 1) := fun k =>
    ⟨by rw [Prof.wordX_cells]; split_ifs <;> simp, by rw [Prof.wordY_cells]; split_ifs <;> simp⟩
  have hpos : 1 ≤ M * p := by nlinarith
  have h0 := height_of_isCut PH (q := w + 1) (by omega) (by omega) c0
  have hM1 := height_of_isCut PH (q := M * p) hpos (by omega) cM
  have hsp0 := heightB_span PH.isConnectedSkew_cells
  simp only [heightB, wordHeight] at h0 hM1 hsp0
  simp only [Nat.add_sub_cancel] at h0
  rw [Nat.sub_add_cancel hpos] at hM1
  rw [hN'] at hsp0
  have e0 := card_headSupp hword p w 0
  have eM := card_headSupp hword p w M
  have s1 : ∑ r ∈ Finset.range (w + 1),
      (wordY PH.cells (0 * p + r) - wordX PH.cells (0 * p + r)) =
      ∑ i ∈ Finset.range (w + 1), (wordY PH.cells i - wordX PH.cells i) := by simp
  have s2 := Finset.sum_range_add (fun i => wordY PH.cells i - wordX PH.cells i) (M * p) (w + 1)
  rw [s1, h0] at e0
  rw [show M * p + (w + 1) = M * p + w + 1 by ring, hsp0, hM1] at s2
  have : ((headSupp PH.cells p w 0).card : ℤ) = ((headSupp PH.cells p w M).card : ℤ) + 2 := by
    linarith
  exact_mod_cast this

open SkewRestorationClock.Operators in
/-- **The cuts of the end heads of the mate** at `w + 1` and `M p` (`eq:samples`, `lem:paired`:
"a cut present in both source readings transfers to both mate readings"), for a nonribbon
outer. -/
def NonribbonEndCuts : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (χ.ω.width + 1) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1) * p)

open SkewRestorationClock.Operators in
/-- **`NonribbonPopulations` from the end cuts.** -/
theorem nonribbonPopulations_of_cuts (h : NonribbonEndCuts) : NonribbonPopulations := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  obtain ⟨m, P, v, hHeq⟩ := hH.exists_profile
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hpN : p ≤ (P.xi 0).toNat := by
      have h1 := Prof.span_cells (P := P)
      have h0 := P.xi_pos 0
      have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
      have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
      omega
    have hvar : diagramVariesSet H p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
      rw [hHeq, diagramVariesSet_translate P.isConnectedSkew_cells v p]
      exact variesSet_row (by omega) hpN
    have hle : (diagramVariesSet H p).card ≤ 2 := by
      rw [hvar]; exact Finset.card_le_two
    exact (heads_of_varies_le_two hH hp2 hM hw hspH hle).2
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    obtain ⟨c0, cM⟩ := h F χ p hχ hF hD H hH hS P v hHeq hM'
    have hN : Prof.span P = (M' + 1) * p + χ.ω.width := by
      have h1 := Prof.span_cells (P := P)
      have h0 := P.xi_pos 0
      have hs : Prof.span P = (P.xi 0).toNat := rfl
      have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
      rw [← hM']; omega
    have hwX : ∀ k, wordX H k = wordX P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordX_translate v P.isConnectedSkew_cells k
    have hwY : ∀ k, wordY H k = wordY P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordY_translate v P.isConnectedSkew_cells k
    have heq : ∀ j, headSupp H p χ.ω.width j = headSupp P.cells p χ.ω.width j := fun j => by
      simp only [headSupp, show wordX H = wordX P.cells from funext hwX,
        show wordY H = wordY P.cells from funext hwY]
    rw [heq, heq]
    rw [hM']
    exact headSupp_pop_of_cuts P (by omega) (by omega) hN c0 cM

end SkewRestorationClock.Ribbon
