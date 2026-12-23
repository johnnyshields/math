/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CoveredSplit.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.HeadWindows
import SkewRestorationClock.Cell.Admission

/-!
# The non-thin heads: covered by a matched component, or free

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` for a nonribbon
outer (`lem:windows`, `prop:admission`, `lem:private-return`).

A head of the mate that is not thin (in the sense of the source `D`) is either inside a large
interval of the mate, where its words are those of a matched component `Y` of span `l p + w`, `l ≥ 1`
(`CoveredHeadAt'`), or free.  The source diagonals do not decide which: the large intervals of the
mate need not sit at the positions of the components of the source (`lem:windows` fixes them only up
to the multiset of functions), so a head that is thick in `D` can be free in `H`, and the thin/covered
split of the heads does not exhaust the heads; the free heads have their own statement
(`NonribbonFreeHead`: the sandwich directly, the conclusion of the free-head chain of
`sec:cell`, `sec:grid`, `sec:compensation`).

* `ySandwich_of_varies_le_two`: a component with `l ≥ 2` and at most two varying residues has its
  heads between its end heads.
* `ySandwich_of_admission`: for `l = 1` (a cell component, `Y = K`) the sandwich is the support
  inclusion of `lem:admit-test` (`Cell.TerminalInInitial`).
* `sandwich_of_covered'`: the sandwich at a covered head, the end heads of `Y` being those of `H`
  by `Windows.WindowsAgree` (`headSupp_zero_eq`, `headSupp_last_eq`); only the supports of the head of
  `Y` and of `H` at the head `j` are named (the words of the mate on the interval).
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

/-- The heads of `Y` lie between its terminal and initial head. -/
def HeadSandwich (Y : Diagram) (p w l : ℕ) : Prop :=
  ∀ k, k ≤ l → headSupp Y p w k ⊆ headSupp Y p w 0 ∧ headSupp Y p w l ⊆ headSupp Y p w k

theorem ySandwich_of_varies_le_two {Y : Diagram} {p w l : ℕ} (hY : IsConnectedSkew Y)
    (hp : 2 ≤ p) (hl : 2 ≤ l) (hw : w < p) (hN : span Y = l * p + w)
    (hV : (diagramVariesSet Y p).card ≤ 2) : HeadSandwich Y p w l := by
  obtain ⟨hmid, -⟩ := heads_of_varies_le_two hY hp hl hw hN hV
  have hl0 : headSupp Y p w l ⊆ headSupp Y p w 0 :=
    (hmid 1 le_rfl (by omega)).2.trans (hmid 1 le_rfl (by omega)).1
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨fun _ h => h, hl0⟩
  rcases hk.lt_or_eq with hkl | rfl
  · exact hmid k hk0 hkl
  · exact ⟨hl0, fun _ h => h⟩

/-- **A cell component** (`l = 1`, `Y = K`): the sandwich is the support inclusion of
`lem:admit-test`. -/
theorem ySandwich_of_admission {Y : Diagram} {p w : ℕ} (h : Cell.TerminalInInitial p w Y) :
    HeadSandwich Y p w 1 := by
  have h10 : headSupp Y p w 1 ⊆ headSupp Y p w 0 := by
    rintro ⟨ℓ, r⟩ hm
    rw [mem_headSupp_iff] at hm ⊢
    obtain ⟨hr, hs⟩ := hm
    refine ⟨hr, ?_⟩
    simpa using h ℓ r (by omega) (by simpa using hs)
  intro k hk
  interval_cases k
  · exact ⟨fun _ h => h, h10⟩
  · exact ⟨h10, fun _ h => h⟩

/-- A head of `H` inside a matched component `Y` that opens at the head `a` and has span
`l p + w`, `l ≥ 1`: `Y` carries the sandwich of its heads, its end windows agree with those of `H`,
and its head at `j - a` has the support of the head `j` of `H`. -/
def CoveredHeadAt' (H : Diagram) (p w j : ℕ) : Prop :=
  ∃ (Y : Diagram) (a l : ℕ), a ≤ j ∧ j ≤ a + l ∧ 1 ≤ l ∧ IsConnectedSkew Y ∧
    span Y = l * p + w ∧ HeadSandwich Y p w l ∧ Windows.WindowsAgree p Y H ∧
    headSupp Y p w (j - a) = headSupp H p w j

/-- **The sandwich at a covered head.** -/
theorem sandwich_of_covered' {H : Diagram} {p w M j : ℕ} (hH : IsConnectedSkew H) (hp : 0 < p)
    (hw : w < p) (hM : 1 ≤ M) (hN : span H = M * p + w) (h : CoveredHeadAt' H p w j) :
    headSupp H p w j ⊆ headSupp H p w 0 ∧ headSupp H p w M ⊆ headSupp H p w j := by
  obtain ⟨Y, a, l, h1, h2, hl, hY, hlY, hYs, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, hj⟩ := h
  have hpY : p ≤ span Y := by
    have := Nat.mul_le_mul_right p hl; omega
  have hpH : p ≤ span H := by
    have := Nat.mul_le_mul_right p hM; omega
  have hf := headSupp_zero_eq hY hH hp hw hpY hpH hu
  have hlast := headSupp_last_eq hY hH hp hw hlY hN hl hM hv
  obtain ⟨k1, k2⟩ := hYs (j - a) (by omega)
  rw [hj, hf] at k1
  rw [hj, hlast] at k2
  exact ⟨k1, k2⟩

/-- **A free head**: the sandwich at the head `j` of the mate (the conclusion of the free-head
chain). -/
def FreeHeadAt (H : Diagram) (p w M j : ℕ) : Prop :=
  headSupp H p w j ⊆ headSupp H p w 0 ∧ headSupp H p w M ⊆ headSupp H p w j

/-- **The non-thin heads of a nonribbon outer**: each is covered by a matched component of the mate
or free. -/
def NonribbonNonThinHeads : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∀ j, 1 ≤ j → j < span χ.D → ¬ ThinAt χ.D j →
          CoveredHeadAt' H p χ.ω.width j ∨ FreeHeadAt H p χ.ω.width (span χ.D) j

/-- **The sandwich at a thin head** (the thin branch of `nonribbonSandwich_of_split`). -/
theorem sandwich_of_thin (hT : NonribbonThinIncl) {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D) {H : Diagram}
    (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < span χ.D) (hth : ThinAt χ.D j) :
    headSupp H p χ.ω.width j ⊆ headSupp H p χ.ω.width 0 ∧
      headSupp H p χ.ω.width (span χ.D) ⊆ headSupp H p χ.ω.width j := by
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
    exact (heads_of_varies_le_two hH hp2 hM hw hspH hle).1 j hj1 hjM
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
    have hs : Prof.span P = (P.xi 0).toNat := rfl
    have h0 := P.xi_pos 0
    have h1 := Prof.span_cells (P := P)
    have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
    have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
      have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
      omega
    have hN : Prof.span P = (M' + 1) * p + χ.ω.width := by rw [← hM']; omega
    have hjM' : j < M' + 1 := by rw [← hM']; exact hjM
    obtain ⟨hA, hB⟩ := hT F χ p hχ hF hD H hH hS P v hHeq hM' hw0 j hj1 hjM' hth
    have hincl := headSupp_incl_at_of_sel P (by omega) P.isConnectedSkew_cells hN hw0 hj1 hjM'
      hA hB
    have hwX : ∀ k, wordX H k = wordX P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordX_translate v P.isConnectedSkew_cells k
    have hwY : ∀ k, wordY H k = wordY P.cells k := fun k => by
      rw [hHeq]; exact Operators.wordY_translate v P.isConnectedSkew_cells k
    have heq : ∀ j, headSupp H p χ.ω.width j = headSupp P.cells p χ.ω.width j := fun j => by
      simp only [headSupp, show wordX H = wordX P.cells from funext hwX,
        show wordY H = wordY P.cells from funext hwY]
    rw [heq, heq, heq]
    rw [hM']
    exact hincl

/-- **`NonribbonSandwich` from the thin heads and the non-thin heads.** -/
theorem nonribbonSandwich_of_nonThin (hT : NonribbonThinIncl) (hN : NonribbonNonThinHeads) :
    NonribbonSandwich := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  by_cases hth : ThinAt χ.D j
  · exact sandwich_of_thin hT hχ hF hD hH hS hj1 hjM hth
  · rcases hN n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hth with hc | hf
    · exact sandwich_of_covered' hH (by omega) hw (by omega) hspH hc
    · exact hf

/-- **`thm:pitch` from the ribbon head inclusions, the layout with thin runs, the thin heads and the
non-thin heads.** -/
theorem thmPitch_of_layoutT_nonThin (hsel : RibbonSelIncl) (hT : NonribbonLayoutT)
    (hlow : NonribbonThinLower) (hN : NonribbonNonThinHeads) : ThmPitch :=
  thmPitch_of_heads hsel (nonribbonPrivate_of_runs (nonribbonRuns_of_layoutT hT))
    (nonribbonHeads_of (nonribbonSandwich_of_nonThin (nonribbonThinIncl_of_lower hlow) hN)
      nonribbonPopulations)

end SkewRestorationClock.Ribbon
