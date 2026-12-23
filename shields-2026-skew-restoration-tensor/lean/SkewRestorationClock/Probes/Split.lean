/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Split.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.CoveredWords
import SkewRestorationClock.Probes.HeadIncl

/-!
# The head sandwich for a nonribbon outer, split into thin and covered heads

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` for a nonribbon
outer.  A head `j` of the mate is *thin* when the four diagonals of `D` at `j - 1`, `j`, `M - j`,
`M - j - 1` are single cells (`ThinAt`): there the source word has the cuts at `j p`, `j p + w + 1`
in both readings that `lem:enter` needs, and the window inclusions of `lem:include` are the ribbon
argument.  Any other head lies in a large component, and its words are those of the matched
component (`lem:windows`).

* `NonribbonThinIncl`: the window inclusions at the thin heads (the statement of
  `NonribbonSelIncl` restricted to them).
* `CoveredHeadAt`: a head inside a matched component `Y`, whose end heads and the head itself have the
  supports of the corresponding heads of the mate.
* `sandwich_of_covered`: the sandwich at a covered head, from the sandwich of the component (at most
  two varying residues, `Probes/HeadsEquiv`).
* `nonribbonSandwich_of_split` and `thmPitch_of_layout_split`.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock SkewRestorationClock.Operators

/-- The head `j` of the outer `D` is thin: the diagonals `j - 1`, `j`, `M - j`, `M - j - 1` of `D`
are single cells. -/
def ThinAt (D : Diagram) (j : ℕ) : Prop :=
  heightB D (j - 1) = 1 ∧ heightB D j = 1 ∧ heightB D (span D - j) = 1 ∧
    heightB D (span D - j - 1) = 1

/-- **The window inclusions at the thin heads of a nonribbon outer.** -/
def NonribbonThinIncl : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1,
    ∀ j, 1 ≤ j → j < M' + 1 → ThinAt χ.D j →
      (∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH))) ∧
      (∀ hws : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
        Incl χ.ω.width ((M' + 1 - j) * p) hw0 hws
          ((Finset.univ.image (Prof.properRow PH)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol PH)).map Fin.revPerm.toEmbedding))

/-- The head `j` of `H` lies in the matched component `Y` of span `l p + w` that opens at the head
`a`: the first and the last head of `Y` have the supports of the first and the last head of `H`
(`lem:windows`: the first and last `p` diagonals of `Y` agree with those of `H`), and the head of
`Y` at `j - a` has the support of the head `j` of `H` (the words of `H` on the interval are those of
`Y`). -/
def CoveredHeadAt (H : Diagram) (p w M j : ℕ) : Prop :=
  ∃ (Y : Diagram) (a l : ℕ), a ≤ j ∧ j ≤ a + l ∧ IsConnectedSkew Y ∧ 2 ≤ l ∧
    span Y = l * p + w ∧ (diagramVariesSet Y p).card ≤ 2 ∧
    headSupp Y p w 0 = headSupp H p w 0 ∧ headSupp Y p w l = headSupp H p w M ∧
    headSupp Y p w (j - a) = headSupp H p w j

/-- **The covered heads of a nonribbon outer.** -/
def NonribbonCoveredHeads : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∀ j, 1 ≤ j → j < span χ.D → ¬ ThinAt χ.D j →
          CoveredHeadAt H p χ.ω.width (span χ.D) j

/-- **The sandwich at a covered head**, from the sandwich of the matched component. -/
theorem sandwich_of_covered {H : Diagram} {p w M j : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (h : CoveredHeadAt H p w M j) :
    headSupp H p w j ⊆ headSupp H p w 0 ∧ headSupp H p w M ⊆ headSupp H p w j := by
  obtain ⟨Y, a, l, h1, h2, hY, hl, hN, hV, hf, hlast, hj⟩ := h
  obtain ⟨hmid, -⟩ := heads_of_varies_le_two hY hp hl hw hN hV
  have hl0 : headSupp Y p w l ⊆ headSupp Y p w 0 :=
    (hmid 1 le_rfl (by omega)).2.trans (hmid 1 le_rfl (by omega)).1
  have key : ∀ k, k ≤ l → headSupp Y p w k ⊆ headSupp Y p w 0 ∧
      headSupp Y p w l ⊆ headSupp Y p w k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨fun _ h => h, hl0⟩
    rcases hk.lt_or_eq with hkl | rfl
    · exact hmid k hk0 hkl
    · exact ⟨hl0, fun _ h => h⟩
  obtain ⟨k1, k2⟩ := key (j - a) (by omega)
  rw [hj, hf] at k1
  rw [hj, hlast] at k2
  exact ⟨k1, k2⟩

/-- **`NonribbonSandwich` from the thin and the covered heads.** -/
theorem nonribbonSandwich_of_split (hT : NonribbonThinIncl) (hC : NonribbonCoveredHeads) :
    NonribbonSandwich := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM
  obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  by_cases hth : ThinAt χ.D j
  · obtain ⟨m, P, v, hHeq⟩ := hH.exists_profile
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
  · exact sandwich_of_covered hp2 hw (hC n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hth)

/-- **`thm:pitch` from the ribbon head inclusions, the layout inputs, and the thin and covered
heads of the nonribbon case.** -/
theorem thmPitch_of_layout_split (hsel : RibbonSelIncl) (hL : NonribbonLayout)
    (hT : NonribbonThinIncl) (hC : NonribbonCoveredHeads) : ThmPitch :=
  thmPitch_of_layout hsel hL (nonribbonSandwich_of_split hT hC) nonribbonPopulations

end SkewRestorationClock.Ribbon
