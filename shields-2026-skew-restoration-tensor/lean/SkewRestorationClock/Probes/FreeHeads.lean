/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/FreeHeads.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.CoveredSplit
import SkewRestorationClock.Cell.AdmissionCases

/-!
# The sandwich at a free head from `FirstHeadBetween`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`: "It suffices that the first internal head in one read lie between its actual
caps") and «The nonspanning reference on a free pair» (`lem:native-pair`: "the actual spanning
support lies between the two real caps").

`Cell.FirstHeadBetween C I a b w` for the proper board of the mate profile (`C`, `I` the selected
columns and rows), at the head window `a = j p` and the terminal window `b = M p`, is the sandwich
at the head `j` in the selection reading: the initial inclusion `Incl w a` and the terminal
inclusion.  `freeHeadAt_of_between` turns it into `FreeHeadAt`.  The half-turn exchanges the
initial and terminal heads and complements the supports (`headSupp_rotate`), so the sandwich at the
head `j` of `H` is the sandwich at the head `M - j` of the half-turn (`freeHeadAt_rotate_iff`); the last
internal head is the first internal head of the half-turn.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock
  SkewRestorationClock.Cell Matrix

/-- **`FreeHeadAt` from `Cell.FirstHeadBetween` of the board of the mate profile.** -/
theorem freeHeadAt_of_between {r : ℕ} (P : Profile (r + 1)) {p w M j : ℕ} (hp : 1 ≤ p)
    (hconn : IsConnectedSkew P.cells) (hN : Prof.span P = M * p + w) (hj1 : 1 ≤ j) (hjM : j < M)
    (hw : w < p) (hw0 : 0 + (w + 1) ≤ Prof.span P + 1) (hws : j * p + (w + 1) ≤ Prof.span P + 1)
    (hbm : M * p + w = Prof.span P)
    (hB : Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol P))
      (Finset.univ.image (Prof.properRow P)) (j * p) (M * p) w hbm hw0 hws) :
    FreeHeadAt P.cells p w M j := by
  classical
  have hword : ∀ k, wordX P.cells k = 0 ∨ wordX P.cells k = 1 := fun k => by
    rw [Prof.wordX_cells]; split_ifs <;> simp
  have hwordY : ∀ k, wordY P.cells k = 0 ∨ wordY P.cells k = 1 := fun k => by
    rw [Prof.wordY_cells]; split_ifs <;> simp
  have hjp : 0 < j * p := Nat.mul_pos (by omega) (by omega)
  have hmp : j * p ≤ M * p := Nat.mul_le_mul_right p hjM.le
  have hjlt : j * p < M * p := Nat.mul_lt_mul_of_pos_right hjM (by omega)
  obtain ⟨hAj, hTc, hTr⟩ := hB
  constructor
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    cases ℓ
    · simp only [support] at hs ⊢
      by_contra hne
      have hX0 : wordX P.cells (0 * p + r) = 1 := by
        rcases hword (0 * p + r) with h | h
        · exfalso; apply hne; rw [h]; norm_num
        · exact h
      have hmem0 : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel 0 w hw0 (Finset.univ.image (Prof.properRow P)) :=
        (mem_winSel_rows P hw0 _).mpr ⟨by simpa using hX0, by simp; omega⟩
      have hmemj := hAj.1 hmem0
      have := ((mem_winSel_rows P hws _).mp hmemj).1
      simp only at this
      omega
    · simp only [support] at hs ⊢
      by_cases hr0 : r = 0
      · subst hr0; simpa using wordY_zero P.cells
      · have hx : (⟨r, hr⟩ : Fin (w + 1)) ∈ winSel (j * p) w hws
            (Finset.univ.image (Prof.properCol P)) :=
          (mem_winSel_cols P hws _).mpr ⟨hs, by simp; omega⟩
        rcases Finset.mem_insert.mp (hAj.2 hx) with h | h
        · exfalso; apply hr0; simpa [Fin.ext_iff] using h
        · simpa using ((mem_winSel_cols P hw0 _).mp h).1
  · rintro ⟨ℓ, r⟩ hmem
    rw [mem_headSupp_iff] at hmem ⊢
    obtain ⟨hr, hs⟩ := hmem
    refine ⟨hr, ?_⟩
    cases ℓ
    · -- X: an unselected terminal row is an unselected row of the head
      simp only [support] at hs ⊢
      have hXM : wordX P.cells (M * p + r) = 0 := by
        rcases hword (M * p + r) with h | h
        · exact h
        · exfalso; rw [h] at hs; norm_num at hs
      have hrw : r < w := by
        by_contra hge
        have hrw' : r = w := by omega
        subst hrw'
        have hs' : Prof.span P = (P.xi 0).toNat := rfl
        have e : M * p + r = SkewGluing.span P.cells := by rw [Prof.span_cells]; omega
        rw [e, wordX_span hconn] at hXM
        exact absurd hXM (by norm_num)
      have hnot : (⟨M * p + r, by omega⟩ : Fin (Prof.span P + 1)) ∉
          Finset.univ.image (Prof.properRow P) := by
        rw [Domino.mem_properRow_iff]
        simp [hXM]
      have h2 := hTr r hrw (by simpa using hnot)
      rcases hword (j * p + r) with h | h
      · rw [h]; norm_num
      · exfalso
        apply h2
        rw [Domino.mem_properRow_iff]
        refine ⟨by simpa using h, fun e => ?_⟩
        have := congrArg Fin.val e
        simp at this
        omega
    · simp only [support] at hs ⊢
      have hmem' : (⟨M * p + r, by omega⟩ : Fin (Prof.span P + 1)) ∈
          Finset.univ.image (Prof.properCol P) := by
        rw [Domino.mem_properCol_iff]
        refine ⟨by simpa using hs, fun h => ?_⟩
        have := congrArg Fin.val h
        simp at this; omega
      have h2 := hTc r (by omega) hmem'
      rw [Domino.mem_properCol_iff] at h2
      simpa using h2.1

/-- **The heads of the half-turn are the reflected complements of the heads.** -/
theorem headSupp_rotate {B : Diagram} {p w M : ℕ} (hB : IsConnectedSkew B) (hN : span B = M * p + w)
    {k : ℕ} (hk : k ≤ M) (ℓ : Label) (r : ℕ) :
    (ℓ, r) ∈ headSupp (rotate B) p w k ↔
      r ≤ w ∧ (ℓ.swap, w - r) ∉ headSupp B p w (M - k) := by
  rw [mem_headSupp_iff, mem_headSupp_iff]
  have hbin := fun q => word_binary hB q
  have hkp : k * p + r ≤ span B ∨ w < r := by
    by_cases hr : r ≤ w
    · left
      have := Nat.mul_le_mul_right p hk; omega
    · right; omega
  constructor
  · rintro ⟨hr, hs⟩
    have hr' : r ≤ w := by omega
    refine ⟨hr', fun h => ?_⟩
    obtain ⟨-, hs'⟩ := h
    have hq : span B - (k * p + r) = (M - k) * p + (w - r) := by
      have h1 : (M - k) * p + k * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hle : k * p + r ≤ span B := by
      have := Nat.mul_le_mul_right p hk; omega
    cases ℓ
    · simp only [support, Label.swap] at hs hs'
      rw [wordX_rotate hB hle, hq] at hs
      omega
    · simp only [support, Label.swap] at hs hs'
      rw [wordY_rotate hB hle, hq] at hs
      omega
  · rintro ⟨hr, hnot⟩
    refine ⟨by omega, ?_⟩
    have hle : k * p + r ≤ span B := by
      have := Nat.mul_le_mul_right p hk; omega
    have hq : span B - (k * p + r) = (M - k) * p + (w - r) := by
      have h1 : (M - k) * p + k * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    have hnot' := hnot
    cases ℓ
    · simp only [support, Label.swap] at hnot' ⊢
      rw [wordX_rotate hB hle, hq]
      have := (hbin ((M - k) * p + (w - r))).2
      by_contra hne
      apply hnot'
      refine ⟨by omega, ?_⟩
      omega
    · simp only [support, Label.swap] at hnot' ⊢
      rw [wordY_rotate hB hle, hq]
      have := (hbin ((M - k) * p + (w - r))).1
      by_contra hne
      apply hnot'
      refine ⟨by omega, ?_⟩
      omega

/-- The inclusions between the heads of the half-turn are the reversed inclusions between the heads. -/
theorem headSupp_rotate_subset_iff {B : Diagram} {p w M : ℕ} (hB : IsConnectedSkew B)
    (hN : span B = M * p + w) {k k' : ℕ} (hk : k ≤ M) (hk' : k' ≤ M) :
    headSupp (rotate B) p w k ⊆ headSupp (rotate B) p w k' ↔
      headSupp B p w (M - k') ⊆ headSupp B p w (M - k) := by
  have key : ∀ {k k' : ℕ}, k ≤ M → k' ≤ M →
      headSupp (rotate B) p w k ⊆ headSupp (rotate B) p w k' →
      headSupp B p w (M - k') ⊆ headSupp B p w (M - k) := by
    intro k k' hk hk' h
    rintro ⟨ℓ, r⟩ hx
    by_contra hnot
    have hr : r ≤ w := by
      have := (mem_headSupp_iff B p w (M - k') ℓ r).mp hx; omega
    have h1 : (ℓ.swap, w - r) ∈ headSupp (rotate B) p w k := by
      rw [headSupp_rotate hB hN hk]
      refine ⟨by omega, ?_⟩
      rw [Label.swap_swap, show w - (w - r) = r by omega]
      exact hnot
    have h2 := h h1
    rw [headSupp_rotate hB hN hk'] at h2
    obtain ⟨-, h3⟩ := h2
    rw [Label.swap_swap, show w - (w - r) = r by omega] at h3
    exact h3 hx
  refine ⟨key hk hk', fun h => ?_⟩
  rintro ⟨ℓ, r⟩ hx
  rw [headSupp_rotate hB hN hk] at hx
  rw [headSupp_rotate hB hN hk']
  exact ⟨hx.1, fun h3 => hx.2 (h h3)⟩

/-- **The sandwich at the head `j` of `B` is the sandwich at the head `M - j` of the half-turn.** -/
theorem freeHeadAt_rotate_iff {B : Diagram} {p w M j : ℕ} (hB : IsConnectedSkew B)
    (hN : span B = M * p + w) (hj : j ≤ M) :
    FreeHeadAt B p w M j ↔ FreeHeadAt (rotate B) p w M (M - j) := by
  unfold FreeHeadAt
  rw [headSupp_rotate_subset_iff hB hN (by omega) (by omega),
    headSupp_rotate_subset_iff hB hN (by omega) (by omega)]
  rw [show M - (M - j) = j by omega, Nat.sub_zero, Nat.sub_self]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

/-- **The free heads, as `FirstHeadBetween` of the board of the mate profile.**  Each non-thin head
of a nonribbon outer is covered by a matched component or satisfies `Cell.FirstHeadBetween` at its
window `j p` against the terminal window `M p` (the head lies between its actual caps, in the
selection reading of `lem:include`).  For `j = 1` this is the conclusion of `prop:admission`'s
first-head argument (`Cell.firstHeadBetween_of_lower`, `Cell.firstHeadBetween_of_incl`,
`Cell.firstHeadBetween_of_diag`, `Cell.firstHeadBetween_zero_row`: inputs the free cuts at `p`,
`p + w + 1` and `M p`, `eq:free-first` and the initial inclusion `Incl w p`); for `j = M - 1` it is the
same for the half-turn (`freeHeadAt_rotate_iff`); for the heads in between it is the first sentence
of `lem:native-pair` (`Compensation.SpanningSupportBetween`, not derived). -/
def NonThinHeadsBetween : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F → ∀ j, 1 ≤ j → j < span χ.D → ¬ ThinAt χ.D j →
          CoveredHeadAt' H p χ.ω.width j ∨
          ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
            ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
              (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
              (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
              Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
                (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

/-- **`NonribbonNonThinHeads` from the heads between their caps.** -/
theorem nonribbonNonThinHeads_of_between (h : NonThinHeadsBetween) : NonribbonNonThinHeads := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hth
  rcases h n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hth with hc | hf
  · exact Or.inl hc
  · right
    obtain ⟨hspanF, -, hM, hp2, hw⟩ := hχ.span_data hF
    have hFc : IsConnectedSkew F := by
      obtain ⟨t, ht⟩ := hF
      rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
    have hspH : span H = span χ.D * p + χ.ω.width := by
      rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
    obtain ⟨m, P, v, hHeq⟩ := hH.exists_profile
    have hs : Prof.span P = (P.xi 0).toNat := rfl
    have h0 := P.xi_pos 0
    have h1 := Prof.span_cells (P := P)
    have h2 : span H = span P.cells := by rw [hHeq, SkewGluing.span_translate]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hpN : p ≤ (P.xi 0).toNat := by
        have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
        omega
      have hvar : diagramVariesSet H p = {(Label.Y, 0), (Label.X, (P.xi 0).toNat % p)} := by
        rw [hHeq, diagramVariesSet_translate P.isConnectedSkew_cells v p]
        exact variesSet_row (by omega) hpN
      have hle : (diagramVariesSet H p).card ≤ 2 := by
        rw [hvar]; exact Finset.card_le_two
      exact (heads_of_varies_le_two hH hp2 hM hw hspH hle).1 j hj1 hjM
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      have hN : Prof.span P = span χ.D * p + χ.ω.width := by omega
      have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
        have h3 : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
        omega
      have hws : j * p + (χ.ω.width + 1) ≤ Prof.span P + 1 := by
        have h3 : (j + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
        have h4 : (j + 1) * p = j * p + p := by ring
        omega
      have hB := hf P v hHeq hw0 hws hN.symm
      have := freeHeadAt_of_between P (by omega) P.isConnectedSkew_cells hN hj1 hjM hw hw0 hws
        hN.symm hB
      have hwX : ∀ k, wordX H k = wordX P.cells k := fun k => by
        rw [hHeq]; exact Operators.wordX_translate v P.isConnectedSkew_cells k
      have hwY : ∀ k, wordY H k = wordY P.cells k := fun k => by
        rw [hHeq]; exact Operators.wordY_translate v P.isConnectedSkew_cells k
      have heq : ∀ j, headSupp H p χ.ω.width j = headSupp P.cells p χ.ω.width j := fun j => by
        simp only [headSupp, show wordX H = wordX P.cells from funext hwX,
          show wordY H = wordY P.cells from funext hwY]
      unfold FreeHeadAt
      rw [heq, heq, heq]
      exact this

/-- **`FirstHeadBetween` of the mate board at the head `j` from its named inputs.**  The cut at the
terminal window `M p` is `nonribbonEndCuts`; the cuts at `j p` and `j p + w + 1` (the free cuts),
the initial inclusion `Incl w (j p)` (strict lower triangularity of the deviation of `lem:enter`,
or the tied and diagonal cases of `prop:admission`) and `eq:free-first` (`hfree`: the head at `j p`
agrees with the terminal head on `R_0`) are inputs. -/
theorem firstHeadBetween_of_inputs {r : ℕ} (PH : Profile (r + 1)) {p w M j : ℕ}
    (hbm : M * p + w = Prof.span PH) (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1)
    (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
    (ca : IsCut (Prof.properPaddedInverse PH) (j * p))
    (caw : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (cb : IsCut (Prof.properPaddedInverse PH) (M * p))
    (hinc : Incl w (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p) (w + 1) *ᵥ x =
        blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws :=
  Cell.firstHeadBetween_of_incl hbm (Prof.isPaddedInverse_properPaddedInverse PH)
    (Prof.properPadded_zero_notMem PH) (Prof.properPadded_last_notMem PH) hw0 hws ca caw cb hinc hfree

/-- **`thm:pitch` from the ribbon head inclusions, the layout with thin runs, the thin heads and the
non-thin heads between their caps.** -/
theorem thmPitch_of_layoutT_between (hsel : RibbonSelIncl) (hT : NonribbonLayoutT)
    (hlow : NonribbonThinLower) (hB : NonThinHeadsBetween) : ThmPitch :=
  thmPitch_of_layoutT_nonThin hsel hT hlow (nonribbonNonThinHeads_of_between hB)

end SkewRestorationClock.Ribbon
