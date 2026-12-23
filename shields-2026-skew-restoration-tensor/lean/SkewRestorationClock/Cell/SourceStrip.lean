/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/SourceStrip.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.SourceHeads
import SkewRestorationClock.Cell.CopyGram
import SkewRestorationClock.Cell.CopyStripHead
import SkewRestorationClock.Cell.FreeFirstAssembly

/-!
# The source border of a strip source: caps from `capIdentification_strip_pair`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the source a free neutral head and the terminal head act
alike on `R_0`, and the terminal sum is common by `lem:paired`."

`strip_head_off_first_row`: every neutral head `neutralHead ω R p a`, `1 ≤ a ≤ M - 1`, of the strip
agrees off the first row with the neutral head at the first internal head (both agree with the
initial head `neutralHead ω R p 0`, `capIdentification_strip_pair`).
`hsrc_first_strip`: `hsrc_first` for the first border of a strip source, with the parent head
`N = neutralHead ω R p 1` and the caps `cA`, `cB` and the initial sum from the strip; the remaining
input is that the initial head of the child board agrees off the first row with the neutral head of
the strip at the window of the cell (`hchild`: the child board is a window of the strip board).

Scope.  These theorems concern a source border (a `BorderHeads` built from occurrences of the
prime in the source) of a strip `ω.compose R`.  For a row outer `R` the source has no occurrence of
a prime of span `≥ p` (`Strip.no_occurrence_row_strip`), so they are not instantiable for a row
source; they are algebraic reductions meant for composites `ω.compose A` whose cells are
components.  They are not results about the tied strip with a row source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **Every neutral head of a strip agrees with the first internal one off the first row.** -/
theorem strip_head_off_first_row {ω : MarkedInner} {s t p M : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) {R : Diagram}
    (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M) {a : ℕ} (ha1 : 1 ≤ a)
    (haM : a + 1 ≤ M) :
    ∀ i j, i ≠ 0 → neutralHead ω R p a i j = neutralHead ω R p 1 i j := by
  obtain ⟨-, cI⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow (a := a)
    (k := M - a) ha1 (by omega) (by omega)
  obtain ⟨-, cI1⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow (a := 1)
    (k := M - 1) le_rfl (by omega) (by omega)
  intro i j hi
  rw [cI.1 i j hi, cI1.1 i j hi]

/-- **`hsrc` for the first border of a strip source.**  The parent head is the neutral head
`N = neutralHead ω R p 1` of the strip (`neutralHead_eq_blk`), the caps `cA`, `cB` and the initial
sum come from `capIdentification_strip_pair`, `neutralHeadTurn_eq_adj` and `hsum_of_profiles'` (as
in `strip_cap_pair_for_mate`), and `hchild`, the only input beyond the strip, says that the initial
head of the child board agrees off the first row with the neutral head of the strip at the window
`ac` of the cell. -/
theorem hsrc_first_strip {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hl : LowEnds CH IH ω p R)
    (E : EndHeads LambdaField ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
    (hEA2 : E.A (-1) = Operators.blk
      (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
      (ω.width + 1))
    {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (Prof.span PF + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s') (hs' : p + ω.width = s')
    (hBL : B.L = Prof.properPaddedInverse PF)
    {LY : Matrix (Fin (s' + 1)) (Fin (s' + 1)) LambdaField} {CY IY : Finset (Fin (s' + 1))}
    (hY : IsPaddedInverse (mulMat s' jtSeries) LY CY IY) (h0Y : (0 : Fin (s' + 1)) ∉ CY)
    (hlY : Fin.last s' ∉ IY) (c1 : IsCut LY (ω.width + 1)) (c2 : IsCut LY p)
    (hBY : B.Y = antiT LY)
    (hgram : ∀ i, i ≤ ω.width → coeff i (boardW s' LY jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 ≤ M)
    (hchild : ∀ i j, i ≠ 0 →
      Operators.blk (projOp s' LY jtSeries) 0 0 (ω.width + 1) i j = neutralHead ω R p ac i j) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hpos : 0 < M := by omega
  have hw : ω.width ≤ Prof.span PF := by rw [hspan]; omega
  obtain ⟨cJ, cI⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow
    (a := 1) (k := M - 1) (by omega) (by omega) (by omega)
  have hadj := neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow (a := 1) (k := M - 1) (by omega)
    (by omega) (by omega)
  have hNblk : neutralHead ω R p 1 =
      Operators.blk (projOp (Prof.span PF) B.L jtSeries) p p (ω.width + 1) := by
    rw [hBL, neutralHead_eq_blk PF hPF p 1, one_mul]
  have hgm := gram_mate_eq_of_lowEnds hH h0 hlast hω hp hf hR hw hl
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  refine hsrc_first hW0 E B hpt hps hs' hY h0Y hlY c1 c2 hBY hgram (neutralHead ω R p 0)
    (neutralHeadTurn ω R p 0) ?_ ?_ ?_ ?_
  · intro i j hi
    rw [← hNblk, hchild i j hi, strip_head_off_first_row hω hp hf hph hR hspR hRrow hM hac1 hacM
      i j hi]
  · rw [← hNblk]; exact cI.1
  · rw [← hNblk, hgm, ← hadj]; exact cJ
  · have hcp : cellProfile (ω.compose R) = ⟨r + 1, PF⟩ := cellProfile_of_cells PF hPF
    rw [hEA1, hEA2, neutralHead_zero, neutralHeadTurn_zero, hcp]
    exact (Compensation.hsum_of_profiles' PF PH hm hS
      (by have := Nat.mul_pos hpos (by omega : 0 < p); omega) 0 (ω.width + 1)).symm

/-- **`hsrc` for the last border of a strip source** (turned read).  The head at `p` of the turned
parent is, by star duality at the reflected window `(M - 1) p`, the adjoint of the neutral head
`N' = neutralHead ω R p (M - 1)`; the child end `Y` is the last cell, whose terminal head acts like
`N'` on `R_0` (`hterm`: the paper's "a free neutral head and the terminal head act alike on `R_0`");
the caps are those of the strip at the windows `M - 1` and `1`. -/
theorem hsrc_last_strip {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hl : LowEnds CH IH ω p R)
    (E : EndHeads LambdaField ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
    (hEA2 : E.A (-1) = Operators.blk
      (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
      (ω.width + 1))
    {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (Prof.span PF + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s')
    (hBL : B.L = antiT (Prof.properPaddedInverse PF))
    (hc1 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p))
    (hc2 : IsCut (Prof.properPaddedInverse PF) ((M - 1) * p + (ω.width + 1)))
    (hgramP : ∀ i, i ≤ ω.width →
      coeff i (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (hterm : ∀ x, rhoRow ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp s' B.Y jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω R p (M - 1) *ᵥ x) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hpos : 0 < M := by omega
  have hw : ω.width ≤ Prof.span PF := by rw [hspan]; omega
  obtain ⟨cJ, cI⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow
    (a := M - 1) (k := 1) (by omega) (by omega) le_rfl
  have hadj := neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow (a := M - 1) (k := 1) (by omega)
    (by omega) le_rfl
  have hgm := gram_mate_eq_of_lowEnds hH h0 hlast hω hp hf hR hw hl
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  have hNblk : neutralHead ω R p (M - 1) = Operators.blk
      (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ((M - 1) * p)
      ((M - 1) * p) (ω.width + 1) := neutralHead_eq_blk PF hPF p (M - 1)
  -- star duality for the source board at the reflected window
  have hLp := Prof.isPaddedInverse_properPaddedInverse PF
  obtain ⟨hL', h0', hl'⟩ := Ribbon.board_antiT hLp (Prof.properPadded_zero_notMem PF)
    (Prof.properPadded_last_notMem PF)
  have hU : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hLp (Prof.properPadded_zero_notMem PF)]; exact one_ne_zero
  have hU' : constantCoeff
      (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) ≠ 0 := by
    have := hL'
    rw [← toep_eq_mulMat_gen] at this
    rw [Domino.constantCoeff_unitU (by rwa [toep_eq_mulMat_gen] at this) h0']
    exact one_ne_zero
  have hmwa : (M - 1) * p + (ω.width + 1) + p = Prof.span PF + 1 := by
    rw [hspan]
    have : M * p = (M - 1) * p + p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have k1 : IsCut (antiT (Prof.properPaddedInverse PF)) p :=
    isCut_antiT_of _ (by
      rw [show Prof.span PF + 1 - p = (M - 1) * p + (ω.width + 1) by omega]; exact hc2)
  have k2 : IsCut (antiT (Prof.properPaddedInverse PF)) (p + (ω.width + 1)) :=
    isCut_antiT_of _ (by
      rw [show Prof.span PF + 1 - (p + (ω.width + 1)) = (M - 1) * p by omega]; exact hc1)
  have key := blk_projOp_antiT_adj (w := ω.width) (m := Prof.span PF) (a := (M - 1) * p)
    (a' := p) hmwa hc1 hc2 k1 k2 hU hU'
  have key' : Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
      p p (ω.width + 1) = adj (Operators.gram ω.width
        (boardW (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
        ((M - 1) * p) ((M - 1) * p) (ω.width + 1)) := by
    unfold boardW wOf
    rw [← mul_assoc]
    exact key
  refine hsrc_of_pair hW0 E (neutralHead ω R p (M - 1)) (neutralHead ω R p 0)
    (neutralHeadTurn ω R p 0) _ cI.1 ?_ ?_ ?_
  · rw [hgm, ← hadj]; exact cJ
  · have hcp : cellProfile (ω.compose R) = ⟨r + 1, PF⟩ := cellProfile_of_cells PF hPF
    rw [hEA1, hEA2, neutralHead_zero, neutralHeadTurn_zero, hcp]
    exact (Compensation.hsum_of_profiles' PF PH hm hS
      (by have := Nat.mul_pos hpos (by omega : 0 < p); omega) 0 (ω.width + 1)).symm
  · intro x hx
    rw [headSum_eq, hBL, key', gram_congr hgramP, hNblk, Matrix.add_mulVec, hterm x hx,
      ← hNblk, Matrix.add_mulVec]
    exact add_comm _ _

/-- **`hsrc` for an interior border of a strip source with equal cells** (`hBY : B.Y = antiT B.L`).
The head at `p` of the turned child is the adjoint of the initial head of the child, which agrees
off the first row with the neutral head `N = neutralHead ω R p ac` of the strip at the window of the
cell (`hchild`); the terminal head of the child acts like `N` on `R_0` (`hterm`: "a free neutral
head and the terminal head act alike on `R_0`"); the caps are those of the strip at `ac` and
`M - ac`. -/
theorem hsrc_interior_strip {r r' : ℕ} {PF : Profile (r + 1)} (PH : Profile (r' + 1))
    {ω : MarkedInner} {s t p M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {R : Diagram} (hR : IsConnectedSkew R) (hspR : span R = M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ M → wordY R i = 0) (hM : 2 ≤ M)
    (hPF : PF.cells = ω.compose R) (hspan : Prof.span PF = M * p + ω.width)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH)
      CH IH)
    (h0 : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlast : Fin.last (Prof.span PF) ∉ IH)
    (hl : LowEnds CH IH ω p R)
    (E : EndHeads LambdaField ω.width
      (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (ω.width + 1))
    (hEA2 : E.A (-1) = Operators.blk
      (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
      (ω.width + 1))
    {m t₁ s' : ℕ} (B : BorderHeads jtSeries m (s' + 1) t₁ s')
    (hpt : p + ω.width ≤ t₁) (hps : p + ω.width ≤ s') (hs' : p + ω.width = s')
    {CY IY : Finset (Fin (s' + 1))} (hY : IsPaddedInverse (mulMat s' jtSeries) B.L CY IY)
    (h0Y : (0 : Fin (s' + 1)) ∉ CY) (hlY : Fin.last s' ∉ IY) (c1 : IsCut B.L (ω.width + 1))
    (c2 : IsCut B.L p) (hBY : B.Y = antiT B.L)
    (hgram : ∀ i, i ≤ ω.width → coeff i (boardW s' B.L jtSeries) =
      coeff i (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries))
    {ac : ℕ} (hac1 : 1 ≤ ac) (hacM : ac + 1 ≤ M)
    (hchild : ∀ i j, i ≠ 0 →
      Operators.blk (projOp s' B.L jtSeries) 0 0 (ω.width + 1) i j = neutralHead ω R p ac i j)
    (hterm : ∀ x, rhoRow ω.width
        (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp s' B.L jtSeries) p p (ω.width + 1) *ᵥ x =
        neutralHead ω R p ac *ᵥ x) :
    ∀ x, rhoRow ω.width (boardW (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x
        = 0 → B.headSum p ω.width hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x := by
  have hpos : 0 < M := by omega
  have hw : ω.width ≤ Prof.span PF := by rw [hspan]; omega
  obtain ⟨cJ, cI⟩ := capIdentification_strip_pair hω hp hf hph hR hR hspR hRrow
    (a := ac) (k := M - ac) hac1 (by omega) (by omega)
  have hadj := neutralHeadTurn_eq_adj hω hp hf hR hspR hRrow (a := ac) (k := M - ac)
    (by omega) (by omega) (by omega)
  have hgm := gram_mate_eq_of_lowEnds hH h0 hlast hω hp hf hR hw hl
  have hW0 := constantCoeff_boardW_ne_zero hH h0 hlast
  refine hsrc_of_pair hW0 E (neutralHead ω R p ac) (neutralHead ω R p 0)
    (neutralHeadTurn ω R p 0) _ cI.1 ?_ ?_ ?_
  · rw [hgm, ← hadj]; exact cJ
  · have hcp : cellProfile (ω.compose R) = ⟨r + 1, PF⟩ := cellProfile_of_cells PF hPF
    rw [hEA1, hEA2, neutralHead_zero, neutralHeadTurn_zero, hcp]
    exact (Compensation.hsum_of_profiles' PF PH hm hS
      (by have := Nat.mul_pos hpos (by omega : 0 < p); omega) 0 (ω.width + 1)).symm
  · intro x hx
    have hcap : InitialCap (Operators.blk (projOp s' B.L jtSeries) 0 0 (ω.width + 1))
        (neutralHead ω R p ac) := fun i j hi => (hchild i j hi).symm
    rw [headSum_eq, hBY, child_turn_head hs' hY h0Y hlY c1 c2, gram_congr hgram,
      Matrix.add_mulVec, end_pair_action _ _ hcap x hx, hterm x hx, Matrix.add_mulVec]

end SkewRestorationClock.Cell
