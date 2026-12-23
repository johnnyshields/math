/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitRestWeak.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SplitRestReduced
import SkewRestorationClock.Domino.ZeroCornerChart
import SkewRestorationClock.Operators.HeadsBothWeak

/-!
# `RibbonSelIncl` with `lem:neighbors` at the indices with `delta_j != 0` only

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, `prop:spanning`).

`lem:neighbors` assumes `delta_s != 0`.  The descent of `RibbonZeroCornerIncl` consumes the neighbor
identity `X_{j+1} = X_1` for two nonzero deviations only at the indices `j` with `delta_j != 0`
(`hnb_of_neighbors_delta_w`).  `SplitIdsW`, `spanning_lower_delta_w`,
`incl_zero_corner_of_split_w`, `RibbonSplitIdsW` and `ribbonZeroCornerIncl_of_splitIdsW` repeat
`SplitIds`, `spanning_lower_delta`, `incl_zero_corner_of_split`, `RibbonSplitIds` and
`ribbonZeroCornerIncl_of_splitIds` with that one clause weakened by the hypothesis
`delta_j != 0`; nothing else changes.

At a window with exactly one nonzero mate corner the clause is
`neighbors_both_blocks_of_chart_delta` (`neighbor_one_corner`), and a window with both mate corners
zero has `delta_j = 0`.  `RibbonNeighborBoth` is what remains: the clause at a window where both
mate corners are nonzero and `delta_j != 0`.  `ribbonSelIncl_of_neighborBoth_final`: `RibbonSelIncl`
from `RibbonNeighborBoth` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

section Spanning

variable {K : Type*} [Field K] {w : ℕ}

/-- **The spanning alternative: every deviation is strictly lower triangular**, with the neighbor
clause only at the indices with `δ_j ≠ 0`. -/
theorem spanning_lower_delta_w [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (μ : ℕ → K)
    (hstar : ∀ i, 1 ≤ i → i < M → Bp (M - i) = adj (Operators.gram w W) (Bm i))
    (hpair : ∀ i, 1 ≤ i → i < M → Bp i + Bm i = A + adj (Operators.gram w W) A + μ i • E0 w W) :
    ∃ S : HeadSplit w W M, S.A = A ∧
      (∀ i, 1 ≤ i → i < M → S.Bp i = Bp i ∧ S.Bm i = Bm i) ∧
      (∀ i, S.X i = S.Bp i - A - (corner (S.Bp i - A) / constantCoeff W) • E0 w W) ∧
      ((∀ i, 1 ≤ i → i < M →
          (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (Operators.gram w W) A) ≠ 0) →
          Bp i - A - (corner (Bp i - A) / constantCoeff W) • E0 w W = 0) →
        (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
          Transverse S u j 1 (j + 1)) →
        (∀ j, 1 ≤ j → j + 1 < M → S.delta j ≠ 0 → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 →
          S.X (j + 1) = S.X 1) →
        (∀ x : K⟦X⟧, SelfId S x 1) →
        (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i) →
        ∀ i, i ≤ M → ∀ a b : Fin (w + 1), a ≤ b → S.X i a b = 0) := by
  obtain ⟨S, hA, hB, hXdef, h0, hM, hr, hstS, hout⟩ := internalSplit2 hW M A Bp Bm μ hstar hpair
  refine ⟨S, hA, hB, hXdef, ?_⟩
  intro hX htr hboth hselfAll hself
  have hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0 := by
    intro i hi
    by_cases hint : 1 ≤ i ∧ i < M
    · have hBpi := (hB i hint.1 hint.2).1
      have hBmi := (hB i hint.1 hint.2).2
      have hBeq : S.B = adj (Operators.gram w W) A := by unfold HeadSplit.B; rw [hA]
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      rw [hBpi, hA] at hP
      rw [hBmi, hBeq] at hQ
      have hc : (corner (Bp i - A) ≠ 0 ∨ corner (Bm i - adj (Operators.gram w W) A) ≠ 0) := by
        rcases hi with h | h
        · left; rw [← hP]; exact mul_ne_zero h hW
        · right; rw [← hQ]; exact mul_ne_zero h hW
      rw [hXdef i, hBpi]
      exact hX i hint.1 hint.2 hc
    · obtain ⟨e1, e2⟩ := hout i hint
      exfalso
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      have hBeq : S.B = adj (Operators.gram w W) A := by unfold HeadSplit.B; rw [hA]
      rw [e1, hA, sub_self] at hP
      rw [e2, hBeq, sub_self] at hQ
      have c0 : corner (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) = 0 := rfl
      rw [c0] at hP hQ
      rcases hi with h | h
      · exact h (by simpa [hW] using hP)
      · exact h (by simpa [hW] using hQ)
  have hδ := delta_refl_of_star hW S hstS
  exact spanning_strict_lower hW S h0 hM (fun h => by simpa using hr 1 h) hselfAll hself htr
    (fun u hu => hnb_of_neighbors_delta_w hW S hXc (corner_D_zero hW S) hr hδ
      (fun j hj1 hjM u' hu' => htr u' hu' j hj1 hjM) hboth u hu)

end Spanning

/-- **The four identities of the descent for a head split**, with the neighbor clause only at the
indices with `δ_j ≠ 0`. -/
def SplitIdsW {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) : Prop :=
  (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
      Transverse S u j 1 (j + 1)) ∧
    (∀ j, 1 ≤ j → j + 1 < M → S.delta j ≠ 0 → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 →
      S.X (j + 1) = S.X 1) ∧
    (∀ x : K⟦X⟧, SelfId S x 1) ∧
    (∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i)

/-- **The inclusions at an internal head with zero plain mate corner**, from the head split of the
actual boards and the four identities of the descent. -/
theorem incl_zero_corner_of_split_w {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < M)
    (hz1 : blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1)
    (∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) → SplitIdsW S) →
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) L CH IH ∧
      Incl w (i * p) (by have := hwin i hi2; omega) (hwin i hi2) CH IH ∧
      Incl w (i * p) (by have := hwin i hi2; omega) (hwin i hi2)
        (IH.map Fin.revPerm.toEmbedding) (CH.map Fin.revPerm.toEmbedding) := by
  intro L m W Bp Bm hin
  classical
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have hcutsAll : ∀ j, j < M →
      (IsCut (Prof.properPaddedInverse PF) (j * p) ∧
        IsCut (Prof.properPaddedInverse PF) (j * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (j * p + (w + 1))) ∧
      (IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)) ∧ IsCut (antiT L) (j * p) ∧
        IsCut (antiT L) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, hF2, hH2⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hF2 hH2
    exact ⟨hF2, hH2⟩
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  -- the star duality
  have hstar : ∀ j, 1 ≤ j → j < M → Bm (M - j) = adj (Operators.gram w W) (Bp j) := by
    intro j hj1 hj2
    obtain ⟨-, c1, c2, -, -⟩ := hcutsAll j hj2
    obtain ⟨-, -, -, k1, k2⟩ := hcutsAll (M - j) (by omega)
    exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hU hU'
  have hstarP : ∀ j, 1 ≤ j → j < M → Bp (M - j) = adj (Operators.gram w W) (Bm j) := by
    intro j hj1 hj2
    have h := hstar (M - j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj2.le] at h
    rw [h, adj_adj hGu hsym]
  -- the bare corners
  have hcorBp : ∀ j, j < M → corner (Bp j) =
      blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨-, c1, c2, -, -⟩ := hcutsAll j hj
    exact corner_projOp_blk hH h0H (hwin j hj) c1 c2
  have hcorBm : ∀ j, j < M → corner (Bm j) =
      blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨-, -, -, k1, k2⟩ := hcutsAll j hj
    exact corner_projOp_blk hH' h0H' (hwin j hj) k1 k2
  -- the reference
  set c : LambdaField := corner (Bp s₀) / constantCoeff W with hc
  set A := Bp s₀ - c • E0 w W with hA
  have hcorA : corner A = 0 := by
    rw [hA, corner_sub]
    have : corner (c • E0 w W) = c * constantCoeff W := by
      unfold corner; rw [Matrix.smul_apply]; exact congrArg (c • ·) (corner_E0 W) |>.trans (by simp)
    rw [this, hc, div_mul_cancel₀ _ hW, sub_self]
  have hpair := hpair_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
    hcorner c
  choose! μ hμ using hpair
  obtain ⟨S, hSA, hSB, hXdef, hlow⟩ := spanning_lower_delta_w hW A Bp Bm μ hstarP hμ
  -- the deviation vanishes at the heads with a nonzero corner
  have hX : ∀ j, 1 ≤ j → j < M →
      (corner (Bp j - A) ≠ 0 ∨ corner (Bm j - adj (Operators.gram w W) A) ≠ 0) →
      Bp j - A - (corner (Bp j - A) / constantCoeff W) • E0 w W = 0 := by
    intro j hj1 hj2 hcj
    have hcj' : blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
        blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
      rcases hcj with h | h
      · left
        rw [corner_sub, hcorA, sub_zero, hcorBp j hj2] at h
        exact h
      · right
        rw [corner_sub, corner_adj hW, hcorA, sub_zero, hcorBm j hj2] at h
        exact h
    exact xzero_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
      hcorner c hj1 hj2 hcj'
  obtain ⟨htr, hboth, hselfAll, hself⟩ := hin S hSA hSB
  have hlowS := hlow hX htr hboth hselfAll hself
  -- the first-row differences at the spanning head
  obtain ⟨CH₁, IH₁, hH₁, -, -, hC1, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0
    (hwin s₀ hs2) hconjF hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  have hC1' : Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) (blk (projOp m L jtSeries) (s₀ * p) (s₀ * p) (w + 1) 0) :=
    fr_of_coeffVec_one hC1
  -- the deviation at the head `i`
  have hXi : S.X i = Bp i - A := by
    rw [hXdef i, (hSB i hi1 hi2).1, corner_sub, hcorA, hcorBp i hi2, hz1]
    simp
  have hlowrows : ∀ x y : Fin (w + 1), x ≠ 0 → x ≤ y →
      (blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) -
        blk (projOp m L jtSeries) 0 0 (w + 1)) x y = 0 := by
    intro x y hx hxy
    have e1 : blk (projOp m L jtSeries) (i * p) (i * p) (w + 1) -
        blk (projOp m L jtSeries) 0 0 (w + 1) =
        S.X i + ((Bp s₀ - blk (projOp m L jtSeries) 0 0 (w + 1)) - c • E0 w W) := by
      rw [hXi, hA]; change Bp i - _ = _; abel
    rw [e1, hC1', Matrix.add_apply, hlowS i (by omega) x y hxy]
    have hx0 : (e0 w : Fin (w + 1) → LambdaField) x = 0 := by
      simp [e0, hx]
    simp [E0, Matrix.vecMulVec_apply, hx0]
  -- both inclusions from the lower rows
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hweak := padded_col_le_row hH e he
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := hcutsAll i hi2
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, ⟨c0, c0', c0a, c0a'⟩⟩ := hcutsAll 0 (by omega)
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a' c0' c0a'
  obtain ⟨⟨i1, i2⟩, -, ⟨i3, i4⟩, -⟩ := hsrcIncl i hi1 hi2 CFx IFx hF
  have hinc := incl_both_of_lower_rows he hweak hH h0H hlH hF h0F hlF hχ (hwin i hi2)
    cF cF' f0' cFa cFa' f0a' cH cH' c0' cHa cHa' c0a' i1 i2 i3 i4
    (Nat.mul_pos hi1 hp) (exists_variation m) hlowrows
  exact ⟨CHx, IHx, hH, hinc.1, hinc.2⟩

/-- **The four identities of the descent, with the neighbor clause at `δ_j ≠ 0` only, hold for the
head split of the actual boards.** -/
def RibbonSplitIdsW : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Bm : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    ∀ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W →
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) → SplitIdsW S

/-- **`RibbonZeroCornerIncl` from the identities of the descent.** -/
theorem ribbonZeroCornerIncl_of_splitIdsW (h : RibbonSplitIdsW) : RibbonZeroCornerIncl := by
  classical
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm hns i hi1 hi2 hz1 _ hw0 hws
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨s₀, hs1, hs2, hcor⟩ := spanning_head_of_not_nosp PF PH hm hspanP hns
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨CH, IH, hH, i1, i3⟩ := incl_zero_corner_of_split_w PF PH hS hp1 hspanP h1 h2 hm hwpos hwin
    hconjF hconjH hsrcIncl hs1 hs2 hcor hi1 hi2 hz1 (h F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀
      hs1 hs2 hcor)
  obtain ⟨hc', hi'⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  have hwi := hwin i hi2
  exact ⟨incl_of_natSet_eq (by omega) hwi hw0 hws hc' hi' i1,
    incl_of_natSet_eq (by omega) hwi hw0 hws (natSet_map_rev_congr hm.symm _ _ hi')
      (natSet_map_rev_congr hm.symm _ _ hc') i3⟩

/-- **The corner relations of a head split matching the actual heads**: `λ_j^+ W_0` and
`λ_j^- W_0` are the plain and turned mate corners at the window `j p`. -/
theorem split_lam_of_pair {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    {s₀ : ℕ} :
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1)
    ∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      ∀ j, 1 ≤ j → j < M →
        S.lamP j * constantCoeff W = blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) ∧
        S.lamM j * constantCoeff W = blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
  intro L m W Bp Bm
  classical
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcuts : ∀ j, j < M →
      (IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)) ∧ IsCut (antiT L) (j * p) ∧
        IsCut (antiT L) (j * p + (w + 1))) := by
    intro j hj
    obtain ⟨_, -, hH2⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hj
    have e : j * p + w + 1 = j * p + (w + 1) := by omega
    rw [e] at hH2
    exact hH2
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [Operators.constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  intro S hSA hSB j hj1 hj2
  have hcorBp : corner (Bp j) = blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    obtain ⟨c1, c2, -, -⟩ := hcuts j hj2
    exact corner_projOp_blk hH h0H (hwin j hj2) c1 c2
  have hcorBm : corner (Bm j) = blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    obtain ⟨-, -, k1, k2⟩ := hcuts j hj2
    exact corner_projOp_blk hH' h0H' (hwin j hj2) k1 k2
  set c : LambdaField := corner (Bp s₀) / constantCoeff W with hc
  have hcorA : corner S.A = 0 := by
    rw [hSA, corner_sub]
    have : corner (c • E0 w W) = c * constantCoeff W := by
      unfold corner; rw [Matrix.smul_apply]; exact congrArg (c • ·) (corner_E0 W) |>.trans (by simp)
    rw [this, hc, div_mul_cancel₀ _ hW, sub_self]
  refine ⟨?_, ?_⟩
  · have h := lamP_mul S j
    rw [(hSB j hj1 hj2).1, corner_sub, hcorA, sub_zero, hcorBp] at h
    exact h
  · have h := lamM_mul S j
    simp only [HeadSplit.B] at h
    rw [(hSB j hj1 hj2).2, corner_sub, corner_adj hW, hcorA, sub_zero, hcorBm] at h
    exact h

/-- **`lem:neighbors`, two nonzero deviations, at a window with exactly one nonzero mate
corner.** -/
theorem neighbor_one_corner {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r : ℕ} (PF PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur) (hwpos : 0 < χ.ω.width)
    (hm : Prof.span PH = Prof.span PF) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit χ.ω.width W (span χ.D))
    (hxz : ∀ i, 1 ≤ i → i < span χ.D →
      (blk (hm ▸ Prof.properPaddedInverse PH) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∨
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) (i * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0) → S.X i = 0)
    (hSB : ∀ j, 1 ≤ j → j < span χ.D →
      S.Bp j = blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (j * p)
        (j * p) (χ.ω.width + 1) ∧
      S.Bm j = blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        (j * p) (j * p) (χ.ω.width + 1))
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 < span χ.D)
    (hone : (blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0) ∨
      (blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) ≠ 0 ∧
        blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
          (Fin.last χ.ω.width) = 0))
    (hX1 : S.X 1 ≠ 0) (hXk : S.X (j + 1) ≠ 0) : S.X (j + 1) = S.X 1 := by
  have z1 := fun h => hX1 (hxz 1 le_rfl (by omega) (Or.inl h))
  have z1' := fun h => hX1 (hxz 1 le_rfl (by omega) (Or.inr h))
  have zk := fun h => hXk (hxz (j + 1) (by omega) hj2 (Or.inl h))
  have zk' := fun h => hXk (hxz (j + 1) (by omega) hj2 (Or.inr h))
  have hb := neighbors_both_blocks_of_chart_delta hχ hF hD PF PH v hFeq hS hm hwpos hj1 hj2
    (not_not.mp z1) (not_not.mp z1') (not_not.mp zk) (not_not.mp zk') hone
  have e1 := hSB 1 le_rfl (by omega)
  have ek := hSB (j + 1) (by omega) hj2
  rcases hb with hb | hb
  · have hh : S.Bp 1 = S.Bp (j + 1) := by rw [e1.1, ek.1]; exact hb
    exact (X_eq_of_Bp_eq hW S hh).symm
  · have hh : S.Bm 1 = S.Bm (j + 1) := by rw [e1.2, ek.2]; exact hb
    exact (X_eq_of_Bm_eq hW S hh).symm

/-- **`lem:neighbors` for two nonzero deviations at a window where both mate corners are nonzero
and `δ_j ≠ 0`.** -/
def RibbonNeighborBoth : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → IsRibbon χ.D →
    ∀ {r : ℕ} (PF : Profile (r + 1)) (v : ℤ × ℤ), F = translate v PF.cells →
    ∀ (PH : Profile (r + 1)), PF.schur = PH.schur → 0 < χ.ω.width →
    ∀ hm : Prof.span PH = Prof.span PF, ∀ s₀ : ℕ, 1 ≤ s₀ → s₀ < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 →
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    let Bm : ℕ → Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (χ.ω.width + 1)
    ∀ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W →
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      ∀ j, 1 ≤ j → j + 1 < span χ.D →
        blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 →
        blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 →
        S.delta j ≠ 0 → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
/-- **The identities of the descent, with the neighbor clause at `δ_j ≠ 0`, from
`RibbonNeighborBoth`.** -/
theorem ribbonSplitIdsW_of_neighbor (hn : RibbonNeighborBoth) : RibbonSplitIdsW := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hm', hWs⟩ := hW_of_schur_eq PF PH hS
  have hWag : ∀ n ≤ χ.ω.width,
      coeff n (jtSeries * unitU m (Prof.properPaddedInverse PF) jtSeries *
        unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) = coeff n W := by
    intro n hn
    have := hWs n (by omega)
    simp only [W, L, m]
    simpa [mul_assoc] using this
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨hW, hfacts⟩ := split_facts_of_pair PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
    hsrcIncl hs1 hs2 hcor
  obtain ⟨hxz, hself⟩ := hfacts S hSA hSB
  have hlam := split_lam_of_pair PF PH hS hp1 hspanP h1 h2 hm hwin (s₀ := s₀) S hSA hSB
  refine ⟨fun u hu j hj1 hjM => ?_, ?_, fun x => hself 1 le_rfl (by omega) x,
    fun u _ i hi1 hi2 => hself i hi1 hi2 u⟩
  · exact htr_of_sums PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hsrcIncl (s₀ := s₀) hs1 hs2 hcor
      hWag S hSA hSB u hu j hj1 hjM
  intro j hj1 hj2 hδ hX1 hXk
  obtain ⟨hlP, hlM⟩ := hlam j hj1 (by omega)
  by_cases hP : blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · by_cases hM : blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
    · exfalso
      rw [hP] at hlP
      rw [hM] at hlM
      have a1 : S.lamP j = 0 := (mul_eq_zero.mp hlP).resolve_right hW
      have a2 : S.lamM j = 0 := (mul_eq_zero.mp hlM).resolve_right hW
      exact hδ (by simp [HeadSplit.delta, a1, a2])
    · exact neighbor_one_corner hχ hF hD PF PH v hFeq hS hwpos hm hW S hxz hSB hj1 hj2
        (Or.inl ⟨hP, hM⟩) hX1 hXk
  · by_cases hM : blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
    · exact neighbor_one_corner hχ hF hD PF PH v hFeq hS hwpos hm hW S hxz hSB hj1 hj2
        (Or.inr ⟨hP, hM⟩) hX1 hXk
    · exact hn F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor S hSA hSB j hj1 hj2 hP hM
        hδ hX1 hXk

/-- **`RibbonSelIncl` from `RibbonNeighborBoth` alone.** -/
theorem ribbonSelIncl_of_neighborBoth_final (hn : RibbonNeighborBoth) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_final ribbonSelInclWidthZero
    (ribbonSelInclSpanning_of_zeroCorner
      (ribbonZeroCornerIncl_of_splitIdsW (ribbonSplitIdsW_of_neighbor hn)))

/-- **`RibbonNeighborBoth` from `RibbonNeighborRest`**: the clause outside "exactly one nonzero mate
corner" contains the clause at a window with both mate corners nonzero. -/
theorem ribbonNeighborBoth_of_rest (h : RibbonNeighborRest) : RibbonNeighborBoth := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB j hj1 hj2
    hP hM _ hX1 hXk
  refine h F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor S hSA hSB j hj1 hj2 ?_ hX1 hXk
  rintro (⟨h0, _⟩ | ⟨_, h0⟩)
  · exact hP h0
  · exact hM h0

section Blind

variable {K : Type*} [Field K] {w : ℕ}

/-- **The paired difference of two heads sees only the corners.**  For every head split the sum of
the plus difference and the minus difference of the heads at `i` and `k` is a multiple of `E_0`;
the deviations cancel.  At two indices with all four corners zero the sum is zero whatever `X_i`
and `X_k` are. -/
theorem head_pair_diff_blind {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (i k : ℕ) :
    (S.Bp i - S.Bp k) + (S.Bm i - S.Bm k) =
      (S.lamP i - S.lamP k + (S.lamM i - S.lamM k)) • E0 w W := by
  rw [S.plus i, S.plus k, S.minus i, S.minus k]
  simp only [add_smul, sub_smul]
  abel

end Blind

end SkewRestorationClock.Domino
