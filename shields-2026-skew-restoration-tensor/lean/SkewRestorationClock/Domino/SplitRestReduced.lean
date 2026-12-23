/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SplitRestReduced.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SelInclSums
import SkewRestorationClock.Domino.OrderedMotion2
import SkewRestorationClock.Operators.HeadsSelfAll
import SkewRestorationClock.Operators.HeadsBothDelta

/-!
# `RibbonSplitRest` reduced to the neighbor statement outside one corner pattern

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `eq:self`, `lem:neighbors`).

`split_facts_of_pair`: for a profile pair with a spanning internal head `s₀` and a head split `S`
whose reference is `A = B_{s₀}^+ - c E_0` and whose heads are the actual blocks of the mate,

* the deviation `X_i` vanishes at every internal index whose plain or turned mate corner is nonzero
  (`xzero_chartfree`);
* `eq:self` holds at every internal index `i` and for every driver, including the constant one:
  at an index with a nonzero corner `X_i = 0`; at an index with both corners zero, `λ_i^+ = λ_i^- =
  0` and `selfAll_actual` applies, with the variations of `exists_variation_series`, the cuts of the
  head windows and the first-row forms of the plus block at `s₀` and of the minus block at `M - s₀`
  (`lem_span_head_incl`, `lem_span_head_incl_minus`).

`RibbonNeighborRest`: the neighbor identity `X_{j+1} = X_1` for two nonzero deviations at an
internal `j`, required only at the windows `j p` where it is not the case that exactly one of the
two mate corners is nonzero.  At a window with exactly one nonzero mate corner the identity is
`neighbors_both_blocks_of_chart_delta` (`lem:neighbors`, third case).

`ribbonSplitRest_of_neighbor`: `RibbonNeighborRest` gives `RibbonSplitRest`;
`ribbonSelIncl_of_neighbor_final`: `RibbonSelIncl` from `RibbonNeighborRest` alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
/-- **Vanishing of the deviation at a nonzero corner, and `eq:self` at every internal index.** -/
theorem split_facts_of_pair {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
      (Fin.last w) ≠ 0) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT L) jtSeries) (j * p) (j * p) (w + 1)
    constantCoeff W ≠ 0 ∧
    ∀ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W →
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      (∀ i, 1 ≤ i → i < M →
        (blk L (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
          blk (antiT L) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0) → S.X i = 0) ∧
      (∀ i, 1 ≤ i → i < M → ∀ x : LambdaField⟦X⟧, SelfId S x i) := by
  intro L m W Bp Bm
  classical
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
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
  refine ⟨hW, ?_⟩
  intro S hSA hSB
  have hcorBp : ∀ j, j < M → corner (Bp j) = blk L (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨c1, c2, -, -⟩ := hcuts j hj
    exact corner_projOp_blk hH h0H (hwin j hj) c1 c2
  have hcorBm : ∀ j, j < M →
      corner (Bm j) = blk (antiT L) (j * p) (j * p) (w + 1) 0 (Fin.last w) := by
    intro j hj
    obtain ⟨-, -, k1, k2⟩ := hcuts j hj
    exact corner_projOp_blk hH' h0H' (hwin j hj) k1 k2
  set c : LambdaField := corner (Bp s₀) / constantCoeff W with hc
  have hcorA : corner S.A = 0 := by
    rw [hSA, corner_sub]
    have : corner (c • E0 w W) = c * constantCoeff W := by
      unfold corner; rw [Matrix.smul_apply]; exact congrArg (c • ·) (corner_E0 W) |>.trans (by simp)
    rw [this, hc, div_mul_cancel₀ _ hW, sub_self]
  have hXform : ∀ i, S.X i =
      S.Bp i - S.A - (corner (S.Bp i - S.A) / constantCoeff W) • E0 w W := by
    intro i
    have h1' : S.lamP i = corner (S.Bp i - S.A) / constantCoeff W :=
      (eq_div_iff hW).mpr (lamP_mul S i)
    rw [← h1', S.plus i]; abel
  have he : ∀ {B A' : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {r : Fin (w + 1) →
    LambdaField},
      B - A' = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) r →
      B - A' = Matrix.vecMulVec (e0 w) r := fun h => fr_of_coeffVec_one h
  have hxz : ∀ i, 1 ≤ i → i < M →
      (blk L (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
        blk (antiT L) (i * p) (i * p) (w + 1) 0 (Fin.last w) ≠ 0) → S.X i = 0 := by
    intro i hi1 hi2 hci
    have hz := xzero_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
      hcorner c hi1 hi2 hci
    rw [hXform i, (hSB i hi1 hi2).1, hSA]
    exact hz
  refine ⟨hxz, ?_⟩
  -- the data of `selfAll_actual`
  have hwm : w < m := by
    have : 1 * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    change w < Prof.span PF
    omega
  have hvar : ∀ u : LambdaField⟦X⟧, constantCoeff u = 0 → ∃ D : DerL, IsVariation D m jtSeries u :=
    fun u hu => exists_variation_series m u hu
  obtain ⟨c1, c2, -, -⟩ := hcuts s₀ hs2
  obtain ⟨-, -, k1, k2⟩ := hcuts (M - s₀) (by omega)
  obtain ⟨⟨f0, f0', f0a, f0a'⟩⟩ : ∃ _ : (IsCut L (0 * p) ∧ IsCut L (0 * p + (w + 1)) ∧
      IsCut (antiT L) (0 * p) ∧ IsCut (antiT L) (0 * p + (w + 1))), True :=
    ⟨hcuts 0 (by omega), trivial⟩
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a'
  -- the first-row differences of the plus block at `s₀` and of the minus block at `M - s₀`
  have hcK : blk (antiT L) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0 (Fin.last w) =
      blk L (s₀ * p) (s₀ * p) (w + 1) 0 (Fin.last w) := corner_blk_antiT (hmwa s₀ hs2) L
  have hcorM : blk (antiT L) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
    rw [hcK]; exact hcorner
  obtain ⟨-, -, -, -, -, hC0, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0
    (hwin s₀ hs2) hconjF hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  obtain ⟨-, -, -, -, -, -, hD0⟩ := lem_span_head_incl_minus PF PH hS hp hspan h1 h2
    (by omega : 1 ≤ M - s₀) (by omega : M - s₀ < M) hm hw0 (hwin _ (by omega)) hconjF hconjH hcorM
    (hsrcIncl (M - s₀) (by omega) (by omega))
  have hC := he hC0
  have hD' := he hD0
  have hlamP : ∀ i, 1 ≤ i → i < M →
      blk L (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0 → S.lamP i = 0 := by
    intro i hi1 hi2 hz
    have h := lamP_mul S i
    rw [(hSB i hi1 hi2).1, corner_sub, hcorA, sub_zero, hcorBp i hi2, hz] at h
    exact (mul_eq_zero.mp h).resolve_right hW
  have hlamM : ∀ i, 1 ≤ i → i < M →
      blk (antiT L) (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0 → S.lamM i = 0 := by
    intro i hi1 hi2 hz
    have h := lamM_mul S i
    simp only [HeadSplit.B] at h
    rw [(hSB i hi1 hi2).2, corner_sub, corner_adj hW, hcorA, sub_zero, hcorBm i hi2, hz] at h
    exact (mul_eq_zero.mp h).resolve_right hW
  intro i hi1 hi2 x
  have hX0 : S.X i = 0 → SelfId S x i := by
    intro h0
    exact ⟨0, by simp [h0]⟩
  by_cases hz1 : blk L (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0
  · by_cases hz2 : blk (antiT L) (i * p) (i * p) (w + 1) 0 (Fin.last w) = 0
    · obtain ⟨cs1, cs2, ks1, ks2⟩ := hcuts i hi2
      have hall := selfAll_actual (a := s₀ * p) (a' := (M - s₀) * p) (s := i * p) hwm
        (hmwa s₀ hs2) hH h0H hlH hvar c1 c2 f0' k1 k2 f0a' _ _ hC hD' c (hwin i hi2) cs1 cs2 ks1
        ks2 S hSA (hSB i hi1 hi2).1 (hSB i hi1 hi2).2 (hlamP i hi1 hi2 hz1) (hlamM i hi1 hi2 hz2) x
      exact hall
    · exact hX0 (hxz i hi1 hi2 (Or.inr hz2))
  · exact hX0 (hxz i hi1 hi2 (Or.inl hz1))

/-- **`lem:neighbors` for two nonzero deviations, outside the corner pattern of the third case.**
For every head split matching the actual heads and every internal `j` at which it is not the case
that exactly one of the two mate corners at the window `j p` is nonzero, nonzero deviations at `1`
and `j + 1` agree. -/
def RibbonNeighborRest : Prop :=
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
        ¬ ((blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
            blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) ∨
          (blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∧
            blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)) →
        S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
/-- **`RibbonSplitRest` from the neighbor statement outside the third-case corner pattern.** -/
theorem ribbonSplitRest_of_neighbor (hn : RibbonNeighborRest) : RibbonSplitRest := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm S hSA hSB
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨hW, hfacts⟩ := split_facts_of_pair PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
    hsrcIncl hs1 hs2 hcor
  obtain ⟨hxz, hself⟩ := hfacts S hSA hSB
  refine ⟨?_, fun x => hself 1 le_rfl (by omega) x, fun u _ i hi1 hi2 => hself i hi1 hi2 u⟩
  intro j hj1 hj2 hX1 hXk
  by_cases hone : (blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
        blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) ∨
      (blk L (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∧
        blk (antiT L) (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0)
  · have z1 : blk L (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact hX1 (hxz 1 le_rfl (by omega) (Or.inl h))
    have z1' : blk (antiT L) (1 * p) (1 * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact hX1 (hxz 1 le_rfl (by omega) (Or.inr h))
    have zk : blk L ((j + 1) * p) ((j + 1) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact hXk (hxz (j + 1) (by omega) hj2 (Or.inl h))
    have zk' : blk (antiT L) ((j + 1) * p) ((j + 1) * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0 := by
      by_contra h; exact hXk (hxz (j + 1) (by omega) hj2 (Or.inr h))
    have hb := neighbors_both_blocks_of_chart_delta hχ hF hD PF PH v hFeq hS hm hwpos hj1 hj2
      z1 z1' zk zk' hone
    have e1 := hSB 1 le_rfl (by omega)
    have ek := hSB (j + 1) (by omega) hj2
    rcases hb with hb | hb
    · have hh : S.Bp 1 = S.Bp (j + 1) := by rw [e1.1, ek.1]; exact hb
      exact (X_eq_of_Bp_eq hW S hh).symm
    · have hh : S.Bm 1 = S.Bm (j + 1) := by rw [e1.2, ek.2]; exact hb
      exact (X_eq_of_Bm_eq hW S hh).symm
  · exact hn F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor S hSA hSB j hj1 hj2 hone
      hX1 hXk

/-- **`RibbonSelIncl` from the neighbor statement outside the third-case corner pattern.** -/
theorem ribbonSelIncl_of_neighbor_final (hn : RibbonNeighborRest) : RibbonSelIncl :=
  ribbonSelIncl_of_sums_final (ribbonSplitRest_of_neighbor hn)

end SkewRestorationClock.Domino
