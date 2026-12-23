/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PaperNeighbors.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.SourceCornerLocal
import SkewRestorationClock.Domino.ZeroCornerSumsD

/-!
# `lem:transverse` and `lem:neighbors` on the actual boards of a ribbon chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`, `lem:neighbors`).

The setting is that of the paper's spanning case: a proper legal chart of pitch `p` over a ribbon
outer `D`, a profile `PF` of the source, a Schur mate `PH`, and an internal head `s₀` at which the
plain mate corner is nonzero; the reference is `A = B_{s₀}^+ - c E_0` with `c` making the corner of
`A` zero, and `S` is a head split of the actual boards (`eq:head-split`).

* `actual_split`: a head split of the actual boards exists, with `X_0 = X_M = 0`, the reflection
  `X_{M-i} = -X_i^*` and the star duality of the heads.
* `LemTransverseActual`, `lemTransverseActual`: for every head split `S` matching the actual heads,
  `eq:self` holds at every internal index for every driver, and `eq:transverse` holds at every
  `(j, d, j + d)` with `j, d ≥ 1`, `j + d < M`, for every `u ∈ R_0`.
* `LemNeighborsActual`, `lemNeighborsActual`: for the head split `S` of the actual boards, every
  `u ∈ R_0` and every internal `s` with `δ_s ≠ 0`: `b_{s+1} = b_1` and `b_{s-1} = -b_1`, where
  `b_i = ρ(u X_i u)` and `X_0 = X_M = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words PowerSeries Matrix

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
/-- **A head split of the actual boards exists.** -/
theorem actual_split {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
    constantCoeff W ≠ 0 ∧ ∃ S : HeadSplit w W M,
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W ∧
      (∀ j, 1 ≤ j → j < M → S.Bp j = Bp j ∧ S.Bm j = Bm j) ∧ S.X 0 = 0 ∧ S.X M = 0 ∧
      (∀ i, i ≤ M → S.X (M - i) = -adj (Operators.gram w W) (S.X i)) ∧
      (∀ i, i ≤ M → S.Bp (M - i) = adj (Operators.gram w W) (S.Bm i)) ∧
      (∀ i, ¬ (1 ≤ i ∧ i < M) → S.Bp i = S.A ∧ S.Bm i = adj (Operators.gram w W) S.A) := by
  intro L m W Bp Bm
  classical
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcutsAll : ∀ j, j < M →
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
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  have hstar : ∀ j, 1 ≤ j → j < M → Bm (M - j) = adj (Operators.gram w W) (Bp j) := by
    intro j hj1 hj2
    obtain ⟨c1, c2, -, -⟩ := hcutsAll j hj2
    obtain ⟨-, -, k1, k2⟩ := hcutsAll (M - j) (by omega)
    exact blk_projOp_antiT_adj (hmwa j hj2) c1 c2 k1 k2 hU hU'
  have hstarP : ∀ j, 1 ≤ j → j < M → Bp (M - j) = adj (Operators.gram w W) (Bm j) := by
    intro j hj1 hj2
    have h := hstar (M - j) (by omega) (by omega)
    rw [Nat.sub_sub_self hj2.le] at h
    rw [h, adj_adj hGu hsym]
  set c : LambdaField := corner (Bp s₀) / constantCoeff W with hc
  have hpair := hpair_chartfree PF PH hS hp hspan h1 h2 hm hw0 hwin hconjF hconjH hsrcIncl hs1 hs2
    hcorner c
  choose! μ hμ using hpair
  obtain ⟨S, hSA, hSB, -, h0, hM, hr, hstS, hout⟩ :=
    internalSplit2 hW M (Bp s₀ - c • E0 w W) Bp Bm μ hstarP hμ
  exact ⟨S, hSA, hSB, h0, hM, hr, hstS, fun i hi => by rw [hSA]; exact hout i hi⟩

/-- **The four identities of the descent, with the neighbor clause at `δ_j ≠ 0`, for every ribbon
chart.** -/
theorem ribbonSplitIdsW_final : RibbonSplitIdsW :=
  ribbonSplitIdsW_of_neighbor (ribbonNeighborBoth_of_exclusion
    (ribbonCornerExclusion_of_twoValues (ribbonCornerTwoValues_of_source
      ribbonSourceCornerTwoValues)))

/-- **`lem:transverse` on the actual boards of a ribbon chart.**  For a head split `S` of the actual
boards (`S.A` the reference at the spanning head `s₀`, `S.Bp j`, `S.Bm j` the actual heads),
`eq:self` holds at every internal index for every driver, and `eq:transverse` holds at every
`(j, d, j + d)` with `j, d ≥ 1`, `j + d < M`, for every `u ∈ R_0`; and such a head split exists. -/
def LemTransverseActual : Prop :=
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
    (∃ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W ∧
      ∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) ∧
    ∀ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W →
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) →
      (∀ i, 1 ≤ i → i < span χ.D → ∀ x : LambdaField⟦X⟧, SelfId S x i) ∧
      (∀ u : LambdaField⟦X⟧, rhoRow χ.ω.width W ⬝ᵥ coeffVec χ.ω.width u = 0 →
        ∀ j d, 1 ≤ j → 1 ≤ d → j + d < span χ.D → Transverse S u j d (j + d))

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
theorem lemTransverseActual : LemTransverseActual := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨hm', hWs⟩ := hW_of_schur_eq PF PH hS
  have hWag : ∀ n ≤ χ.ω.width,
      coeff n (jtSeries * unitU m (Prof.properPaddedInverse PF) jtSeries *
        unitU m (antiT (Prof.properPaddedInverse PF)) jtSeries) = coeff n W := by
    intro n hn
    have := hWs n (by omega)
    simp only [W, L, m]
    simpa [mul_assoc] using this
  obtain ⟨hW, hex⟩ := actual_split PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH hsrcIncl
    hs1 hs2 hcor
  obtain ⟨-, hfacts⟩ := split_facts_of_pair PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
    hsrcIncl hs1 hs2 hcor
  refine ⟨?_, fun S hSA hSB => ?_⟩
  · obtain ⟨S, hSA, hSB, -⟩ := hex
    exact ⟨S, hSA, hSB⟩
  · obtain ⟨-, hself⟩ := hfacts S hSA hSB
    exact ⟨hself, fun u hu j d hj1 hd1 hjd =>
      htr_of_sums_d PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hsrcIncl (s₀ := s₀) hs1 hs2 hcor hWag
        S hSA hSB u hu j d hj1 hd1 hjd⟩

/-- **`lem:neighbors` on the actual boards of a ribbon chart.**  For the head split `S` of the
actual boards with `X_0 = X_M = 0`, every `u ∈ R_0` and every internal `s` with `δ_s ≠ 0`:
`b_{s+1} = b_1` and `b_{s-1} = -b_1`, with `b_i = ρ(u X_i u)`. -/
def LemNeighborsActual : Prop :=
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
    ∃ S : HeadSplit χ.ω.width W (span χ.D),
      S.A = Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 χ.ω.width W ∧
      (∀ j, 1 ≤ j → j < span χ.D → S.Bp j = Bp j ∧ S.Bm j = Bm j) ∧
      S.X 0 = 0 ∧ S.X (span χ.D) = 0 ∧
      ∀ u : LambdaField⟦X⟧, rhoRow χ.ω.width W ⬝ᵥ coeffVec χ.ω.width u = 0 →
        ∀ s, 1 ≤ s → s < span χ.D → S.delta s ≠ 0 →
          bVal S u (s + 1) = bVal S u 1 ∧ bVal S u (s - 1) = -bVal S u 1

set_option maxHeartbeats 3200000 in
-- the chart data unfold several nested block lemmas
theorem lemNeighborsActual : LemNeighborsActual := by
  intro F χ p hχ hF hD r PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor L m W Bp Bm
  obtain ⟨hwin, hp1, hspanP, h1, h2, hsrcIncl⟩ := chart_span_data hχ hF hD PF v hFeq
  obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hwpos (hwin s₀ hs2) hcor
  obtain ⟨hW, S, hSA, hSB, h0, hM, hrefl, hstS, hout⟩ := actual_split PF PH hS hp1 hspanP h1 h2 hm
    hwpos hwin hconjF hconjH hsrcIncl hs1 hs2 hcor
  obtain ⟨-, hfacts⟩ := split_facts_of_pair PF PH hS hp1 hspanP h1 h2 hm hwpos hwin hconjF hconjH
    hsrcIncl hs1 hs2 hcor
  obtain ⟨hxz, -⟩ := hfacts S hSA hSB
  have hlam := split_lam_of_pair PF PH hS hp1 hspanP h1 h2 hm hwin (s₀ := s₀) S hSA hSB
  have hids := ribbonSplitIdsW_final F χ p hχ hF hD PF v hFeq PH hS hwpos hm s₀ hs1 hs2 hcor S hSA
    hSB
  obtain ⟨htr, hboth, -, -⟩ := hids
  refine ⟨S, hSA, hSB, h0, hM, fun u hu => ?_⟩
  -- the deviation vanishes at a nonzero corner
  have hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0 := by
    intro i hi
    by_cases hint : 1 ≤ i ∧ i < span χ.D
    · obtain ⟨hlP, hlM⟩ := hlam i hint.1 hint.2
      refine hxz i hint.1 hint.2 ?_
      rcases hi with h | h
      · left; rw [← hlP]; exact mul_ne_zero h hW
      · right; rw [← hlM]; exact mul_ne_zero h hW
    · exfalso
      obtain ⟨e1, e2⟩ := hout i hint
      have hP := lamP_mul S i
      have hQ := lamM_mul S i
      have hBeq : S.B = adj (Operators.gram χ.ω.width W) S.A := rfl
      rw [e1, sub_self] at hP
      rw [e2, hBeq, sub_self] at hQ
      have c0 : corner (0 : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField) =
          0 := rfl
      rw [c0] at hP hQ
      rcases hi with h | h
      · exact h ((mul_eq_zero.mp hP).resolve_right hW)
      · exact h ((mul_eq_zero.mp hQ).resolve_right hW)
  have hδrefl := delta_refl_of_star hW S hstS
  have hDc := corner_D_zero hW S
  -- the first equality
  have first : ∀ s, 1 ≤ s → s < span χ.D → S.delta s ≠ 0 → bVal S u (s + 1) = bVal S u 1 := by
    intro s hs1' hs2' hδ
    by_cases hlt : s + 1 < span χ.D
    · exact neighbors_first_delta hW S s hXc hδ hDc (fun u' hu' => htr u' hu' s hs1' hlt)
        (fun hX1 hXk => hboth s hs1' hlt hδ hX1 hXk) u hu
    · have hseq : s + 1 = span χ.D := by omega
      have hb1 : bVal S u 1 = 0 := by
        have hd1 : S.delta (span χ.D - s) ≠ 0 := by
          rw [hδrefl s hs2'.le]; exact neg_ne_zero.mpr hδ
        have hone : span χ.D - s = 1 := by omega
        rw [hone] at hd1
        have hX1 : S.X 1 = 0 := by
          apply hXc
          by_contra hcon
          rw [not_or, not_not, not_not] at hcon
          exact hd1 (by simp [HeadSplit.delta, hcon.1, hcon.2])
        simp [bVal, hX1]
      have hbM : bVal S u (s + 1) = 0 := by rw [hseq]; simp [bVal, hM]
      rw [hbM, hb1]
  intro s hs1' hs2' hδ
  refine ⟨first s hs1' hs2' hδ, ?_⟩
  -- the second equality, by reflection
  have hδ' : S.delta (span χ.D - s) ≠ 0 := by
    rw [hδrefl s hs2'.le]; exact neg_ne_zero.mpr hδ
  have h' := first (span χ.D - s) (by omega) (by omega) hδ'
  have e1 : span χ.D - s + 1 = span χ.D - (s - 1) := by omega
  rw [e1] at h'
  have hr := bVal_reflect hW S u (i := s - 1) (j := span χ.D - (s - 1))
    (hrefl (s - 1) (by omega))
  rw [hr] at h'
  linear_combination -h'

end SkewRestorationClock.Domino
