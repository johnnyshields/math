/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NativePairBranchA.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Windows.BordersWinThinChart2
import SkewRestorationClock.Compensation.Comp2HeadDev

/-!
# The spanning-member case of `lem:native-pair`: the deviation vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`: "each unreturned doubly free pair has exact projections `A + X_i, B - X_i`") at
a head with a nonzero corner.

`headDev L p w t` is `(B_t - B_0) - e ⊗ row_0 (B_t - B_0)`.  The conclusion of
`lem_span_head_incl_local` (and its minus form) is `B_t - B_0 = e ⊗ row_0 B_t`, a difference of the
form `e ⊗ f`, so `headDev = 0` (`headDev_zero_of_rank_one`).

* `headDev_of_corner`: at a head `t` with the six local heights of the source, the source inclusions
  and a nonzero corner of the mate board or of its turn at `t p`, both deviations vanish at `t p`.
* `headDev_of_source_corners`: one of the two source corners at `t p` nonzero gives it for the
  plain board at `t p` and the turned board at `(M - t) p`.
* `headDev_of_thin`: the same at a thin head of a proper legal chart, the six heights from
  `thin_heights` and the source inclusions from `chart_hsrcIncl`.
* `rowFive_headDev`, `rowInnerFour_headDev`: instances at the charts `(rowFive, thinOuter)` and
  `(rowInnerFour, thinOuter)`, every Schur mate, every thin head.

The four cuts and a nonzero corner of the mate, the hypotheses of `NativePairResidue`, do not
suffice for the proof: `lem_span_head_incl_local` needs the six heights of the source word at the
head (the conjugate condition `conj_of_corner` and the cuts of the conjugate boards come from them)
and the source inclusions.  At a thin head these are supplied by `ThinAt`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Words
  SkewRestorationClock.Cell Matrix PowerSeries

/-- A block difference of the form `e ⊗ f` has zero deviation. -/
theorem headDev_zero_of_rank_one {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w t : ℕ) (f : Fin (w + 1) → LambdaField)
    (h : Operators.blk (projOp M L jtSeries) (t * p) (t * p) (w + 1) -
      Operators.blk (projOp M L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f) :
    headDev L p w t = 0 := by
  unfold headDev
  rw [h]
  have : (Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) f) 0 = f := by
    ext j
    simp [Matrix.vecMulVec_apply, coeffVec_one_eq_single]
  rw [this]
  simp

theorem headDev_cast {m m' w p t : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hL : headDev (h ▸ L) p w t = 0) : headDev L p w t = 0 := by
  subst h; exact hL

theorem headDev_cast_antiT {m m' w p t : ℕ} (h : m = m')
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hL : headDev (antiT (h ▸ L)) p w t = 0) : headDev (antiT L) p w t = 0 := by
  subst h; exact hL

/-- **Both deviations vanish at a head with a nonzero mate corner** (six heights, source
inclusions). -/
theorem headDev_of_corner {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w t : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {a' : ℕ} (hmw : t * p + (w + 1) + a' = Prof.span PF + 1)
    (hcd : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    headDev (hm ▸ Prof.properPaddedInverse PH) p w t = 0 ∧
      headDev (antiT (hm ▸ Prof.properPaddedInverse PH)) p w t = 0 := by
  classical
  rcases hcd with hc | hc
  · obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 hw hc
    obtain ⟨CH, IH, -, -, -, e1, e2⟩ := lem_span_head_incl_local PF PH hS hp hspan hA hB hC hD hE
      hF ht1 htM hm hw0 hw hconjF hconjH hc hsrc
    exact ⟨headDev_zero_of_rank_one _ p w t _ e1, headDev_zero_of_rank_one _ p w t _ e2⟩
  · have hw' : a' + (w + 1) ≤ Prof.span PF + 1 := by omega
    have hc2 : blk (hm ▸ Prof.properPaddedInverse PH) a' a' (w + 1) 0 (Fin.last w) ≠ 0 := by
      have e := corner_blk_antiT (w := w) (a := a') (a' := t * p)
        (by omega : a' + (w + 1) + t * p = Prof.span PF + 1)
        (hm ▸ Prof.properPaddedInverse PH : Matrix (Fin (Prof.span PF + 1))
          (Fin (Prof.span PF + 1)) LambdaField)
      rw [← e]
      exact hc
    obtain ⟨hconjF, hconjH⟩ := conj_of_corner PF PH hS hm hw0 hw' hc2
    obtain ⟨CH, IH, -, -, -, e1, e2⟩ := lem_span_head_incl_minus_local PF PH hS hp hspan hA hB hC
      hD hE hF ht1 htM hm hw0 hw hconjF hconjH hc hsrc
    exact ⟨headDev_zero_of_rank_one _ p w t _ e1, headDev_zero_of_rank_one _ p w t _ e2⟩

/-- **The deviations of the mate at a head with a nonzero source corner**: the plain board at
`t p` and the turned board at `(M - t) p`. -/
theorem headDev_of_source_corners {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hw' : (M - t) * p + (w + 1) ≤ Prof.span PF + 1)
    (hxy : blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hsrc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    (hsrc' : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w ((M - t) * p) (by omega) hw' CF IF ∧
      Incl w (Prof.span PF + 1 - ((M - t) * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w ((M - t) * p) (by omega) hw' (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - ((M - t) * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    headDev (Prof.properPaddedInverse PH) p w t = 0 ∧
      headDev (antiT (Prof.properPaddedInverse PH)) p w (M - t) = 0 := by
  classical
  obtain ⟨hm, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan htM (fun _ => hC) hD (fun _ => hE) hF
  have hmw : t * p + (w + 1) + (M - t) * p = Prof.span PF + 1 := by
    have : (M - t) * p + t * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcd : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
    rcases corner_pair_of_cuts PF PH hS hm (a := t * p) (w := w) hw0 hw cF cF' cFa cFa' cH cH'
      cHa cHa' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hxy with h | h
      · exact Or.inl (h1 ▸ h)
      · exact Or.inr (h2 ▸ h)
    · rcases hxy with h | h
      · exact Or.inr (h1 ▸ h)
      · exact Or.inl (h2 ▸ h)
  have hcd' : blk (hm ▸ Prof.properPaddedInverse PH) ((M - t) * p) ((M - t) * p) (w + 1) 0
      (Fin.last w) ≠ 0 ∨
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - t) * p) ((M - t) * p) (w + 1) 0
        (Fin.last w) ≠ 0 := by
    have e1 := corner_blk_antiT (w := w) (a := (M - t) * p) (a' := t * p) (by omega)
      (hm ▸ Prof.properPaddedInverse PH)
    have e2 := corner_blk_antiT (w := w) (a := t * p) (a' := (M - t) * p) hmw
      (hm ▸ Prof.properPaddedInverse PH)
    rw [e2]
    rw [← e1]
    exact hcd.symm
  have hMt : M - (M - t) = t := by omega
  have h1 := headDev_of_corner PF PH hS hm hp hspan hA hB hC hD hE hF ht1 htM hw0 hw hmw hcd
    hsrc
  have h2 := headDev_of_corner PF PH hS hm (t := M - t) hp hspan hA hB hF hE
    (by rw [hMt]; exact hD) (by rw [hMt]; exact hC) (by omega) (by omega) hw0 hw'
    (a' := t * p) (by omega) hcd' hsrc'
  exact ⟨headDev_cast hm _ h1.1, headDev_cast_antiT hm _ h2.2⟩

/-- **`headDev = 0` at a thin head of a proper legal chart with a nonzero source corner**, for every
Schur mate: the plain board at `j p`, the turned board at `(M' + 1 - j) p`. -/
theorem headDev_of_thin {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {n r' : ℕ} (PF : Profile (n + 1))
    (v : ℤ × ℤ) (hFeq : F = translate v PF.cells) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M' : ℕ} (hM' : span χ.D = M' + 1) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < M' + 1) (hth : ThinAt χ.D j) (hw0 : 0 < χ.ω.width)
    (hxy : blk (Prof.properPaddedInverse PF) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PF)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) ≠ 0) :
    headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
      headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0 := by
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF PF v hFeq hM' hj1 hjM hth
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hF
  have hmul : ∀ k, k + 1 ≤ M' + 1 → k * p + p ≤ (M' + 1) * p := fun k hk => by
    have := Nat.mul_le_mul_right p hk
    rwa [Nat.add_mul, one_mul] at this
  have hw : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hmul j (by omega)
    omega
  have hw' : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by
    have := hmul (M' + 1 - j) (by omega)
    omega
  have hspD : Prof.span PF = span χ.D * p + χ.ω.width := by rw [hsp, hM']
  have s1 := chart_hsrcIncl hχ hF PF v hFeq hj1 (by omega) hspD hw
  have s2 := chart_hsrcIncl hχ hF PF v hFeq (t := M' + 1 - j) (by omega) (by omega) hspD
    hw'
  exact headDev_of_source_corners PF PH hS (M := M' + 1) (by omega) hsp hA hB hC hD hE hF' hj1 hjM
    hw0 hw hw' hxy s1 s2

/-- **Instance, chart `(rowFive, thinOuter)`**: every connected `H` with the Schur function of the
parent, every profile of `H`, every thin head: both deviations vanish. -/
theorem rowFive_headDev :
    ∀ (H : Diagram), IsConnectedSkew H →
      cellSchur H = cellSchur (Chart.mk thinOuter rowFive).parent →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span (Chart.mk thinOuter rowFive).D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt (Chart.mk thinOuter rowFive).D j →
        headDev (Prof.properPaddedInverse PH) 4 (Chart.mk thinOuter rowFive).ω.width j = 0 ∧
          headDev (antiT (Prof.properPaddedInverse PH)) 4 (Chart.mk thinOuter rowFive).ω.width
            (M' + 1 - j) = 0 := by
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hD : span thinOuter = 5 := thinOuter_span
  have hM'4 : M' = 4 := by
    have : span (Chart.mk thinOuter rowFive).D = 5 := hD
    omega
  subst hM'4
  have hFc : IsConnectedSkew (Chart.mk thinOuter rowFive).parent := thinParent_connected
  have hrows : numRows (Chart.mk thinOuter rowFive).parent = 3 + 1 := by
    rw [thinParent_eq]; exact numRows_translate_cells thinParentProfile _
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : r = 2 := by omega
  have hSch : thinParentProfile.schur = PH.schur := by
    have h1 : cellSchur (Chart.mk thinOuter rowFive).parent = thinParentProfile.schur := by
      rw [thinParent_eq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hj := thinOuter_thinAt_cases hj1 hjM hth
  obtain ⟨hm, -, -⟩ := thinParent_mate_corners hSch hj
  have hw : (Chart.mk thinOuter rowFive).ω.width = 1 := by decide
  rw [hw]
  refine ⟨headDev_cast hm _ (headDev_zero_of_rank_one _ 4 1 j _
    (thinParent_mate_span_head hSch hm hj).1),
    headDev_cast_antiT hm _ (headDev_zero_of_rank_one _ 4 1 (4 + 1 - j) _
      (thinParent_mate_span_head hSch hm (t := 4 + 1 - j) (by omega)).2)⟩

/-- **Instance, chart `(rowInnerFour, thinOuter)`**: every connected `H` with the Schur function of
the parent, every profile of `H`, every thin head: both deviations vanish. -/
theorem rowInnerFour_headDev :
    ∀ (H : Diagram), IsConnectedSkew H →
      cellSchur H = cellSchur (Chart.mk thinOuter rowInnerFour).parent →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span (Chart.mk thinOuter rowInnerFour).D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt (Chart.mk thinOuter rowInnerFour).D j →
        headDev (Prof.properPaddedInverse PH) 3 (Chart.mk thinOuter rowInnerFour).ω.width j = 0 ∧
          headDev (antiT (Prof.properPaddedInverse PH)) 3
            (Chart.mk thinOuter rowInnerFour).ω.width (M' + 1 - j) = 0 := by
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hD : span thinOuter = 5 := thinOuter_span
  have hM'4 : M' = 4 := by
    have : span (Chart.mk thinOuter rowInnerFour).D = 5 := hD
    omega
  subst hM'4
  obtain ⟨u, hu⟩ := Strip.exists_translate_of_normalize_eq thinComp2_composite.symm
  have hSch : thinComp2.schur = PH.schur := by
    have h1 : cellSchur (Chart.mk thinOuter rowInnerFour).parent = thinComp2.schur := by
      rw [hu, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hF : (Chart.mk thinOuter rowInnerFour).IsChartOf (Chart.mk thinOuter rowInnerFour).parent :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  have hw0 : 0 < (Chart.mk thinOuter rowInnerFour).ω.width := by rw [thinChart2_width]; norm_num
  have hjc := thinOuter_thinAt_cases hj1 hjM hth
  rcases hjc with rfl | rfl
  · exact headDev_of_thin thinChart2_proper hF thinComp2 u hu PH hSch hM' (by norm_num)
      (by norm_num) hth hw0
      (Or.inl (by rw [thinChart2_width]; exact thinComp2_corner_three))
  · exact headDev_of_thin thinChart2_proper hF thinComp2 u hu PH hSch hM' (by norm_num)
      (by norm_num) hth hw0
      (Or.inl (by rw [thinChart2_width]; exact thinComp2_corner_twelve))

end SkewRestorationClock.Domino
