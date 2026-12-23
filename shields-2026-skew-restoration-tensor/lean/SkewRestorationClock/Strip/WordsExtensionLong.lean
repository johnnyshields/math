/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsExtensionLong.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Strip.WordsExtensionWitness
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# `lem:extension` for a legal mark over a long row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, proof: "Its determinant is nonzero by independence of the `c_j`").

`coarseNonsingular_of_below`: for a series `H` with `H_0 = 1` whose first `m` letters `H_1, …, H_m`
are independent (the evaluation of `ℚ[x_1, …, x_m]` at them is injective) the coarse square of the
flags of every profile of span `≤ m` is nonsingular (`CoarseNonsingular`): the determinant of the
Jacobi--Trudi square is a nonzero polynomial in `h_1, …, h_m` (`det_jtMatrix_mem_range`).

`lem_extension`: the whole-child form of `lem:extension` for a legal mark `ω` of period `p ≥ 2`, a
row outer `R` of span `N`, an outer `A` of span `M < N`, and a coarse child `[a, a + l]` of `A`
(`0 < a`, `a + l < M`, whole: `heightB A (a + l) = 1`, with profile `P` of span `l` carrying the
flags of `A` on the interval), the trial input `lc` with constant coefficient `1`, and the ratio
gridded below `a p`.  The phases, `σ_s ≠ 0` and the independence of the coarse letters are derived
(`Grid.sigma_port_ne_zero`, `coarse_aeval_injective`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes PowerSeries

/-- **`CoarseNonsingular` for a series with `m` independent letters, for profiles of span `≤ m`.** -/
theorem coarseNonsingular_of_below {n : ℕ} (P : Profile n) {H : LambdaField⟦X⟧}
    (h0 : coeff 0 H = 1) {m : ℕ} (hm : Prof.span P ≤ m)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i : Fin m => coeff ((i : ℕ) + 1) H) :
      MvPolynomial (Fin m) ℚ →ₐ[ℚ] LambdaField)) :
    CoarseNonsingular H (zetaFlags P) (xiFlags P) := by
  classical
  set φ : Lambda →+* LambdaField := (seriesPhi H).toRingHom with hφ
  have hH : coarseLetters φ = H := coarseSeries_seriesPhi H h0
  obtain ⟨q, hq⟩ := det_jtMatrix_mem_range P.xi P.zeta m (fun i j => by
    have h1 := Prof.xi_le_span P i
    have h2 := P.zeta_nonneg j
    omega)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact det_jtMatrix_ne_zero P.xi_strictAnti P.zeta_strictAnti
      (fun i => by have := P.xi_sub_zeta i; have := P.r_pos i; omega) (by rw [← hq]; simp)
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField := (jtMatrix P.xi P.zeta).map φ with hN
  have hdet : N.det ≠ 0 := by
    rw [hN, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← hq]
    intro h
    have h' : seriesPhi H (lowLetters m q) = 0 := h
    rw [seriesPhi_lowLetters] at h'
    exact hq0 (hinj (by rw [h', map_zero]))
  have hinjN : Function.Injective N.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det N).2 (isUnit_iff_ne_zero.2 hdet))
  rw [← hH]
  have key : ∀ z : zetaFlags P → LambdaField, ∀ i : Fin (n + 1),
      (coarseSquare (coarseLetters φ) (zetaFlags P) (xiFlags P)).mulVec z
          (xiEquiv P i) = N.mulVec (fun j => z (zetaEquiv P j)) i := by
    intro z i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (zetaEquiv P)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coarseSquare_eq_jtMatrix]
    rfl
  intro z z' h
  have h1 : N.mulVec (fun j => z (zetaEquiv P j)) = N.mulVec (fun j => z' (zetaEquiv P j)) := by
    funext i
    rw [← key, ← key, h]
  have h2 := hinjN h1
  funext y
  obtain ⟨j, rfl⟩ := (zetaEquiv P).surjective y
  exact congrFun h2 j

theorem lem_extension {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N a l : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N) (ha : 0 < a) (hal : a + l < M)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {lc : LambdaField⟦X⟧}
    (hlc : constantCoeff lc = 1) (hh : heightB A (a + l) = 1) {n : ℕ} (P : Profile n)
    (hspan : Prof.span P = l)
    (hY : ∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1)
    (hX : ∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)
    (hbelow : GriddedBelow p (a * p) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹)) :
    GriddedBelow p ((a + l) * p + ω.width + 1) (diagU (ω.compose A) *
      (diagU (ω.compose R) * gridExpand p lc)⁻¹) := by
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hσ := Grid.sigma_port_ne_zero hω hper hph hR
  set c : LambdaField⟦X⟧ := PowerSeries.mk fun i => coeff (i * p + s) (diagSignal (ω.compose R)
    (xPortLabel ω.case)) / coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) with hc
  have hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) := fun i => coeff_mk _ _
  have h0 : coeff 0 c = 1 := by
    rw [hHc 0, zero_mul, zero_add, div_self hσ]
  have hinj := coarse_aeval_injective hω hper hf hph hR hspR hRrow hσ hHc
  obtain ⟨hYf, hXf⟩ := Grid.flags_eq_of_child P hspan hY hX
  have hp0 : p ≠ 0 := by omega
  refine lem_extension_of_strip hω hper hf hph hA hR hspA hspR hMN ha hal hRrow hσ hHc hlc
    (Grid.isCut_compose_end hω hper hf hA (by omega) hh) ?_ ?_ hbelow
  · rw [hYf, hXf, card_zetaFlags, card_xiFlags]
  · rw [hYf, hXf]
    exact coarseNonsingular_of_below P h0 (m := N - 1) (by omega) hinj

/-- **Instance of `lem_extension`** with the paper's hypotheses only: `rowInnerFour` over the row
`(5)`, outer `(2, 2)`, child `cellD` at `a = l = 1`. -/
theorem lem_extension_final_w4 : ∃ lc : LambdaField⟦X⟧, constantCoeff lc = 1 ∧
    GriddedBelow 3 ((1 + 1) * 3 + rowInnerFour.width + 1)
      (diagU (rowInnerFour.compose (skewOf [2, 2] [])) *
        (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 lc)⁻¹) := by
  obtain ⟨hB, hsp, hh, hw⟩ := w4_outerB_facts
  obtain ⟨l, l', c, h0, h0', hstrip, -⟩ := lem_strip (ω := rowInnerFour)
    (R := skewOf [5] []) (A := skewOf [2, 2] []) (p := 3) (M := 3) (N := 5) w4_legal
    (by decide) (by norm_num) hB w4_rowOuter.1 hsp w4_rowOuter.2.1 (by norm_num)
    w4_rowOuter.2.2
  refine ⟨l, by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0, ?_⟩
  have hcd : span cellD = 1 := cellD_span
  have hP : Prof.span (cellProfile cellD).2 = 1 := by
    rw [Domino.span_cellProfile cellD_connected]; exact hcd
  refine lem_extension (a := 1) (l := 1) w4_legal (by decide) (by norm_num) hB
    w4_rowOuter.1 hsp w4_rowOuter.2.1 (by norm_num) (by norm_num) (by norm_num) w4_rowOuter.2.2
    (by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0) hh
    (cellProfile cellD).2 hP ?_ ?_ ?_
  · intro j hj
    rw [← Domino.wordY_cellProfile cellD_connected]; exact (hw j hj).1
  · intro j hj
    rw [← Domino.wordX_cellProfile cellD_connected]; exact (hw j hj).2
  · have hU0 : constantCoeff (diagU (rowInnerFour.compose (skewOf [5] [])) *
        gridExpand 3 l) ≠ 0 := by
      rw [map_mul, constantCoeff_diagU, one_mul]
      have : constantCoeff (gridExpand 3 l) = coeff 0 l := by
        rw [← coeff_zero_eq_constantCoeff_apply]
        simpa using coeff_gridExpand_mul_left (by norm_num : 0 < 3) l 0
      rw [this, h0]; exact one_ne_zero
    have hag : AgreeBelow 3 (diagU (rowInnerFour.compose (skewOf [2, 2] [])) *
        (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 l)⁻¹) 1 := by
      have := AgreeBelow.mul (n := 3) (fun k hk => hstrip k (by omega))
        (AgreeBelow.refl 3 (diagU (rowInnerFour.compose (skewOf [5] [])) * gridExpand 3 l)⁻¹)
      rw [PowerSeries.mul_inv_cancel _ hU0] at this
      exact this
    intro k hk hnd
    rw [hag k (by omega)]
    have : k ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    simp [coeff_one, this]

end SkewRestorationClock.Strip
