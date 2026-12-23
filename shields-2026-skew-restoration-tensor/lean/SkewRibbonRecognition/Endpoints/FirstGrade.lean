-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/FirstGrade.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/FirstGrade.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/FirstGrade.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.FirstGradeBlock
import SkewRibbonRecognition.Endpoints.FirstGradeCoupling
import SkewCoframeRigidity.UnitRestoration.UnitExpansionRest

/-!
# The first grade of the complete coarse array

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-grade`
(`firstGradeStatement`).

For two distinct connected profiles `V`, `V'` with the same skew Schur function and span `M ≥ 3`:

* the row counts agree, the whole coherent determinants agree, and comparing their lowest
  coefficients `τ_I ρ^m s_B` fixes the core rank `q`, the unit count `m` and the sorting sign `τ_I`
  (the last by positivity, `schur_ne_neg`);
* if the zero-free cores `B`, `B'` differ, some boundary entry of their adjugates differs inside the
  half-window, because agreement of both boundaries through `⌊M / 2⌋` recovers the core
  (`core_eq_of_window`); then `μ = q - 1`;
* if the cores are literal, the restorations differ at some `z`, and the grade-`q` cofactors at
  `(z, 0)` and `(M, z)` are nonzero for one profile and absent for the other; then `μ = q`;
* in either case the coupled product, the vanishing diagonal sums and the least grade `q - 1` of
  the corner give the conclusion through `firstGradeConclusion_of_boundary`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.UnitRestoration SkewRibbonRecognition.Comparison Polynomial Finset Matrix

/-! ### Normalized cores -/

section Core

theorem col_last_eq_zero {k : ℕ} (B : BetaDiagram (k + 1)) (hcol : ∀ j, 0 ≤ B.col j)
    (h0 : ∃ j, B.col j = 0) : B.col (Fin.last k) = 0 := by
  obtain ⟨j, hj⟩ := h0
  have := B.col_strictAnti.antitone (Fin.le_last j)
  have := hcol (Fin.last k)
  omega

theorem row_zero_eq_top {k : ℕ} (B : BetaDiagram (k + 1)) {M : ℤ} (hrow : ∀ i, B.row i ≤ M)
    (hM : ∃ i, B.row i = M) : B.row 0 = M := by
  obtain ⟨i, hi⟩ := hM
  have := B.row_strictAnti.antitone (Fin.zero_le i)
  have := hrow 0
  omega

/-- The normalization of a core of span `M`. -/
structure CoreNorm {N : ℕ} (B : BetaDiagram N) (M : ℤ) : Prop where
  connected : B.Connected
  col_nonneg : ∀ j, 0 ≤ B.col j
  col_zero : ∃ j, B.col j = 0
  row_le : ∀ i, B.row i ≤ M
  row_top : ∃ i, B.row i = M

theorem CoreNorm.pos {N : ℕ} {B : BetaDiagram N} {M : ℤ} (h : CoreNorm B M) : 0 < N :=
  h.connected.1

theorem keyAdj_top_ne_zero {N : ℕ} {B : BetaDiagram N} {M : ℤ} (h : CoreNorm B M) :
    keyAdj B M 0 ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by have := h.pos; omega⟩
  have hn := col_last_eq_zero B h.col_nonneg h.col_zero
  rw [← row_zero_eq_top B h.row_le h.row_top, keyAdj_top_zero B hn]
  exact cohCorner_ne_zero h.connected

/-- **Agreement of both boundaries through `⌊M / 2⌋` recovers the core.** -/
theorem core_eq_of_window {N N' : ℕ} {B : BetaDiagram N} {B' : BetaDiagram N'} {M : ℤ}
    (hB : CoreNorm B M) (hB' : CoreNorm B' M) (hκ : keyAdj B M 0 = keyAdj B' M 0)
    (hR : ∀ i : ℕ, 1 ≤ i → (i : ℤ) ≤ M / 2 → keyAdj B M i = keyAdj B' M i)
    (hL : ∀ l : ℕ, 1 ≤ l → (l : ℤ) ≤ M / 2 → keyAdj B (M - l) 0 = keyAdj B' (M - l) 0) :
    univ.image B.row = univ.image B'.row ∧ univ.image B.col = univ.image B'.col := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by have := hB.pos; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k, N' = k + 1 := ⟨N' - 1, by have := hB'.pos; omega⟩
  have hn := col_last_eq_zero B hB.col_nonneg hB.col_zero
  have hn' := col_last_eq_zero B' hB'.col_nonneg hB'.col_zero
  have ht := row_zero_eq_top B hB.row_le hB.row_top
  have ht' := row_zero_eq_top B' hB'.row_le hB'.row_top
  have hL1 : B.largestLabel = M := by unfold BetaDiagram.largestLabel; rw [ht, hn]; ring
  have hL1' : B'.largestLabel = M := by unfold BetaDiagram.largestLabel; rw [ht', hn']; ring
  have hspan : (span B : ℤ) = M := by rw [span_cast, hL1]
  have hspan' : (span B' : ℤ) = M := by rw [span_cast, hL1']
  have hs : span B = span B' := by omega
  have hκne : algebraMap CohRing CohField (keyAdj B M 0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective CohRing CohField)).2 (keyAdj_top_ne_zero hB)
  -- the right coframes
  have hGR : ∀ i ≤ span B / 2, (coframe B).coeff i = (coframe B').coeff i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [coframe_coeff_zero, coframe_coeff_zero]
    have h1 := keyAdj_top B hn hB.connected i
    have h2 := keyAdj_top B' hn' hB'.connected i
    rw [ht] at h1
    rw [ht'] at h2
    rw [hR i hi0 (by omega), h2, ← hκ] at h1
    exact (mul_left_cancel₀ hκne h1).symm
  -- the left coframes, as right coframes of the half-turns
  have hrn := BetaDiagram.rotation_col_last B hn
  have hrn' := BetaDiagram.rotation_col_last B' hn'
  have hrt : B.rotation.row 0 = M := by
    rw [BetaDiagram.rotation_row, Fin.rev_zero, hL1, hn]; ring
  have hrt' : B'.rotation.row 0 = M := by
    rw [BetaDiagram.rotation_row, Fin.rev_zero, hL1', hn']; ring
  have hkr : ∀ l : ℕ, keyAdj B.rotation M l = keyAdj B (M - l) 0 := fun l => by
    rw [keyAdj_rotation, hL1, sub_self]
  have hkr' : ∀ l : ℕ, keyAdj B'.rotation M l = keyAdj B' (M - l) 0 := fun l => by
    rw [keyAdj_rotation, hL1', sub_self]
  have hGL : ∀ i ≤ span B / 2, (coframe B.rotation).coeff i = (coframe B'.rotation).coeff i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [coframe_coeff_zero, coframe_coeff_zero]
    have h1 := keyAdj_top B.rotation hrn hB.connected.rotation i
    have h2 := keyAdj_top B'.rotation hrn' hB'.connected.rotation i
    have h0 : keyAdj B.rotation M 0 = keyAdj B M 0 := by
      have := hkr 0; simpa using this
    have h0' : keyAdj B'.rotation M 0 = keyAdj B' M 0 := by
      have := hkr' 0; simpa using this
    rw [hrt, hkr, h0] at h1
    rw [hrt', hkr', h0'] at h2
    rw [hL i hi0 (by omega), h2, ← hκ] at h1
    exact (mul_left_cancel₀ hκne h1).symm
  obtain ⟨hr, hc⟩ := range_eq_of_coframe_window hn hn' hB.connected hB'.connected hs hGR hGL
  constructor
  · ext y; simp only [mem_image, mem_univ, true_and]; exact Set.ext_iff.mp hr y
  · ext y; simp only [mem_image, mem_univ, true_and]; exact Set.ext_iff.mp hc y

/-- Two diagrams with the same row values and column values have the same keyed adjugate. -/
theorem keyAdj_eq_of_image_eq {N N' : ℕ} {B : BetaDiagram N} {B' : BetaDiagram N'}
    (hr : univ.image B.row = univ.image B'.row) (hc : univ.image B.col = univ.image B'.col) :
    ∀ j k, keyAdj B j k = keyAdj B' j k := by
  have hN : N = N' := by
    have h1 := congrArg Finset.card hr
    rwa [card_image_of_injective _ B.row_strictAnti.injective,
      card_image_of_injective _ B'.row_strictAnti.injective, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin] at h1
  subst hN
  have hr' : B.row = B'.row := strictAnti_eq_of_range_eq B.row_strictAnti B'.row_strictAnti
    (by ext y; have := congrArg (y ∈ ·) hr; simpa using this)
  have hc' : B.col = B'.col := strictAnti_eq_of_range_eq B.col_strictAnti B'.col_strictAnti
    (by ext y; have := congrArg (y ∈ ·) hc; simpa using this)
  obtain ⟨r1, c1, _, _, _⟩ := B
  obtain ⟨r2, c2, _, _, _⟩ := B'
  simp only at hr' hc'
  subst hr' hc'
  intro j k; rfl

end Core

/-! ### The core of a profile -/

section ProfileCore

variable {n : ℕ} (P : Profile n)

/-- The zero-free core of a profile. -/
noncomputable abbrev coreOf : BetaDiagram (qC P) := coreDiagram (betaDiagramOf P)

theorem coreNorm : CoreNorm (coreOf P) (P.xi 0) := by
  set D := betaDiagramOf P
  refine ⟨coreDiagram_connected (betaDiagramOf_connected P), fun b => P.zeta_nonneg _, ?_,
    fun a => P.xi_strictAnti.antitone (Fin.zero_le _), ?_⟩
  · obtain ⟨b0, hb0⟩ := exists_core_col P (c := Fin.last n)
      (by rw [show D.col (Fin.last n) = 0 from P.zeta_last]; exact zero_notMem_rowVals P)
    refine ⟨b0, ?_⟩
    change D.col (coreColEmb D b0) = 0
    rw [← colEquiv_inl, hb0]; exact P.zeta_last
  · obtain ⟨a0, ha0⟩ := exists_core_row P (r := 0) (top_notMem_colVals P)
    exact ⟨a0, by change D.row (coreRowEmb D a0) = _; rw [← rowEquiv_inl, ha0]; rfl⟩

theorem rowVals_eq : rowVals (betaDiagramOf P) =
    univ.image (coreOf P).row ∪ unitVals' (betaDiagramOf P) := by
  rw [image_core_row]
  exact (sdiff_union_of_subset (inter_subset_left :
    rowVals (betaDiagramOf P) ∩ colVals (betaDiagramOf P) ⊆ _)).symm

theorem colVals_eq : colVals (betaDiagramOf P) =
    univ.image (coreOf P).col ∪ unitVals' (betaDiagramOf P) := by
  rw [image_core_col]
  exact (sdiff_union_of_subset (inter_subset_right :
    rowVals (betaDiagramOf P) ∩ colVals (betaDiagramOf P) ⊆ _)).symm

theorem gradeAdj_top_zero_ne_zero : gradeAdj (qC P - 1) P (P.xi 0) 0 ≠ 0 := by
  rw [gradeAdj_core]
  refine mul_ne_zero (by exact_mod_cast sortSign_ne_zero _) (mul_ne_zero
    (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) ?_)
  exact (map_ne_zero_iff _ cohToCoord_injective).2 (keyAdj_top_ne_zero (coreNorm P))

theorem absAdj_top_zero : absAdj P (P.xi 0) 0 = cohToGraded (cohCorner (betaDiagramOf P)) := by
  rw [← P.zeta_last, absAdj_flags, adjugate_coherentMatrix, adjugate_genMatrix_corner]

end ProfileCore

/-! ### Coequal profiles -/

section Coequal

variable {n : ℕ} {V V' : Profile n}

theorem det_coherent_eq (h : V.schur = V'.schur) :
    (coherentMatrix V).det = (coherentMatrix V').det := by
  rw [det_coherentMatrix, det_coherentMatrix, cohSchur_eq_of_profile h]

theorem qC_eq (h : V.schur = V'.schur) : qC V = qC V' := by
  have hd := det_coherent_eq h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := coeff_det_coherent_q_ne_zero V
    rw [hd, coeff_det_coherent_lt V' hlt] at this
    exact this rfl
  · have := coeff_det_coherent_q_ne_zero V'
    rw [← hd, coeff_det_coherent_lt V hlt] at this
    exact this rfl

theorem mU_eq (h : V.schur = V'.schur) : mU V = mU V' := by
  have h1 := qC_add_mU V
  have h2 := qC_add_mU V'
  have := qC_eq h
  omega

theorem τI_eq (h : V.schur = V'.schur) : τI V = τI V' := by
  have hd := congrArg (fun p : GradedRing => p.coeff (qC V)) (det_coherent_eq h)
  rw [coeff_det_coherent_q, qC_eq h, coeff_det_coherent_q, mU_eq h] at hd
  have hρ : (MvPolynomial.X none : CoordRing) ^ mU V' ≠ 0 :=
    pow_ne_zero _ (MvPolynomial.X_ne_zero _)
  have hs1 : τI V * τI V = 1 := sortSign_sq (betaDiagramOf V)
  have hs2 : τI V' * τI V' = 1 := sortSign_sq (betaDiagramOf V')
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hs1 with h1 | h1 <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hs2 with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1, h2] at hd
    have : embX (coreOf V).schur = embX (-(coreOf V').schur) := by
      rw [map_neg]
      refine mul_left_cancel₀ hρ ?_
      push_cast at hd
      linear_combination hd
    exact schur_ne_neg (embX_injective this)
  · exfalso
    rw [h1, h2] at hd
    have : embX (coreOf V').schur = embX (-(coreOf V).schur) := by
      rw [map_neg]
      refine mul_left_cancel₀ hρ ?_
      push_cast at hd
      linear_combination -hd
    exact schur_ne_neg (embX_injective this)
  · rw [h1, h2]

/-- The grade `q - 1` of the adjugate difference, in terms of the two cores. -/
theorem gradeDiff_core (h : V.schur = V'.schur) (j k : ℤ) :
    gradeDiff (qC V - 1) V V' j k = (τI V : CoordRing) * (MvPolynomial.X none ^ mU V *
      cohToCoord (keyAdj (coreOf V) j k - keyAdj (coreOf V') j k)) := by
  have h2 := gradeAdj_core V' j k
  rw [← qC_eq h] at h2
  unfold gradeDiff
  rw [gradeAdj_core V, h2, ← τI_eq h, ← mU_eq h, map_sub]
  ring

theorem factor_ne_zero : (τI V : CoordRing) * MvPolynomial.X none ^ mU V ≠ 0 :=
  mul_ne_zero (by exact_mod_cast sortSign_ne_zero _) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem keyAdj_eq_of_gradeDiff (h : V.schur = V'.schur) {j k : ℤ}
    (h0 : gradeDiff (qC V - 1) V V' j k = 0) : keyAdj (coreOf V) j k = keyAdj (coreOf V') j k := by
  rw [gradeDiff_core h, ← mul_assoc] at h0
  exact sub_eq_zero.mp (cohToCoord_injective
    (by rw [map_zero]; exact (mul_eq_zero.mp h0).resolve_left factor_ne_zero))

theorem gradeDiff_lt (h : V.schur = V'.schur) {g : ℕ} (hg : g + 1 < qC V) (j k : ℤ) :
    gradeDiff g V V' j k = 0 := by
  unfold gradeDiff
  rw [gradeAdj_lt V hg, gradeAdj_lt V' (by rw [← qC_eq h]; exact hg), sub_zero]

/-- Profiles with the same row and column values are equal. -/
theorem profile_eq_of_vals (hr : rowVals (betaDiagramOf V) = rowVals (betaDiagramOf V'))
    (hc : colVals (betaDiagramOf V) = colVals (betaDiagramOf V')) : V = V' := by
  have hxi : V.xi = V'.xi := strictAnti_eq_of_range_eq V.xi_strictAnti V'.xi_strictAnti
    (by ext y; have := congrArg (y ∈ ·) hr; simpa [rowVals, betaDiagramOf] using this)
  have hze : V.zeta = V'.zeta := strictAnti_eq_of_range_eq V.zeta_strictAnti V'.zeta_strictAnti
    (by ext y; have := congrArg (y ∈ ·) hc; simpa [colVals, betaDiagramOf] using this)
  refine Profile.ext (funext fun i => ?_) (funext fun j => ?_)
  · have h1 := V.xi_sub_zeta i
    have h2 := V'.xi_sub_zeta i
    rw [hxi, hze] at h1
    omega
  · have h1 := V.xi_succ_sub_zeta_castSucc j
    have h2 := V'.xi_succ_sub_zeta_castSucc j
    rw [hxi, hze] at h1
    omega

end Coequal

/-! ### The assembly -/

theorem firstGrade_same_rows {n : ℕ} (V V' : Profile n) (hM : V.xi 0 = V'.xi 0)
    (h3 : 3 ≤ V.xi 0) (h : V.schur = V'.schur) (hne : ∀ t : ℤ × ℤ, V'.cells ≠ translate t V.cells)
    (μ : ℕ) (hμ : ∃ j k, gradeDiff μ V V' j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g V V' j k = 0) :
    FirstGradeConclusion μ V V' := by
  set q := qC V with hq
  have hq0 : 0 < q := qC_pos V
  have hNV := coreNorm V
  have hNV' := coreNorm V'
  rw [← hM] at hNV'
  -- the corner
  have hκeq : absAdj V (V.xi 0) 0 = absAdj V' (V.xi 0) 0 := by
    rw [absAdj_top_zero, hM, absAdj_top_zero, cohCorner_eq_of_profile h]
  have hκ : keyAdj (coreOf V) (V.xi 0) 0 = keyAdj (coreOf V') (V.xi 0) 0 :=
    keyAdj_eq_of_gradeDiff h (by unfold gradeDiff gradeAdj; rw [hκeq, sub_self])
  have hCG : CornerGrade V V' (q - 1) := by
    refine ⟨by unfold rightBd; rw [← hM]; exact hκeq, gradeAdj_top_zero_ne_zero V, ?_, ?_⟩
    · intro i e he
      exact ⟨gradeAdj_lt V (by omega) _ _, gradeAdj_lt V' (by rw [← qC_eq h]; omega) _ _⟩
    · intro l e he
      exact ⟨gradeAdj_lt V (by omega) _ _, gradeAdj_lt V' (by rw [← qC_eq h]; omega) _ _⟩
  -- the grade of the first difference and the half-window
  obtain ⟨μ₀, hμ₀, hlow, hHW⟩ : ∃ μ₀, (∃ j k, gradeDiff μ₀ V V' j k ≠ 0) ∧
      (∀ g < μ₀, ∀ j k, gradeDiff g V V' j k = 0) ∧ HalfWindow μ₀ V V' := by
    by_cases hcore : univ.image (coreOf V).row = univ.image (coreOf V').row ∧
        univ.image (coreOf V).col = univ.image (coreOf V').col
    · -- literal cores: grade `q`
      have hkey := keyAdj_eq_of_image_eq hcore.1 hcore.2
      have hq1 : ∀ j k, gradeDiff (q - 1) V V' j k = 0 := fun j k => by
        rw [gradeDiff_core h, hkey, sub_self, map_zero, mul_zero, mul_zero]
      have hU : unitVals' (betaDiagramOf V) ≠ unitVals' (betaDiagramOf V') := by
        intro hU
        apply hne 0
        rw [SkewGluing.translate_zero, profile_eq_of_vals (V := V) (V' := V')
          (by rw [rowVals_eq V, rowVals_eq V', hcore.1, hU])
          (by rw [colVals_eq V, colVals_eq V', hcore.2, hU])]
      -- a restoration on one side only
      have key : ∀ {W W' : Profile n}, W.xi 0 = W'.xi 0 → W.schur = W'.schur →
          univ.image (coreOf W).row = univ.image (coreOf W').row →
          univ.image (coreOf W).col = univ.image (coreOf W').col →
          ∀ z ∈ unitVals' (betaDiagramOf W), z ∉ unitVals' (betaDiagramOf W') →
          gradeDiff (qC W) W W' z 0 ≠ 0 ∧ gradeDiff (qC W) W W' (W.xi 0) z ≠ 0 ∧
            0 < z ∧ z < W.xi 0 := by
        intro W W' hWM hW hr hc z hz hz'
        have hzr : ∀ r, W'.xi r ≠ z := by
          intro r hr'
          have : z ∈ rowVals (betaDiagramOf W') := mem_image.mpr ⟨r, mem_univ _, hr'⟩
          rw [rowVals_eq, ← hr, mem_union] at this
          rcases this with h1 | h1
          · have h2 : z ∈ rowVals (betaDiagramOf W) \ unitVals' (betaDiagramOf W) := by
              rw [← image_core_row]; exact h1
            exact (mem_sdiff.mp h2).2 hz
          · exact hz' h1
        have hzc : ∀ c, W'.zeta c ≠ z := by
          intro c hc'
          have : z ∈ colVals (betaDiagramOf W') := mem_image.mpr ⟨c, mem_univ _, hc'⟩
          rw [colVals_eq, ← hc, mem_union] at this
          rcases this with h1 | h1
          · have h2 : z ∈ colVals (betaDiagramOf W) \ unitVals' (betaDiagramOf W) := by
              rw [← image_core_col]; exact h1
            exact (mem_sdiff.mp h2).2 hz
          · exact hz' h1
        refine ⟨?_, ?_, rowVals_pos _ W.zeta_last (mem_inter.mp hz).1,
          colVals_lt _ (mem_inter.mp hz).2⟩
        · unfold gradeDiff
          rw [gradeAdj_vanish W' _ _ _ (Or.inl hzr), sub_zero]
          exact gradeAdj_unit_col_ne_zero W hz
        · unfold gradeDiff
          rw [gradeAdj_vanish W' _ _ _ (Or.inr hzc), sub_zero]
          exact gradeAdj_unit_row_ne_zero W hz
      obtain ⟨z, h1, h2, hz0, hzM⟩ : ∃ z, gradeDiff q V V' z 0 ≠ 0 ∧
          gradeDiff q V V' (V.xi 0) z ≠ 0 ∧ 0 < z ∧ z < V.xi 0 := by
        by_cases hzV : ∃ z ∈ unitVals' (betaDiagramOf V), z ∉ unitVals' (betaDiagramOf V')
        · obtain ⟨z, hz, hz'⟩ := hzV
          exact ⟨z, key hM h hcore.1 hcore.2 z hz hz'⟩
        · push Not at hzV
          obtain ⟨z, hz', hz⟩ : ∃ z ∈ unitVals' (betaDiagramOf V'),
              z ∉ unitVals' (betaDiagramOf V) := by
            by_contra hc; push Not at hc
            exact hU (Subset.antisymm hzV hc)
          obtain ⟨k1, k2, k3, k4⟩ := key hM.symm h.symm hcore.1.symm hcore.2.symm z hz' hz
          refine ⟨z, ?_, ?_, k3, by rw [hM]; exact k4⟩
          · rw [hq, qC_eq h]; unfold gradeDiff at k1 ⊢
            intro h0; apply k1; linear_combination -h0
          · rw [hq, qC_eq h, hM]; unfold gradeDiff at k2 ⊢
            intro h0; apply k2; linear_combination -h0
      refine ⟨q, ⟨z, 0, h1⟩, fun g hg j k => ?_, ?_⟩
      · rcases Nat.lt_or_ge (g + 1) q with hg' | hg'
        · exact gradeDiff_lt h hg' j k
        · rw [show g = q - 1 by omega]; exact hq1 j k
      · obtain ⟨zn, rfl⟩ : ∃ zn : ℕ, (zn : ℤ) = z := ⟨z.toNat, by omega⟩
        by_cases hw : (zn : ℤ) ≤ V.xi 0 / 2
        · refine ⟨zn, by omega, hw, Or.inl ?_⟩
          rw [← gradeDiff_right q V V' zn hM]; exact h2
        · obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = V.xi 0 - zn := ⟨(V.xi 0 - zn).toNat, by omega⟩
          refine ⟨l, by omega, by omega, Or.inr ?_⟩
          rw [← gradeDiff_left q V V' l hM, hl, show V.xi 0 - (V.xi 0 - (zn : ℤ)) = zn by ring]
          exact h1
    · -- different cores: grade `q - 1`
      have hHW : HalfWindow (q - 1) V V' := by
        by_contra hno
        apply hcore
        refine core_eq_of_window hNV hNV' hκ (fun i hi1 hi2 => ?_) (fun l hl1 hl2 => ?_)
        · refine keyAdj_eq_of_gradeDiff h ?_
          rw [gradeDiff_right _ V V' i hM]
          by_contra hc; exact hno ⟨i, hi1, hi2, Or.inl hc⟩
        · refine keyAdj_eq_of_gradeDiff h ?_
          rw [gradeDiff_left _ V V' l hM]
          by_contra hc; exact hno ⟨l, hl1, hl2, Or.inr hc⟩
      obtain ⟨b, -, -, hb⟩ := id hHW
      refine ⟨q - 1, ?_, fun g hg j k => gradeDiff_lt h (by omega) j k, hHW⟩
      rcases hb with hb | hb
      · exact ⟨V.xi 0, b, by rw [gradeDiff_right _ V V' b hM]; exact hb⟩
      · exact ⟨V.xi 0 - b, 0, by rw [gradeDiff_left _ V V' b hM]; exact hb⟩
  -- the given first grade is this one
  have hμeq : μ = μ₀ := by
    obtain ⟨j, k, hjk⟩ := hμ
    obtain ⟨j₀, k₀, hjk₀⟩ := hμ₀
    rcases lt_trichotomy μ μ₀ with hlt | heq | hgt
    · exact absurd (hlow μ hlt j k) hjk
    · exact heq
    · exact absurd (hfirst μ₀ hgt j₀ k₀) hjk₀
  subst hμeq
  exact firstGradeConclusion_of_boundary V V' hM h3 hfirst (coupledEq_of_schur_eq hM h)
    (diagonalEq_of_schur_eq hM h) hCG hHW

/-- **`ph:first-grade`.** -/
theorem firstGradeStatement : FirstGradeStatement := by
  intro n n' V V' hM h3 h hne μ hμ hfirst
  obtain rfl := rows_eq_of_schur_eq h
  exact firstGrade_same_rows V V' hM h3 h hne μ hμ hfirst

end SkewRibbonRecognition.Endpoints
