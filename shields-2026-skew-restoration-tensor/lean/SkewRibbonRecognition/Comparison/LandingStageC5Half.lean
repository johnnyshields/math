-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC5Half.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC5Half.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC5Half.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC5Grade

/-!
# The first graded part of the cutoff-two current when the second factor is the half-turn

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the first graded part
`J_2^{[λ]}` of the cutoff-two current of a landing is nonzero.  When the second coarse factor is
the half-turn of the first, `D(V') = -D(V)` (`plainSpliceDiff_rotate`), so the current is
`2 D(V)` and the single-diagram theorem `splice_nonzero` applies.

* `gradeDiff_lt_landing`: the adjugate difference of a landing vanishes in every grade `g` with
  `g + 1` below the core rank, from `L.schur_eq`.
* `landingFirstSplice_of_le`: below the core rank, `LandingFirstSplice L μ` reduces to the single
  clause `gradeSplice L μ ≠ 0`.
* `landingFirstSplice_of_halfTurn`: for `V' = V*` up to translation there is a grade `μ` with
  `LandingFirstSplice L μ`.
* `landingGradientEq_of_halfTurn`: the diagonal gradient equation of a landing whose second factor
  is the half-turn of the first.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints Finset Matrix Polynomial SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.UnitRestoration MvPolynomial

/-! ### The vanishing clause from coequality -/

theorem gradeDiff_lt' {n n' : ℕ} (V : Profile n) (V' : Profile n') (h : V.schur = V'.schur)
    {g : ℕ} (hg : g + 1 < qC V) (j k : ℤ) : gradeDiff g V V' j k = 0 := by
  obtain rfl := (SkewGluing.Profile.rows_eq_of_schur_eq h).1
  exact gradeDiff_lt h hg j k

theorem landing_profile_schur_eq (L : LandingData) :
    (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
  have := L.schur_eq
  rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this

/-- **The vanishing clause of `LandingFirstSplice` from `L.schur_eq`**: the adjugate difference of
a landing vanishes in every grade `g` with `g + 1` below the core rank. -/
theorem gradeDiff_lt_landing (L : LandingData) {g : ℕ} (hg : g + 1 < qC (cellProfile L.V).2)
    (j k : ℤ) : gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0 :=
  gradeDiff_lt' _ _ (landing_profile_schur_eq L) hg j k

/-- **`LandingFirstSplice` reduces to the single clause `gradeSplice L μ ≠ 0`** at every grade
`μ` below the core rank. -/
theorem landingFirstSplice_of_le (L : LandingData) {μ : ℕ} (hμ : μ < qC (cellProfile L.V).2)
    (h : gradeSplice L μ ≠ 0) : LandingFirstSplice L μ :=
  ⟨fun g hg j k => gradeDiff_lt_landing L (by omega) j k, h⟩

/-- At the core rank itself the vanishing clause also needs the grade `qC - 1` to vanish, which
holds when the keyed adjugates of the two zero-free cores agree. -/
theorem landingFirstSplice_of_core {n : ℕ} (V V' : Profile n) (hs : V.schur = V'.schur)
    (hkey : ∀ j k, keyAdj (coreOf V) j k = keyAdj (coreOf V') j k) {g : ℕ} (hg : g < qC V)
    (j k : ℤ) : gradeDiff g V V' j k = 0 := by
  by_cases h : g + 1 < qC V
  · exact gradeDiff_lt hs h j k
  · have : g = qC V - 1 := by omega
    subst this
    rw [gradeDiff_core hs, hkey j k, sub_self, map_zero, mul_zero, mul_zero]

/-! ### The half-turn case -/

theorem sameLists_image_row {m m' : ℕ} {D : BetaDiagram m} {E : BetaDiagram m'}
    (h : SameLists D E) : univ.image D.row = univ.image E.row := by
  obtain ⟨rfl, hr, hc⟩ := h
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, (hr i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, hr i⟩

theorem sameLists_image_col {m m' : ℕ} {D : BetaDiagram m} {E : BetaDiagram m'}
    (h : SameLists D E) : univ.image D.col = univ.image E.col := by
  obtain ⟨rfl, hr, hc⟩ := h
  ext y
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i, (hc i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, hc i⟩

theorem profile_rotate_eq_self {n : ℕ} {P : Profile n}
    (h : betaDiagramOf P.rotate = betaDiagramOf P) : P.rotate = P := by
  have hx : P.rotate.xi = P.xi := congrArg BetaDiagram.row h
  have hz : P.rotate.zeta = P.zeta := congrArg BetaDiagram.col h
  refine Profile.ext (funext fun i => ?_) (funext fun j => ?_)
  · have h1 := P.rotate.xi_sub_zeta i
    have h2 := P.xi_sub_zeta i
    rw [hx, hz] at h1
    omega
  · have h1 := P.rotate.xi_succ_sub_zeta_castSucc j
    have h2 := P.xi_succ_sub_zeta_castSucc j
    rw [hx, hz] at h1
    omega

/-- A landing whose second coarse factor is a translate of the half-turn of the first. -/
def HalfTurnPair (L : LandingData) : Prop := ∃ t, L.V' = translate t (SkewGluing.rotate L.V)

theorem cellProfile_of_halfTurn {L : LandingData} (h : HalfTurnPair L) :
    cellProfile L.V' = ⟨(cellProfile L.V).1, (cellProfile L.V).2.rotate⟩ := by
  obtain ⟨t, ht⟩ := h
  rw [ht, cellProfile_translate (isConnectedSkew_rotate L.connV), cellProfile_rotate L.connV]

theorem currentPoly_halfTurn {L : LandingData} (h : HalfTurnPair L) :
    currentPoly L = plainSpliceDiff (cellProfile L.V).2 + plainSpliceDiff (cellProfile L.V).2 := by
  have h1 : plainSpliceDiff (cellProfile L.V').2 = plainSpliceDiff (cellProfile L.V).2.rotate := by
    rw [cellProfile_of_halfTurn h]
  rw [currentPoly_eq, h1, plainSpliceDiff_rotate, sub_neg_eq_add]

theorem rotation_ne_of_halfTurn {L : LandingData} (h : HalfTurnPair L) :
    (betaDiagramOf (cellProfile L.V).2).rotation ≠ betaDiagramOf (cellProfile L.V).2 := by
  intro hrot
  set P := (cellProfile L.V).2 with hP
  have hPr : P.rotate = P := profile_rotate_eq_self (by rw [betaDiagramOf_rotate]; exact hrot)
  obtain ⟨t, ht⟩ := h
  obtain ⟨v, hv⟩ := L.connV.exists_translate_cells
  obtain ⟨w, hw⟩ := (isConnectedSkew_rotate L.connV).exists_translate_cells
  rw [cellProfile_rotate L.connV] at hw
  change SkewGluing.rotate L.V = translate w P.rotate.cells at hw
  rw [hPr] at hw
  refine L.ne (t + w - v) ?_
  have hV : P.cells = translate (-v) L.V := by
    conv_rhs => rw [hv]
    rw [translate_translate, neg_add_cancel, translate_zero]
  rw [ht, hw, hV, translate_translate, translate_translate]
  congr 1

theorem sameLists_core_congr {n : ℕ} {X Y : BetaDiagram (n + 1)} (h : X = Y) :
    SameLists (coreDiagram X) (coreDiagram Y) := by
  subst h; exact SameLists.refl _

/-- A normalized copy of the zero-free core, with the half-turn fixed exactly when the core is
symmetric. -/
theorem core_copy {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) :
    ∃ (b : ℕ) (B : BetaDiagram (b + 1)), SameLists (coreDiagram D) B ∧ IsNorm B := by
  obtain ⟨b, hb⟩ : ∃ b, coreCount D = b + 1 :=
    ⟨coreCount D - 1, by have := coreCount_pos_of_pos D (Nat.succ_pos n); omega⟩
  refine ⟨b, castDiagram (coreDiagram D) hb, sameLists_castDiagram _ hb, ?_⟩
  obtain ⟨hcc, hr, hc⟩ := sameLists_castDiagram (coreDiagram D) hb
  have e : Fin.cast hcc (Fin.cast hcc.symm (Fin.last b)) = Fin.last b := Fin.ext rfl
  have h1 := hc (Fin.cast hcc.symm (Fin.last b))
  rw [e, coreDiagram_col] at h1
  have h2 : coreColEmb D (Fin.cast hcc.symm (Fin.last b)) = Fin.last n := by
    have := (coreColEmb_last_iff D (Fin.cast hcc.symm (Fin.last b))).mpr (by simp [hcc])
    exact Fin.ext (by simp; omega)
  rw [h2] at h1
  exact h1.symm.trans hD

/-- A symmetric zero-free core is the same list pair as the core of the half-turn. -/
theorem core_rotation_sameLists {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D)
    (hsym : (coreDiagram D).Symmetric) :
    SameLists (coreDiagram D.rotation) (coreDiagram D) := by
  obtain ⟨b, B, hBV, hBn⟩ := core_copy D hD
  have hB := sameLists_coreDiagram_rotation D B hBV
  have hrot : B.rotation = B := (symmetric_iff_rotation hBV hBn).mp hsym
  rw [hrot] at hB
  exact hB.trans hBV.symm

/-- **The first graded part of the cutoff-two current when the second factor is the half-turn of
the first.**  There is a grade `μ` with `C^{[g]} = 0` for `g < μ` and `J_2^{[μ+1]} ≠ 0`. -/
theorem landingFirstSplice_of_halfTurn (L : LandingData) (h : HalfTurnPair L) :
    ∃ μ, LandingFirstSplice L μ := by
  set P := (cellProfile L.V).2 with hP
  set D0 := betaDiagramOf P with hD0
  have hn0 : IsNorm D0 := betaDiagramOf_isNorm P
  have hc0 : D0.Connected := betaDiagramOf_connected P
  obtain ⟨-, hns, hsy⟩ := splice_nonzero SkewCoframeRigidity.Unshifted.cellCap_vanishing D0 hn0
    hc0 (rotation_ne_of_halfTurn h)
  have hkpos : 0 < coreCount D0 := coreCount_pos_of_pos D0 (Nat.succ_pos _)
  have hcur : toComplete (currentPoly L) = cellSpliceDiff D0 hn0 + cellSpliceDiff D0 hn0 := by
    rw [currentPoly_halfTurn h, map_add, toComplete_plainSpliceDiff]
  -- the first graded part from a nonvanishing component of the specialization
  have key : ∀ lam : ℕ, 1 ≤ lam → homogeneousComponent lam (cellSpliceDiff D0 hn0) ≠ 0 →
      (∀ g < lam - 1, ∀ j k : ℤ,
        gradeDiff g P (cellProfile L.V').2 j k = 0) → LandingFirstSplice L (lam - 1) := by
    intro lam hlam hne hlow
    refine ⟨hlow, ?_⟩
    rw [gradeSplice_eq L (lam - 1), ← currentPoly_eq, show lam - 1 + 1 = lam by omega]
    intro h0
    have := toComplete_coeff_scaleEps (currentPoly L) lam
    rw [h0, map_zero, hcur, map_add, ← two_mul] at this
    exact hne ((mul_eq_zero.mp this.symm).resolve_left (by norm_num))
  by_cases hsym : (coreDiagram D0).Symmetric
  · obtain ⟨-, hnz⟩ := hsy hsym
    refine ⟨coreCount D0 + 1 - 1, key (coreCount D0 + 1) (by omega) hnz ?_⟩
    intro g hg j k
    have hprof := cellProfile_of_halfTurn h
    have hsch : P.schur = (cellProfile L.V').2.schur := landing_profile_schur_eq L
    have e1 : gradeDiff g P (cellProfile L.V').2 j k = gradeDiff g P P.rotate j k := by
      rw [hprof]
    have hsch' : P.schur = P.rotate.schur := by
      rw [hprof] at hsch; exact hsch
    have hsl : SameLists (coreOf P.rotate) (coreOf P) :=
      (sameLists_core_congr (betaDiagramOf_rotate P)).trans (core_rotation_sameLists D0 hn0 hsym)
    have hkey := keyAdj_eq_of_image_eq (sameLists_image_row hsl).symm
      (sameLists_image_col hsl).symm
    rw [e1]
    exact landingFirstSplice_of_core P P.rotate hsch' hkey (by change g < coreCount D0; omega) j k
  · obtain ⟨-, hnz⟩ := hns hsym
    refine ⟨coreCount D0 - 1, key (coreCount D0) hkpos hnz ?_⟩
    intro g hg j k
    exact gradeDiff_lt_landing L (by change g + 1 < coreCount D0; omega) j k

/-- **The diagonal gradient equation of a landing whose second coarse factor is the half-turn of
the first**, from the baseline data alone. -/
theorem landingGradientEq_of_halfTurn {L : LandingData} {s t r v : ℕ} (hw : 0 ≤ L.μ.width)
    (σ : Fin (landingRows L).card)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (B₀ C₀ : Fin (landingRows L).card → ℕ)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (hr : r = L.μ.period.toNat) {Q β τ : ℕ} (D : RotSameData L s t r v B₀ C₀ Q β τ)
    (hτ : τ ≤ 1) (T : WaveTransports L s t r v B₀ C₀ Q β) (h : HalfTurnPair L) :
    LandingGradientEq L s t σ := by
  obtain ⟨μ, hμ⟩ := landingFirstSplice_of_halfTurn L h
  exact landingGradientEq_of_firstSplice hw σ d B₀ C₀ hB hC hr D hτ T μ hμ

end SkewRibbonRecognition.Comparison
