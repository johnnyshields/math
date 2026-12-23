/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/InclusiveCapProduct.lean (dependency closure of the cell admission)
import SkewRestorationClock.CommonCut
import SkewRestorationClock.NonspanningZero
import SkewAreaInduction.SingleAnchorRestoration
import SkewCoframeRigidity.Stationary.TopSupport
import SkewCoframeRigidity.Stationary.Transcendence

/-!
# The inclusive original cap product

Use the whole physical product of the
unchanged originals and the two genuine cuts after the marked window, one in each direction.
The cut is before `w + 1`, not before `w`. A missing column is padded by zero; a retained column
at `w` is read from its genuine square solve. The source cuts follow from the sampled-height
formula. The mate's transported cuts and the identification of the supplied affine factors
with their actual physical cap solves are separate inputs.
-/

open scoped Matrix Polynomial

namespace SkewRestorationClock

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (colPos rowPos colPos_cast properMatrixOf topVecOf)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))
local notation "Kphys" => PhysicalCoframeField

/-- The complete first true cap in the directed reading, with output seat `w` still present. -/
noncomputable def directedMarkedCap (D : Diagram) (w : ℕ) : Kphys[X] :=
  cellCoframeBeforeCut D (w + 1)

private theorem proper_col_pos_eq_beta (D : Diagram) (i : Fin (cellProfile D).1) :
    (colPos (nativeBeta D) i : ℤ) = (cellProfile D).2.zeta i.castSucc := by
  have h := colPos_cast (nativeBeta D) i
  change (colPos (nativeBeta D) i : ℤ) =
    (cellProfile D).2.zeta i.castSucc - (cellProfile D).2.zeta (Fin.last _) at h
  simpa only [Profile.zeta_last, sub_zero] using h

/-- A positive seat of the true cap is a proper output if and only if the unchanged original's
closed column word has a one there. In particular this applies to the last seat `w`. -/
theorem proper_column_exists_iff_closed_word {D : Diagram} (hD : IsConnectedSkew D)
    {n : ℕ} (hn : 0 < n) (hDₙ : n ≤ span D) :
    (∃ j : Fin (cellProfile D).1, colPos (nativeBeta D) j = n) ↔ Yw D n = 1 := by
  have hword := (native_beta_words hD (k := (n : ℤ)) (by omega) (by omega)).2
  change ((n : ℤ) ∈ Finset.univ.image (cellProfile D).2.zeta ↔ Yw D n = 1) at hword
  rw [← hword]
  constructor
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, by
      rw [← proper_col_pos_eq_beta D j, hj]⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    cases i using Fin.lastCases with
    | last => rw [Profile.zeta_last] at hi; omega
    | cast j => exact ⟨j, by have := proper_col_pos_eq_beta D j; omega⟩

private theorem directed_marked_cap_coeff_zero_of_no_position {D : Diagram} {w n : ℕ}
    (hn : 0 < n)
    (habs : ∀ j : BeforeCut (rowPos (nativeBeta D)) (w + 1),
      colPos (nativeBeta D) j.val ≠ n) : (directedMarkedCap D w).coeff n = 0 := by
  classical
  unfold directedMarkedCap cellCoframeBeforeCut coframeBeforeCut
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, hn.ne', ite_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm (habs j)]

/-- A missing column contributes a literal zero, even at the inclusive end of the window. -/
theorem directed_marked_cap_coeff_zero_of_closed_word {D : Diagram} (hD : IsConnectedSkew D)
    {w n : ℕ} (hn : 0 < n) (hDₙ : n ≤ span D) (habs : Yw D n = 0) :
    (directedMarkedCap D w).coeff n = 0 := by
  apply directed_marked_cap_coeff_zero_of_no_position hn
  intro j hj
  have he := (proper_column_exists_iff_closed_word hD hn hDₙ).mp ⟨j.val, hj⟩
  rw [habs] at he
  exact zero_ne_one he

/-- The physical cap is bounded above by degree `w`. The square cut bounds the actual output
columns as well as the input rows; degree `w` itself is not discarded. -/
theorem directed_marked_cap_coeff_zero_above {D : Diagram} (hD : IsConnectedSkew D)
    {w n : ℕ} (hw : w < span D) (hcut : hwd D w = 1) (hn : w < n) :
    (directedMarkedCap D w).coeff n = 0 := by
  have hs : HasSquareCutBefore (rowPos (nativeBeta D)) (colPos (nativeBeta D)) (w + 1) :=
    nativeCut_of_hwd_pred hD (by omega) (by omega) (by simpa using hcut)
  apply directed_marked_cap_coeff_zero_of_no_position (by omega)
  intro j hj
  have := (hs j.val).mp j.property
  omega

/-- If the actual output column at `w` exists, its coefficient is the coordinate of the complete
earlier-square solve, not padding. No nonvanishing of this particular value is asserted. -/
theorem directed_marked_cap_top_coeff_of_closed_word {D : Diagram} (hD : IsConnectedSkew D)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span D) (hcut : hwd D w = 1) (hcol : Yw D w = 1) :
    ∃ j : BeforeCut (rowPos (nativeBeta D)) (w + 1),
      colPos (nativeBeta D) j.val = w ∧
      (directedMarkedCap D w).coeff w =
        -((Matrix.toSquareBlockProp (properMatrixOf physicalCoframeLetters (nativeBeta D))
          (fun i => rowPos (nativeBeta D) i < w + 1))⁻¹ *ᵥ
          (topVecOf physicalCoframeLetters (nativeBeta D) ∘ Subtype.val)) j := by
  classical
  obtain ⟨j, hj⟩ := (proper_column_exists_iff_closed_word hD hw₀ hw.le).mpr hcol
  have hs : HasSquareCutBefore (rowPos (nativeBeta D)) (colPos (nativeBeta D)) (w + 1) :=
    nativeCut_of_hwd_pred hD (by omega) (by omega) (by simpa using hcut)
  let j' : BeforeCut (rowPos (nativeBeta D)) (w + 1) := ⟨j, (hs j).mpr (by omega)⟩
  refine ⟨j', hj, ?_⟩
  unfold directedMarkedCap cellCoframeBeforeCut coframeBeforeCut
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, hw₀.ne', ite_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j']
  · simp [j', hj]
  · intro k _ hk
    have hpos : colPos (nativeBeta D) k.val ≠ w := by
      intro he
      apply hk
      apply Subtype.ext
      exact (SkewCoframeRigidity.Coframe.colPos_strictAnti (nativeBeta D)).injective
        (he.trans hj.symm)
    simp [Ne.symm hpos]
  · simp

/-- The two genuinely bounded cap coframes of the unchanged originals have equal product through
`w`. Only the original whole equality is differentiated, at positive raws `span F - n`; there is
no differentiation of a cap truncation and no `h₀` derivative. -/
theorem inclusive_directed_cap_product_of_cellSchur_eq {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1) :
    ∀ n ≤ w, (directedMarkedCap F w * directedMarkedCap (rotate F) w).coeff n =
      (directedMarkedCap H w * directedMarkedCap (rotate H) w).coeff n := by
  have hspan := span_eq_of_cellSchur_eq hF hH hwhole
  have hcap {D : Diagram} (hD : IsConnectedSkew D) (hDₙ : w < span D) (hc : hwd D w = 1) :
      HasPhysicalSquareCutBefore D (w + 1) :=
    nativeCut_of_hwd_pred hD (by omega) (by omega) (by simpa using hc)
  have hcF := hcap hF hw hFl
  have hcH := hcap hH (by omega) hHl
  have hcFr := hcap (isConnectedSkew_rotate hF) (by rwa [span_rotate]) hFr
  have hcHr := hcap (isConnectedSkew_rotate hH) (by rw [span_rotate]; omega) hHr
  have hrest := paired_cell_coframe_product_restrict_of_whole hF hH hwhole
    (L := w + 1) (by omega) hcF hcFr hcH hcHr
  intro n hn
  simpa only [directedMarkedCap, mul_comm] using (hrest n (by omega)).symm

/-- The source's two cuts just after the initial mark are supplied by the private singleton pin
in the legal composite and its full rotation. -/
theorem marked_source_end_cut_words {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) :
    hwd (ω.compose A) ω.widthZ = 1 ∧ hwd (rotate (ω.compose A)) ω.widthZ = 1 := by
  have hbase {η : MarkedInner} (hη : η.IsLegal) (hfη : 2 ≤ η.period) {B : Diagram}
      (hB : IsConnectedSkew B) : hwd (η.compose B) η.widthZ = 1 := by
    have hp := span_pos hB
    simpa only [zero_mul, zero_add, hwd_zero] using
      (hη.hwd_compose_private hfη hB (j := (0 : ℤ)) le_rfl (by omega)).1
  refine ⟨hbase hω.1 hf hA, ?_⟩
  have hr := hbase hω.rotate.1 (by simpa only [MarkedInner.period_rotate] using hf)
    (isConnectedSkew_rotate hA)
  rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.widthZ_rotate] at hr
  exact hr

/-- The original paired cap comparison for a genuine charted source. On the mate side the two
specified cut words are the output of square-cut transport, not an allocation of its cap flags. -/
theorem inclusive_directed_cap_product_of_compose {ω : MarkedInner}
    (hω : ω.IsLegalNonempty) (hf : 2 ≤ ω.period) {A H : Diagram}
    (hA : IsConnectedSkew A) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose A) = cellSchur H)
    (hHl : hwd H ω.widthZ = 1) (hHr : hwd (rotate H) ω.widthZ = 1) :
    ∀ n ≤ ω.width,
      (directedMarkedCap (ω.compose A) ω.width *
        directedMarkedCap (rotate (ω.compose A)) ω.width).coeff n =
      (directedMarkedCap H ω.width * directedMarkedCap (rotate H) ω.width).coeff n := by
  have hF := hω.1.isConnectedSkew_compose hA
  have hFw := MarkedInner.span_compose_Z hω.1 hA
  have hp := mul_pos (show (0 : ℤ) < span A by have := span_pos hA; omega)
    (show (0 : ℤ) < ω.period by omega)
  have hw' : ω.widthZ < (span (ω.compose A) : ℤ) := by omega
  have hw : ω.width < span (ω.compose A) := by
    exact_mod_cast (show (ω.width : ℤ) < (span (ω.compose A) : ℤ) from hw')
  obtain ⟨hFl, hFr⟩ := marked_source_end_cut_words hω hf hA
  exact inclusive_directed_cap_product_of_cellSchur_eq hF hH hwhole hw hFl hFr hHl hHr

/-- The actual field generated by the positive letters strictly below `h_w`. -/
noncomputable def markedCapLowerField (w : ℕ) : IntermediateField ℚ Kphys :=
  IntermediateField.adjoin ℚ ((fun k : ℕ+ => physicalCoframeLetters k) '' {k : ℕ+ | (k : ℕ) < w})

/-- The lower entries of a true cap use the actual positive letters below `w` and the fixed
unit. Entries at and above `w` are not used by its proper matrix. -/
noncomputable def markedCapLowerRaw (w : ℕ) (d : ℤ) : markedCapLowerField w :=
  if hd : 0 < d ∧ d < w then
    ⟨physicalCoframeLetters d.toNat,
      IntermediateField.subset_adjoin ℚ _
        ⟨⟨d.toNat, by omega⟩, show d.toNat < w by omega, rfl⟩⟩
  else if d = 0 then 1 else 0

private theorem marked_cap_lower_raw_of_neg (w : ℕ) (d : ℤ) (hd : d < 0) :
    markedCapLowerRaw w d = 0 := by
  simp [markedCapLowerRaw, show ¬ (0 < d ∧ d < w) by omega, show d ≠ 0 by omega]

/-- Evaluation of the one common affine variable at the actual raw `h_w`. -/
noncomputable def markedCapRawEval (w : ℕ) : Polynomial (markedCapLowerField w) →+* Kphys :=
  (Polynomial.aeval (R := markedCapLowerField w) (physicalCoframeLetters w)).toRingHom

/-- Positive physical letters are independent, so evaluation at the fresh positive raw cannot
collapse a polynomial over the lower physical field. -/
theorem marked_cap_raw_eval_injective {w : ℕ} (hw : 0 < w) :
    Function.Injective (markedCapRawEval w) := by
  have ha : AlgebraicIndependent ℚ (fun k : ℕ+ => physicalCoframeLetters k) := by
    have h := (MvPolynomial.algebraicIndependent_X ℕ+ ℚ).map'
      (f := IsScalarTower.toAlgHom ℚ Lambda Kphys) (IsFractionRing.injective Lambda Kphys)
    change AlgebraicIndependent ℚ (fun k : ℕ+ => algebraMap Lambda Kphys (MvPolynomial.X k)) at h
    simpa only [physicalCoframeLetters, hPos_pnat] using h
  let j : ℕ+ := ⟨w, hw⟩
  have hj : j ∉ {k : ℕ+ | (k : ℕ) < w} := by
    change ¬ w < w
    exact lt_irrefl w
  have ht : Transcendental (markedCapLowerField w) (physicalCoframeLetters w) :=
    (IntermediateField.transcendental_adjoin_iff).2 (ha.transcendental_adjoin (R := ℚ) hj)
  exact transcendental_iff_injective.mp ht

/-- If the four affine presentations evaluate to the complete first true cap solves, the full
raw-polynomial coefficient comparison required by `ordinary_zero_pinch_quadratic` follows.
The identification of each affine presentation with its cap solve is the input, not any
individual source--mate factor equality. -/
theorem inclusive_affine_cap_product_of_cellSchur_eq {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {w : ℕ} (hw₀ : 0 < w) (hw : w < span F)
    (hFl : hwd F w = 1) (hFr : hwd (rotate F) w = 1)
    (hHl : hwd H w = 1) (hHr : hwd (rotate H) w = 1)
    (α : markedCapLowerField w) {Rl dl Rh dh Sl el Sh eh : Polynomial (markedCapLowerField w)}
    (hfL : (ordinaryRawCoframe α Rl dl).map (markedCapRawEval w) = directedMarkedCap F w)
    (hfR : (ordinaryRawCoframe α Rh dh).map (markedCapRawEval w) = directedMarkedCap (rotate F) w)
    (hhL : (ordinaryRawCoframe α Sl el).map (markedCapRawEval w) = directedMarkedCap H w)
    (hhR : (ordinaryRawCoframe α Sh eh).map (markedCapRawEval w) = directedMarkedCap (rotate H) w) :
    ∀ n ≤ w,
      (ordinaryRawCoframe α Rl dl * ordinaryRawCoframe α Rh dh).coeff n =
        (ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n := by
  have hp := inclusive_directed_cap_product_of_cellSchur_eq hF hH hwhole hw hFl hFr hHl hHr
  intro n hn
  apply marked_cap_raw_eval_injective hw₀
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    hfL, hfR, hhL, hhR]
  exact hp n hn

open SkewRibbonPeriod.Response (flagI flagC)

/-- The original whole and the real first cuts supply the product input for the nonspanning
zero pinch. The four affine cap realizations are kept as physical-solve receipts. -/
theorem nonspanning_zero_quadratic_of_original_whole {F H W : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hW : IsConnectedSkew W) (hw : span W < span F)
    (hFl : hwd F (span W) = 1) (hFr : hwd (rotate F) (span W) = 1)
    (hHl : hwd H (span W) = 1) (hHr : hwd (rotate H) (span W) = 1)
    {s t : ℤ} (hs : s ∈ flagI W) (ht : t ∈ flagC W) (hnon : ¬ OrdinaryZeroSpans W s t)
    (lo : Matrix ((ordinaryFullCols W).erase 0) ((ordinaryFullRows W).erase s)
      (markedCapLowerField (span W)))
    (hi : Matrix ((ordinaryFullCols W).erase t) ((ordinaryFullRows W).erase (span W : ℤ))
      (markedCapLowerField (span W)))
    (hlo : lo * ordinaryCapMatrix (markedCapLowerRaw (span W)) ((ordinaryFullRows W).erase s)
      ((ordinaryFullCols W).erase 0) = 1)
    (hhi : hi * ordinaryCapMatrix (markedCapLowerRaw (span W))
      ((ordinaryFullRows W).erase (span W : ℤ)) ((ordinaryFullCols W).erase t) = 1)
    (α : markedCapLowerField (span W))
    {Rl Rh Sl el Sh eh : Polynomial (markedCapLowerField (span W))}
    (hfL : (ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W))).map
      (markedCapRawEval (span W)) = directedMarkedCap F (span W))
    (hfR : (ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).map
      (markedCapRawEval (span W)) = directedMarkedCap (rotate F) (span W))
    (hhL : (ordinaryRawCoframe α Sl el).map (markedCapRawEval (span W)) =
      directedMarkedCap H (span W))
    (hhR : (ordinaryRawCoframe α Sh eh).map (markedCapRawEval (span W)) =
      directedMarkedCap (rotate H) (span W)) :
    ∀ n ≤ span W,
      ((ordinaryRawCoframe α Rl (ordinaryTerminalSlope lo (span W)) *
        ordinaryRawCoframe α Rh (ordinaryReflectedSlope hi (span W))).coeff n).coeff 2 = 0 ∧
      ((ordinaryRawCoframe α Sl el * ordinaryRawCoframe α Sh eh).coeff n).coeff 2 = 0 := by
  have hw₀ : 0 < span W := by have := span_pos hW; omega
  have hprod := inclusive_affine_cap_product_of_cellSchur_eq hF hH hwhole hw₀ hw
    hFl hFr hHl hHr α hfL hfR hhL hhR
  exact ordinary_nonspanning_zero_pinch_quadratic hW hs ht hnon (markedCapLowerRaw (span W))
    (marked_cap_lower_raw_of_neg (span W)) lo hi hlo hhi α hprod

end SkewRestorationClock
