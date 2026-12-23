/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailPhysicalReference
import SkewRestorationBash.Exit.RibbonOrdinaryAsymEmbedRange
import SkewRestorationBash.Exit.RibbonLiveWindowDichotomy
import SkewRestorationBash.Exit.RibbonLiveWindowRegular
import SkewRestorationBash.Exit.LiveFlagsBeta

/-!
# The cleared live reference of a shape, for the cap of the mate

TODO-COPIED: `mate_reference_cap_embedding`, `mate_label_injective`, `mate_flag_labels` are the
private lemmas `reference_cap_embedding`, `reference_label_injective`, `reference_flag_labels` of
`OrdinaryOneTailPhysicalReference`.
-/

open scoped Matrix

namespace SkewRestorationBash

section Physical

open Polynomial SkewGluing SkewGluing.MarkedInner
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters profileBetaDiagram)
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (rowPos colPos)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Kphys" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Kphys
local notation "Mat" => Matrix Seat Seat Kphys

theorem mate_label_injective : Function.Injective (fun i : Seat => (i.val : ℤ)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

theorem mate_flag_labels {S : Finset Seat} {U : Finset ℤ}
    (h : S.image (fun i => (i.val : ℤ)) = U) (i : Seat) :
    i ∈ S ↔ (i.val : ℤ) ∈ U := by
  rw [← h]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    exact mate_label_injective he ▸ hj


theorem mate_reference_cap_embedding {D : Diagram} (A : OneTailActualCap D w) :
    A.physicalBoard.physicalInverse =
      embeddedNegativeInverse (A.rowEquiv.toEmbedding.trans (capFlag A.rows))
        (A.colEquiv.toEmbedding.trans (capFlag A.cols))
        (((markedCapLowerMatrix D w)⁻¹).map (algebraMap Low Kphys)) := by
  let r := A.rowEquiv.toEmbedding.trans (capFlag A.rows)
  let c := A.colEquiv.toEmbedding.trans (capFlag A.cols)
  let J := ((markedCapLowerMatrix D w)⁻¹).map (algebraMap Low Kphys)
  change A.physicalBoard.physicalInverse = embeddedNegativeInverse r c J
  apply Matrix.ext
  intro i j
  have hiR : i ∈ Set.range c ↔ i ∈ A.cols := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (A.colEquiv k).property
    · intro hi
      exact ⟨A.colEquiv.symm ⟨i, hi⟩, congrArg Subtype.val (A.colEquiv.apply_symm_apply _)⟩
  have hjR : j ∈ Set.range r ↔ j ∈ A.rows := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (A.rowEquiv k).property
    · intro hj
      exact ⟨A.rowEquiv.symm ⟨j, hj⟩, congrArg Subtype.val (A.rowEquiv.apply_symm_apply _)⟩
  by_cases hi : i ∈ Set.range c
  · by_cases hj : j ∈ Set.range r
    · obtain ⟨ci, rfl⟩ := hi
      obtain ⟨rj, rfl⟩ := hj
      change embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols)
        (A.lowerInverse.map (algebraMap Low Kphys)) (c ci) (r rj) = _
      rw [embedded_entry_at_flags r c J, show c ci = capFlag A.cols (A.colEquiv ci) from rfl,
        show r rj = capFlag A.rows (A.rowEquiv rj) from rfl, embedded_entry_at_flags]
      simp only [OneTailActualCap.lowerInverse, J, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
    · rw [A.physicalBoard.input_absent (fun h => hj (hjR.mpr h)),
        embedded_entry_zero _ _ _ _ _ (Or.inr hj)]
  · rw [A.physicalBoard.output_absent (fun h => hi (hiR.mpr h)),
      embedded_entry_zero _ _ _ _ _ (Or.inl hi)]


open Polynomial in
/-- **The cleared live reference of the shape `U`, over the cap of `H`.**  The native live board `V`
of the mark `U` (flags `betaX U`, `betaY U`) satisfies
`χ • N(V) = χ • N(cap) − coframeTensor w 1 (L · g)` in the normalization of the cap gauge `g` of `H`,
with `χ = X − α` at the pole, `L` the coframe of the half-turn of `U`. -/
theorem mate_cleared_live_phys {H U : Diagram} (hU : IsConnectedSkew U) (hUw : span U = w)
    (hw : 0 < w) (A : OneTailActualCap H w) (c : HasPhysicalSquareCutBefore H (w + 1))
    (α : Low) (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) (a : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a) :
    ∃ V : OrdinaryGapBoard (rawBeforePole w),
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧ (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      ordinaryBalancedRaw w α • normalizedInverse
          (capSeriesGauge w (ordinaryMarkedCapUnit H w c)) V.physicalInverse =
        ordinaryBalancedRaw w α • normalizedInverse
          (capSeriesGauge w (ordinaryMarkedCapUnit H w c)) A.physicalBoard.physicalInverse -
        coframeTensor w 1 ((SkewAreaInduction.cellPhysicalCoframe (rotate U) : PS) *
          (ordinaryMarkedCapUnit H w c : PS)) := by
  obtain ⟨pr, V, hV, hprr, hprc, hres, hborder⟩ :=
    ordinary_one_tail_native_mark_border hU hUw hw α hα
  refine ⟨V, hV, ?_⟩
  let X' := OneTailClosedFlags.ofSpan U hU hUw
  have hRX : V.rows = X'.rows := Finset.ext fun i =>
    (hV i).1.trans (mate_flag_labels X'.row_labels i).symm
  have hCY : V.cols = X'.cols := Finset.ext fun i =>
    (hV i).2.trans (mate_flag_labels X'.col_labels i).symm
  have hcols : pr.cols = A.physicalBoard.cols := by
    rw [hprc, hCY, ha.2.2]
  have hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows := by
    intro i hi hne
    rw [ha.2.1] at hi
    rw [hprr, hRX]
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hi⟩
  have hcenter := ordinary_one_tail_reference_center A hU hUw α hα X' a ha
  have hd : A.physicalBoard.physicalInverse.col (Fin.last w) =
      coframeColumn w (ordinaryMappedCapSlope H w) := by
    rw [← Matrix.mulVec_single_one, mate_reference_cap_embedding A]
    exact mapped_ordinary_cap_last_input _ _ A.row_position A.col_position
  have hT : coframeTensor w (ordinaryMappedCapCenter H w α)
        (SkewAreaInduction.cellPhysicalCoframe (rotate U) : PowerSeries PhysicalCoframeField) =
      coframeTensor w (SkewAreaInduction.cellPhysicalCoframe U : PowerSeries PhysicalCoframeField)
        (SkewAreaInduction.cellPhysicalCoframe (rotate U) : PowerSeries PhysicalCoframeField) := by
    apply Matrix.ext
    intro i j
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, hcenter i]
  exact ordinary_cleared_live_reference pr A.physicalBoard V (ordinaryMarkedCapUnit H w c)
    (ordinaryMappedCapCenter H w α) (SkewAreaInduction.cellPhysicalCoframe (rotate U))
    (ordinaryMappedCapSlope H w) (ordinaryBalancedRaw w α) hcols hrows hd hres
    (ordinary_actual_cap_affine_series H w α) (by rw [hT]; exact hborder)

open SkewCoframeRigidity.Coframe (CohField) in
/-- The window gauge of `H` (Toeplitz of the creation coefficients) is the image, under the fixed-unit
inclusion, of the cap gauge series of `H`. -/
theorem mate_gauge_map {H : Diagram} {N : ℕ} (hlt : w < N + 1)
    (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1)
    (hcap : HasPhysicalSquareCutBefore H (w + 1)) :
    toeplitzGaugeUnit (w + 1) hg =
      Units.map (positiveRawEmbedding : PhysicalCoframeField →+* CohField).mapMatrix.toMonoidHom
        (capSeriesGauge w (ordinaryMarkedCapUnit H w hcap)) := by
  apply Units.ext
  apply Matrix.ext
  intro i k
  change Shields.toeplitzLower (wholeCreationCoefficients (cellProfile H).2 hTop) (w + 1) i k =
    positiveRawEmbedding (Shields.toeplitzLower (fun n => PowerSeries.coeff n
      (directedMarkedCap H w : PowerSeries PhysicalCoframeField)) (w + 1) i k)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hik : k.val ≤ i.val
  · rw [ite_eq_left hik, ite_eq_left hik]
    have hle : i.val - k.val ≤ w := (Nat.sub_le _ _).trans (Nat.lt_succ_iff.mp i.isLt)
    rw [Polynomial.coeff_coe]
    exact ordinary_no_tail_gauge_coeff_cut (⟨H, hTop⟩ : NoTailRead N) hlt hcap _ hle
  · rw [ite_eq_right hik, ite_eq_right hik, map_zero]

open SkewCoframeRigidity.Coframe (CohField) in
/-- A board over the physical raw matrix with the flags of a native board is the image of that
native board's embedded inverse. -/
theorem board_embedded_eq_map {B : OrdinaryGapBoard (rawBeforePole w)} {s : Type} [Fintype s]
    [DecidableEq s] (r c : s ↪ Fin (w + 1)) (Vw : Matrix s s CohField)
    (iAB : (physicalRawMatrix (w + 1)).submatrix r c * Vw = 1)
    (hr : ∀ x : Fin (w + 1), x ∈ Set.range r ↔ x ∈ B.rows)
    (hc : ∀ x : Fin (w + 1), x ∈ Set.range c ↔ x ∈ B.cols) :
    embeddedNegativeInverse r c Vw = B.physicalInverse.map positiveRawEmbedding := by
  classical
  have hmap : (rawBeforePole w).map positiveRawEmbedding = physicalRawMatrix (w + 1) :=
    one_tail_raw_before_pole_map w
  have hVA : (B.inverse.map positiveRawEmbedding) *
      (physicalRawMatrix (w + 1)).submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) = 1 := by
    have h := congrArg (fun M => M.map positiveRawEmbedding) B.inverse_mul_raw
    simp only [Matrix.map_mul] at h
    rw [← hmap]
    have e : ((rawBeforePole w).submatrix (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols))).map positiveRawEmbedding =
        ((rawBeforePole w).map positiveRawEmbedding).submatrix
          (Function.Embedding.subtype (· ∈ B.rows)) (Function.Embedding.subtype (· ∈ B.cols)) := rfl
    rw [← e]
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))
  have hrr : Set.range r = Set.range (Function.Embedding.subtype (· ∈ B.rows)) := by
    ext x; rw [hr x]; simp
  have hcc : Set.range c = Set.range (Function.Embedding.subtype (· ∈ B.cols)) := by
    ext x; rw [hc x]; simp
  rw [show B.physicalInverse.map positiveRawEmbedding =
      embeddedNegativeInverse (Function.Embedding.subtype (· ∈ B.rows))
        (Function.Embedding.subtype (· ∈ B.cols)) (B.inverse.map positiveRawEmbedding) from
    embed_map_ring positiveRawEmbedding _ _ _]
  exact embedded_eq_of_range (physicalRawMatrix (w + 1)) r c Vw _ _ _ hrr hcc iAB hVA

/-- TODO-COPIED from `PhysicalPoleTensor` (private there). -/
theorem mate_coframe_tensor_map {R k : Type*} [CommRing R] [CommRing k] (ρ : R →+* k)
    (w : ℕ) (r l : PowerSeries R) :
    (coframeTensor w r l).map ρ = coframeTensor w (PowerSeries.map ρ r) (PowerSeries.map ρ l) := by
  ext i j
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, map_mul]

open SkewCoframeRigidity.Coframe (CohField) in
open Polynomial in
/-- **The per-reading cleared live identity, in window form.**  For a live window of `H` carrying the
words of the connected shape `Wm` of span `w`, and the cap `A` of `H` with its omitted row `a`,
the live window band and the pin-0 cap window band satisfy
`χ • live = χ • cap − coframeTensor w 1 (L · g)` over `CohField`, where `χ` is the image of the pole
raw `X − α`, `L = cellPhysicalCoframe (rotate Wm)` and `g` the cap gauge series of `H`. -/
theorem mate_cleared_live_window {H Wm : Diagram} (hH : IsConnectedSkew H) (hWm : IsConnectedSkew Wm)
    {N t₁ a : ℕ} (hTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (h1 : 1 ≤ t₁)
    (ht₁ : t₁ + (w + 1) ≤ N + 1) (hw0 : 0 + (w + 1) ≤ N + 1) (hlt : w < N + 1)
    (hl : HasPhysicalSquareCutBefore H t₁) (hr : HasPhysicalSquareCutBefore H (t₁ + (w + 1)))
    (hcap : HasPhysicalSquareCutBefore H (w + 1))
    (hwords : ∀ k : ℕ, k ≤ w → Xw H ((t₁ + k : ℕ) : ℤ) = Xw Wm (k : ℤ) ∧
      Yw H ((t₁ + k : ℕ) : ℤ) = Yw Wm (k : ℤ))
    (hspan : span Wm = w) (hw : 0 < w) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Wm).2)
    (A : OneTailActualCap H w) (a' : Seat)
    (ha : (OneTailClosedFlags.ofSpan Wm hWm hspan).OmitsRow A.physicalBoard a')
    (hg : wholeCreationCoefficients (cellProfile H).2 hTop 0 = 1) :
    positiveRawEmbedding (ordinaryBalancedRaw w α) •
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
      positiveRawEmbedding (ordinaryBalancedRaw w α) •
        (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hw0) (strideWindow hw0) -
      coframeTensor w 1 (PowerSeries.map positiveRawEmbedding
        ((SkewAreaInduction.cellPhysicalCoframe (rotate Wm) : PowerSeries PhysicalCoframeField) *
          (ordinaryMarkedCapUnit H w hcap : PowerSeries PhysicalCoframeField))) := by
  obtain ⟨V, hVf, hid⟩ := mate_cleared_live_phys hWm hspan hw A hcap α hα a' ha
  have hGm := mate_gauge_map hlt hTop hg hcap
  -- the live window
  obtain ⟨hg1, S, r, c, Vw, iAB, iBA, hR, hC, hQ, -, -⟩ :=
    link_window_data' H hTop (t := t₁) (d := w + 1) ht₁ hl hr
  obtain ⟨hXe, hYe⟩ := live_flag_positions_eq hH hWm hTop h1 ht₁ r c hR hC hwords hspan
  have hrV : ∀ x : Fin (w + 1), x ∈ Set.range r ↔ x ∈ V.rows := by
    intro x
    rw [(hVf x).1, ← Xpos_profile_eq Wm, ← hXe]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Fin.ext (by exact_mod_cast hi)⟩
  have hcV : ∀ x : Fin (w + 1), x ∈ Set.range c ↔ x ∈ V.cols := by
    intro x
    rw [(hVf x).2, ← Ypos_profile_eq Wm, ← hYe]
    constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact ⟨i, Fin.ext (by exact_mod_cast hi)⟩
  have hLive : embeddedNegativeInverse r c Vw = V.physicalInverse.map positiveRawEmbedding :=
    board_embedded_eq_map r c Vw iAB hrV hcV
  -- the cap window
  have hcut0 : HasPhysicalSquareCutBefore H 0 := by
    intro i; exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcap' : HasPhysicalSquareCutBefore H (0 + (w + 1)) := by simpa using hcap
  obtain ⟨hg0, s0, r0, c0, V0, iAB0, iBA0, hR0', hC0', hQ0⟩ :=
    link_window_data H hTop (t := 0) (d := w + 1) hw0 hcut0 hcap'
  have hflag := one_tail_original_cap_flag_ranges (⟨H, hTop⟩ : NoTailRead N) A hcap hw0
  have hr0 : ∀ x : Fin (w + 1), x ∈ Set.range r0 ↔ x ∈ A.physicalBoard.rows := by
    intro x; rw [hR0' x]; exact (hflag x).1
  have hc0 : ∀ x : Fin (w + 1), x ∈ Set.range c0 ↔ x ∈ A.physicalBoard.cols := by
    intro x; rw [hC0' x]; exact (hflag x).2
  have hCap : embeddedNegativeInverse r0 c0 V0 =
      A.physicalBoard.physicalInverse.map positiveRawEmbedding :=
    board_embedded_eq_map r0 c0 V0 iAB0 hr0 hc0
  have hbL : (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow ht₁) (strideWindow ht₁) =
      (normalizedInverse (capSeriesGauge w (ordinaryMarkedCapUnit H w hcap)) V.physicalInverse).map
        positiveRawEmbedding := by
    rw [hQ, hLive, hGm, normalizedInverse_map_ring]
  have hbC : (emptyRibbonPhysicalQ H hTop).submatrix (strideWindow hw0) (strideWindow hw0) =
      (normalizedInverse (capSeriesGauge w (ordinaryMarkedCapUnit H w hcap))
        A.physicalBoard.physicalInverse).map positiveRawEmbedding := by
    rw [hQ0, hCap, hGm, normalizedInverse_map_ring]
  rw [hbL, hbC]
  have h2 := congrArg (fun M => M.map positiveRawEmbedding) hid
  beta_reduce at h2
  have h3 : ∀ (c : PhysicalCoframeField) (M : Matrix Seat Seat PhysicalCoframeField),
      (c • M).map positiveRawEmbedding = positiveRawEmbedding c • M.map positiveRawEmbedding := by
    intro c M; ext i j; simp
  rw [Matrix.map_sub _ (map_sub positiveRawEmbedding), h3, h3, mate_coframe_tensor_map, map_one] at h2
  exact h2

end Physical

end SkewRestorationBash
