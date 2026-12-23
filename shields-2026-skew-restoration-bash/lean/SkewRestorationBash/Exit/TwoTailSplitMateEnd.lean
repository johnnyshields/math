/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitCapRank
import SkewRestorationBash.Exit.TwoTailSplitHeadRead
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpMateZeroPin
import SkewRestorationBash.LiveCapFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpSourceRho
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroSplit
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpZeroCoframes
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpHeadSchur

/-!
# The end block of a mate cap at a shared prime

At a root where each mate head of the first interior pin is occupied with a connected board `E`
of the width of the end block, the normalized column of the head is the unit series, the cap
creation column at the root is the coframe of `E`, and the cap has the full row list of `E`, the
proper columns of `E` and exactly one further column when its column count is the rank of `E`.

The theorem does not use the cap-gauge product relation `hpiZ` of `tts_split_mate_pin_flags`:
the individual product of the two series of each head is the intrinsic product, which fixes the
normalized column of each head to be the unit series.

Sorry-free.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewCofactorIndependence
open SkewCoframeRigidity.Coframe
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalCoframe
  physicalCoframeLetters_zero physicalEmbed physicalEmbed_letter physicalCoframe_map)

local notation "K" => PhysicalCoframeField

section MateEnd

theorem tts_physical_coframe_coeff_ne_zero_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {i : ℕ} (hi : 0 < i) :
    (physicalCoframe D).coeff i ≠ 0 ↔ i ∈ colSet D := by
  rw [← coframe_coeff_ne_zero_iff hD hi, ← physicalCoframe_map D, Polynomial.coeff_map]
  exact (map_ne_zero_iff physicalEmbed physicalEmbed.injective).symm

theorem tts_creation_off_flags {w : ℕ} (H : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    {rows cols : Finset (Fin (w + 1))} (B : Matrix (↥cols) (↥rows) K)
    {i : Fin (w + 1)} (hi : i ≠ 0) (hc : i ∉ cols) :
    creationColumn (embeddedNegativeInverse (capFlag rows) (capFlag cols) B) H
      (Pi.single 0 1) i = 0 := by
  let P := embeddedNegativeInverse (capFlag rows) (capFlag cols) B
  have hE (j : ↥cols) :
      ((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag cols) id).transpose i j =
        0 := by
    apply Matrix.one_apply_ne
    intro h
    change (j : Fin (w + 1)) = i at h
    exact hc (h ▸ j.property)
  have hP (j : Fin (w + 1)) : P i j = 0 := by
    change (-(((1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag cols) id).transpose *
      B * (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K).submatrix (capFlag rows) id)) i j = 0
    simp only [Matrix.neg_apply, Matrix.mul_apply, hE, zero_mul, Finset.sum_const_zero, neg_zero]
  change creationColumn P H (Pi.single 0 1) i = 0
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_of_ne hi, Matrix.mulVec, dotProduct, hP,
    zero_mul, Finset.sum_const_zero, add_zero]

theorem tts_proper_col_subset {w r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) (hw : span D = w) (α : K) {rows cols : Finset (Fin (w + 1))}
    (B : Matrix (↥cols) (↥rows) K)
    (hg : liveCapCreationAtPole α B = fun i => (physicalCoframe D).coeff i.val) :
    colSet D ⊆ cols.map Fin.valEmbedding := by
  intro i hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hi0 : 0 < i := hj ▸ colPos_pos D j
  have hiw : i < w + 1 := by
    rw [← hj, ← hw]
    exact (colPos_lt_span D j).trans (Nat.lt_succ_self _)
  let u : Fin (w + 1) := ⟨i, hiw⟩
  have hu : u ∈ cols := by
    by_contra hc
    have hug : liveCapCreationAtPole α B u = 0 :=
      tts_creation_off_flags _ B (fun h => (Nat.ne_of_gt hi0) (congrArg Fin.val h)) hc
    exact (tts_physical_coframe_coeff_ne_zero_iff hD hi0).mpr hi
      ((congrFun hg u).symm.trans hug)
  exact Finset.mem_map.mpr ⟨u, hu, rfl⟩

/-- **The flags of a cap whose creation column at the root is the coframe of a connected board.**
With the column count of the cap equal to the rank of the board, the cap has the full row list of
the board, the proper columns of the board, and exactly one further column. -/
theorem tts_cap_flags_of_creation {w r : ℕ} {D : Diagram}
    (A : OneTailActualCap D w) (α : markedCapLowerField w) {E : BetaDiagram (r + 1)}
    (hE : E.Connected) (hEw : span E = w)
    (hcreat : liveCapCreationAtPole (algebraMap (markedCapLowerField w) K α)
        (A.lowerInverse.map (algebraMap (markedCapLowerField w) K)) =
      fun i : Fin (w + 1) => (physicalCoframe E).coeff i.val)
    (hrank : A.cols.card = r + 1) :
    A.rows.map Fin.valEmbedding = insert w (rowSet E) ∧
      ∃ t : Fin (w + 1), t ∈ A.cols ∧ t.val ∉ colSet E ∧
        A.cols.map Fin.valEmbedding = insert t.val (colSet E) := by
  refine ⟨tts_zero_head_rows A α hE hEw hcreat hrank, ?_⟩
  have hsub := tts_proper_col_subset hE hEw (algebraMap (markedCapLowerField w) K α)
    (A.lowerInverse.map (algebraMap (markedCapLowerField w) K)) hcreat
  have hcard : (colSet E).card = r := by
    rw [colSet, Finset.card_image_of_injective _ (colPos_injective E), Finset.card_univ,
      Fintype.card_fin]
  have hlt : (colSet E).card < (A.cols.map Fin.valEmbedding).card := by
    rw [Finset.card_map, hcard, hrank]; omega
  obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hj
  refine ⟨t, ht, hjn, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hj
    · exact hsub hx
  · rw [Finset.card_map, hrank]
    have : (insert t.val (colSet E)).card = r + 1 := by
      have hjn' : t.val ∉ colSet E := hjn
      rw [Finset.card_insert_of_notMem hjn', hcard]
    omega


variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "inc" => positiveRawEmbedding
local notation "incl" => algebraMap Low PhysicalCoframeField

/-- The right series of an occupied head is the cap gauge at the root, through degree `w`. -/
theorem tts_head_right_eq_gauge {g : (PowerSeries Low)ˣ} {α : Low} {r : ℕ}
    {E : BetaDiagram (r + 1)} {Q : Matrix Seat Seat PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) E g α Q) (ρ : PowerSeries Low)
    (hprod : PowerSeries.trunc (w + 1) (P.right * P.left) = PowerSeries.trunc (w + 1) ρ)
    (hbranch : PowerSeries.trunc (w + 1) (P.output (w := w)) = PowerSeries.trunc (w + 1) 1 ∨
      PowerSeries.trunc (w + 1) (P.input (w := w)) = PowerSeries.trunc (w + 1) ρ) :
    PowerSeries.trunc (w + 1) (g : PowerSeries Low) = PowerSeries.trunc (w + 1) P.right := by
  have hl0 : PowerSeries.constantCoeff P.left = 1 := by
    apply (algebraMap Low PhysicalCoframeField).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using P.left_coeff (0 : Seat)
  let ul := tts_oneUnit P.left hl0
  rcases hbranch with hc | hrow
  · exact trunc_unit_of_normalized (w + 1) P.right g hc
  · symm
    apply tts_trunc_cancel (w + 1) (u := ul)
    change PowerSeries.trunc (w + 1) (P.left * P.right) =
      PowerSeries.trunc (w + 1) (P.left * (g : PowerSeries Low))
    rw [mul_comm P.left P.right]
    exact hprod.trans hrow.symm

/-- The cap creation column at the root is the coframe of the head, from the series equality. -/
theorem tts_creation_of_trunc {D : Diagram} {r : ℕ} {E : BetaDiagram (r + 1)}
    (A : OneTailActualCap D w) (α : Low) {Q : Matrix Seat Seat PhysicalCoframeField}
    (P : ConnectedMarkedPole (w := w) E (liveCapGaugeResidue α A.lowerInverse A.no_zero) α Q)
    (h : PowerSeries.trunc (w + 1) (liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries Low) = PowerSeries.trunc (w + 1) P.right) :
    liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      fun i : Seat => (physicalCoframe E).coeff i.val := by
  funext i
  have hc : PowerSeries.coeff i.val (liveCapGaugeResidue α A.lowerInverse A.no_zero :
      PowerSeries Low) = PowerSeries.coeff i.val P.right := by
    have := congrArg (fun p : Polynomial Low => p.coeff i.val) h
    simpa only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] using this
  rw [← P.right_coeff i, ← hc]
  exact (live_cap_residue_coeff α A.lowerInverse A.no_zero i).symm

/-- A cap whose creation column at the root is the coframe of a connected board has at most
as many columns as the board has rows. -/
theorem tts_cap_card_le {D : Diagram} (A : OneTailActualCap D w) (α : Low) {r : ℕ}
    {E : BetaDiagram (r + 1)} (hE : E.Connected) (hEw : span E = w)
    (hcreat : liveCapCreationAtPole (algebraMap Low PhysicalCoframeField α)
        (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) =
      fun i : Seat => (physicalCoframe E).coeff i.val) :
    A.cols.card ≤ r + 1 := by
  have hLow := live_cap_lower_raw_map (w := w) (rows := A.rows) (cols := A.cols) A.no_zero
  have hAB : (rawBeforePole w).submatrix (capFlag A.rows) (capFlag A.cols) *
      (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) = 1 := by
    rw [hLow, ← Matrix.map_mul]
    have hA := A.lower_inverse_laws.1
    change (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag A.rows) (capFlag A.cols) * A.lowerInverse = 1 at hA
    rw [hA, Matrix.map_one (algebraMap Low PhysicalCoframeField) (map_zero _) (map_one _)]
  have hs := cap_rows_subset_of_pole_equality hE hEw (algebraMap Low PhysicalCoframeField α)
    (A.lowerInverse.map (algebraMap Low PhysicalCoframeField)) A.no_zero hAB hcreat
  have hcr : A.rows.card = A.cols.card := A.physicalBoard.card_rows_eq_card_cols
  have h1 := Finset.card_le_card hs
  rw [Finset.card_map] at h1
  have h2 : (insert w (rowSet E)).card ≤ r + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [SkewCoframeRigidity.Coframe.rowSet,
      Finset.card_image_of_injective _ (rowPos_injective E), Finset.card_univ, Fintype.card_fin]
  omega

/-- The window flags of a head against the flags of its cap, from the cap's rows and columns. -/
theorem tts_window_flags_of_cap {N : ℕ} {D : NoTailRead N} {r : ℕ} {E : BetaDiagram (r + 1)}
    (hn : SkewCoframeRigidity.IsNorm E) (hEw : span E = w)
    (A : OneTailActualCap D.diagram w) (W : Fin (w + 1) → Fin (N + 1))
    (hE : ∀ x : Fin (w + 1),
      (W x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.row) ∧
      (W x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x.val : ℤ) ∈ Set.range E.col))
    (hrows : A.rows.map Fin.valEmbedding = insert w (rowSet E))
    (t : Fin (w + 1)) (htn : t.val ∉ colSet E)
    (hcols : A.cols.map Fin.valEmbedding = insert t.val (colSet E)) :
    ∀ x : Fin (w + 1),
      (W x ∈ Set.range (wholeProperRows (cellProfile D.diagram).2 D.top) ↔ x ∈ A.rows) ∧
      (W x ∈ Set.range (wholeProperCols (cellProfile D.diagram).2 D.top) ↔
        (x = 0 ∨ (x ∈ A.cols ∧ x ≠ t))) := by
  intro x
  have key : ∀ (S : Finset (Fin (w + 1))) (T : Finset ℕ), S.map Fin.valEmbedding = T →
      ∀ y : Fin (w + 1), y ∈ S ↔ y.val ∈ T := fun S T h y => by
    subst h; exact (Finset.mem_map' _).symm
  refine ⟨?_, ?_⟩
  · rw [(hE x).1, SkewCoframeRigidity.Coframe.mem_range_row E hn, key _ _ hrows x,
      Finset.mem_insert, hEw]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by have : x.val = i := by exact_mod_cast h
                         rw [this]; exact hi)
    · rintro (h | h)
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨x.val, h, rfl⟩
  · rw [(hE x).2, SkewCoframeRigidity.Coframe.mem_range_col E hn, key _ _ hcols x,
      Finset.mem_insert]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · left
        apply Fin.ext
        simpa using (by exact_mod_cast h : x.val = 0)
      · right
        have hxi : x.val = i := by exact_mod_cast h
        refine ⟨Or.inr (hxi ▸ hi), ?_⟩
        intro hxt
        exact htn (hxt ▸ hxi ▸ hi)
    · rintro (h | ⟨h1, h2⟩)
      · left
        have : x.val = 0 := by rw [h]; rfl
        exact_mod_cast this
      · right
        rcases h1 with h1 | h1
        · exact absurd (Fin.ext h1) h2
        · exact ⟨x.val, h1, rfl⟩

/-- **The end block of the mate caps at the first interior pin, at a shared prime.**  Each mate
cap has the full row list of its head, the proper columns of its head and exactly one further
column; the window of its reading has exactly the flags of the cap with that column replaced by
column zero. -/
theorem tts_split_mate_end_flags {N M p : ℕ} (rdH : Bool → NoTailRead N)
    (hN : M * p ≤ N + 1) (hw : 0 < w) (hp : w < p)
    {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (cH : ∀ σ, TtsPinCuts (rdH σ).diagram p w j)
    (capH : ∀ σ, OneTailActualCap (rdH σ).diagram w)
    (α : Low)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hZw : SkewGluing.span Z = w)
    (hmZ : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile Z).2)
    (hrank : (capH false).cols.card + (capH true).cols.card =
      2 * ((cellProfile Z).1 + 1))
    (Sf St : Matrix Seat Seat PhysicalCoframeField) (ρ : PowerSeries Low)
    (hSmaps : (Sf + St).map inc =
      oneTailBand (rdH false) p w j + oneTailBand (rdH true) p w j)
    (hρ0 : PowerSeries.constantCoeff ρ = 1)
    (hρk : ∀ k ≤ w, incl (PowerSeries.coeff k ρ) =
      (cellPhysicalCoframe Z * cellPhysicalCoframe (rotate Z)).coeff k)
    (hres : HasClearedLiveMatrix (markedCapRawEval w) α (Sf + St)
      (-(2 • coframeTensor w (1 : PowerSeries Low) ρ))) :
    ∀ σ : Bool, ∃ t' : Fin (w + 1), t' ∈ (capH σ).cols ∧
      ∀ x : Fin (w + 1),
        (strideWindow (tts_band_bound hN hp hjM) x ∈ Set.range
            (wholeProperRows (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          x ∈ (capH σ).rows) ∧
        (strideWindow (tts_band_bound hN hp hjM) x ∈ Set.range
            (wholeProperCols (cellProfile (rdH σ).diagram).2 (rdH σ).top) ↔
          (x = 0 ∨ (x ∈ (capH σ).cols ∧ x ≠ t'))) := by
  classical
  have he := marked_cap_raw_eval_injective hw
  have hgf0 := tts_cap_gauge_one (capH false) α
  have hgt0 := tts_cap_gauge_one (capH true) α
  obtain ⟨Pf, Vf, hPf, hVf, dVf⟩ := tts_split_head_read (rdH false) hN hw hp hj hjM (cH false)
    (capH false) α (tts_band_bound hN hp hjM)
  obtain ⟨Pt, Vt, hPt, hVt, dVt⟩ := tts_split_head_read (rdH true) hN hw hp hj hjM (cH true)
    (capH true) α (tts_band_bound hN hp hjM)
  have hPsum : Pf + Pt = Sf + St := by
    apply Matrix.map_injective (f := inc) positiveRawEmbedding.injective
    change (Pf + Pt).map inc = (Sf + St).map inc
    rw [Matrix.map_add _ (fun a b => map_add _ a b), hPf, hPt, hSmaps]
  have hres' : HasClearedLiveMatrix (markedCapRawEval w) α (Pf + Pt)
      (-(2 • coframeTensor w (1 : PowerSeries Low) ρ)) := hPsum ▸ hres
  have hVsum : Vf + Vt = -(2 • coframeTensor w (1 : PowerSeries Low) ρ) :=
    cleared_live_matrix_unique (markedCapRawEval w) he α
      (cleared_live_matrix_add (markedCapRawEval w) α hVf hVt) hres'
  have hT00 : coframeTensor w (1 : PowerSeries Low) ρ 0 (Fin.last w) = 1 := by
    simp [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow,
      PowerSeries.coeff_one, hρ0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have e2 : ((2 • coframeTensor w (1 : PowerSeries Low) ρ) 0 (Fin.last w) : Low) = 2 := by
    rw [Matrix.smul_apply, hT00]; simp
  have hcorner : Vf 0 (Fin.last w) + Vt 0 (Fin.last w) = -2 := by
    have := congrArg (fun A : Matrix Seat Seat Low => A 0 (Fin.last w)) hVsum
    simpa only [Matrix.add_apply, Matrix.neg_apply, e2] using this
  have hvf : Vf 0 (Fin.last w) = 0 ∨ Vf 0 (Fin.last w) = -1 :=
    dVf.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hvt : Vt 0 (Fin.last w) = 0 ∨ Vt 0 (Fin.last w) = -1 :=
    dVt.imp (fun h => by rw [h.1]; rfl) (fun h => h.1)
  have hocc : Vf 0 (Fin.last w) = -1 ∧ Vt 0 (Fin.last w) = -1 := by
    rcases hvf with a | a <;> rcases hvt with b | b
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (2 : Low) = 0) (by norm_num)
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : Low) = 0) one_ne_zero
    · exfalso; rw [a, b] at hcorner
      exact absurd (by linear_combination hcorner : (1 : Low) = 0) one_ne_zero
    · exact ⟨a, b⟩
  obtain ⟨-, -, rf, Ef, hEf, ⟨Pole_f⟩, hmf, htf⟩ := dVf.resolve_left (fun h => by
    have := hocc.1; rw [h.1] at this
    exact absurd (by simpa using this : (0 : Low) = -1) (by norm_num))
  obtain ⟨-, -, rt, Et, hEt, ⟨Pole_t⟩, hmt, htt⟩ := dVt.resolve_left (fun h => by
    have := hocc.2; rw [h.1] at this
    exact absurd (by simpa using this : (0 : Low) = -1) (by norm_num))
  have hsplit := tts_zero_pin_split hw hgf0 hgt0 Pole_f Pole_t ρ hρ0 hres'
  have hprodE : ∀ {r : ℕ} {E : BetaDiagram (r + 1)} {g : (PowerSeries Low)ˣ}
      {Q : Matrix Seat Seat PhysicalCoframeField} (P : ConnectedMarkedPole (w := w) E g α Q),
      noTailPanelMonic (connectedBetaProfile E P.normalized P.connected) =
        noTailTopEval w (X - C α) →
      PowerSeries.trunc (w + 1) (P.right * P.left) = PowerSeries.trunc (w + 1) ρ := by
    intro r E g Q P hmon
    have h := tts_head_product_identity hw P.connected P.normalized P.width hmon hZ hZw hmZ
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · simp only [PowerSeries.coeff_trunc, ite_eq_left hk]
      apply (algebraMap Low PhysicalCoframeField).injective
      rw [tts_incl_coeff_mul P (Nat.lt_succ_iff.mp hk), h k (Nat.lt_succ_iff.mp hk),
        hρk k (Nat.lt_succ_iff.mp hk)]
    · simp [PowerSeries.coeff_trunc, hk]
  have hmonf : noTailPanelMonic (connectedBetaProfile Ef Pole_f.normalized Pole_f.connected) =
      noTailPanelMonic (cellProfile Z).2 := (hmf Pole_f.normalized Pole_f.connected).trans hmZ
  have hmont : noTailPanelMonic (connectedBetaProfile Et Pole_t.normalized Pole_t.connected) =
      noTailPanelMonic (cellProfile Z).2 := (hmt Pole_t.normalized Pole_t.connected).trans hmZ
  have hrf : rf = (cellProfile Z).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective hmonf
  have hrt : rt = (cellProfile Z).1 :=
    ordinary_rank_eq_of_same_connected_monic _ _ completeIntoCohField
      ordinary_native_complete_eval_injective hmont
  have hgf := tts_head_right_eq_gauge Pole_f ρ
    (hprodE Pole_f (hmf Pole_f.normalized Pole_f.connected)) (hsplit.imp (·.1) (·.1))
  have hgt := tts_head_right_eq_gauge Pole_t ρ
    (hprodE Pole_t (hmt Pole_t.normalized Pole_t.connected)) (hsplit.imp (·.2) (·.2))
  have hcf := tts_creation_of_trunc (capH false) α Pole_f hgf
  have hct := tts_creation_of_trunc (capH true) α Pole_t hgt
  have hlf := tts_cap_card_le (capH false) α Pole_f.connected Pole_f.width hcf
  have hlt := tts_cap_card_le (capH true) α Pole_t.connected Pole_t.width hct
  have hcardf : (capH false).cols.card = rf + 1 := by omega
  have hcardt : (capH true).cols.card = rt + 1 := by omega
  obtain ⟨hrowsf, tf, htf', htfn, hcolsf⟩ := tts_cap_flags_of_creation (capH false) α
    Pole_f.connected Pole_f.width hcf hcardf
  obtain ⟨hrowst, tt, htt', httn, hcolst⟩ := tts_cap_flags_of_creation (capH true) α
    Pole_t.connected Pole_t.width hct hcardt
  intro σ
  cases σ
  · exact ⟨tf, htf', tts_window_flags_of_cap Pole_f.normalized Pole_f.width (capH false) _
      hEf hrowsf tf htfn hcolsf⟩
  · exact ⟨tt, htt', tts_window_flags_of_cap Pole_t.normalized Pole_t.width (capH true) _
      hEt hrowst tt httn hcolst⟩

end MateEnd

end SkewRestorationBash
