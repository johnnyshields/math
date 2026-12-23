/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.MinimalFibers.LeastPeriod
import SkewAreaInduction.SingleAnchorRestoration
import SkewRibbonPeriod.Empty.SeamWords
import SkewRibbonPeriod.Empty.ZeroRemainderHeights
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.OrdinaryStrideProjection
import SkewRestorationBash.SelfRotation

/-!
# The true cuts of an EMPTY ribbon-outer source and its mate

In `rs:empty-two-strides` the source pin diagonals are literal singleton diagonals.
The paired product transports their cuts to the actual specified mate, without finding
an inner or a chart on that mate first. The retained flags distinguish a vacant grid
from a genuine common unit, and provide the physical stride projection.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast CohField)
open SkewAreaInduction (profileBetaDiagram nativeCut_of_hwd_pred)

/-- The complete square cuts before every positive grid up to `M*p`, and immediately
past grids from zero to `(M-1)*p`. Thus the real initial and terminal cuts are included,
but there is no spurious mark at either true exterior flag. -/
def EmptyRibbonGridCuts (S : Diagram) (M p : ℕ) : Prop :=
  (∀ j, 0 < j → j ≤ M → HasPhysicalSquareCutBefore S (j * p)) ∧
    (∀ j, j < M → HasPhysicalSquareCutBefore S (j * p + 1))

private theorem ribbon_hwd_one {D : Diagram} (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : j < span D) : hwd D j = 1 := by
  have hs := (SkewRibbonPeriod.hasPHeights_ribbon hD hI).2.2.2.2 j (by simpa using hj)
  have hh := SkewRibbonPeriod.IsSingletonAt.height_eq hs.1
  rw [hwd_eq_height hD (k := (j : ℤ)) (by positivity) (by exact_mod_cast hj)]
  simpa using hh

private theorem empty_compose_pin_heights {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) {j : ℕ} (hj : j < span D) :
    hwd (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = 1 ∧
      hwd (ω.compose D) ((((j + 1) * ω.period.toNat : ℕ) : ℤ) - 1) = 1 := by
  have hs := hω.1.hwd_compose_private hp hD (j := (j : ℤ)) (by positivity) (by exact_mod_cast hj)
  have hjD := ribbon_hwd_one hD hI hj
  have hc := hω.1.period_toNat_cast
  have hfirst : ((j * ω.period.toNat : ℕ) : ℤ) = (j : ℤ) * ω.period := by
    push_cast
    rw [hc]
  have hlast : (((j + 1) * ω.period.toNat : ℕ) : ℤ) - 1 =
      (j : ℤ) * ω.period + ω.period - 1 := by
    push_cast
    rw [hc]
    ring
  exact ⟨by simpa only [hfirst, hω.width_zero, add_zero, hjD] using hs.1,
    by simpa only [hlast, hjD] using hs.2⟩

private theorem hwd_rotate_normalized {S : Diagram} (hS : IsConnectedSkew S)
    {k : ℤ} (hk : 0 ≤ k) (hkS : k < (span S : ℤ)) :
    hwd (rotate S) k = hwd S ((span S : ℤ) - 1 - k) := by
  rw [hwd_eq_height (isConnectedSkew_rotate hS) (k := k) hk
      (by simpa only [span_rotate] using hkS),
    SkewRibbonPeriod.height_rotate_at hS,
    hwd_eq_height hS (k := (span S : ℤ) - 1 - k) (by omega) (by omega)]

private theorem physical_cut_of_preceding_singleton {S : Diagram} (hS : IsConnectedSkew S)
    {L : ℕ} (hL : 0 < L) (hN : L ≤ span S) (hh : hwd S ((L : ℤ) - 1) = 1) :
    HasPhysicalSquareCutBefore S L :=
  nativeCut_of_hwd_pred hS hL hN hh

/-- Source cuts from the literal EMPTY compiler and the ribbon's pin heights. The reflected
read uses the other pin at the complementary grid, not a new chart or a guessed flag order. -/
theorem empty_ribbon_source_cuts {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) :
    EmptyRibbonGridCuts (ω.compose D) (span D) ω.period.toNat ∧
    EmptyRibbonGridCuts (rotate (ω.compose D)) (span D) ω.period.toNat := by
  let p := ω.period.toNat
  let M := span D
  let S := ω.compose D
  have hS : IsConnectedSkew S := hω.1.isConnectedSkew_compose hD
  have hN : span S = M * p := SkewRibbonPeriod.span_compose_empty hω hD
  have hp₀ : 0 < p := SkewRibbonPeriod.period_toNat_pos_of_empty hω
  have hpin (j : ℕ) (hj : j < M) := empty_compose_pin_heights hω hp hD hI hj
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro j hj hM
    apply physical_cut_of_preceding_singleton hS (Nat.mul_pos hj hp₀)
      (by rw [hN]; exact Nat.mul_le_mul_right p hM)
    have hj' : j - 1 < M := by omega
    simpa only [Nat.sub_add_cancel (show 1 ≤ j by omega)] using (hpin (j - 1) hj').2
  · intro j hj
    have hb := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hb
    apply physical_cut_of_preceding_singleton hS (L := j * p + 1) (by omega)
      (by rw [hN]; omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using (hpin j hj).1
  · intro j hj hM
    have hL : j * p ≤ span S := by rw [hN]; exact Nat.mul_le_mul_right p hM
    have hL₀ : 0 < j * p := Nat.mul_pos hj hp₀
    apply physical_cut_of_preceding_singleton (isConnectedSkew_rotate hS) hL₀
      (by simpa only [span_rotate] using hL)
    have hLz : (0 : ℤ) < (j * p : ℕ) := by exact_mod_cast hL₀
    have hNz : ((j * p : ℕ) : ℤ) ≤ span S := by exact_mod_cast hL
    rw [hwd_rotate_normalized hS (k := (((j * p : ℕ) : ℤ) - 1)) (by omega) (by omega)]
    have he : (span S : ℤ) - 1 - (((j * p : ℕ) : ℤ) - 1) = (((M - j) * p : ℕ) : ℤ) := by
      rw [hN, Nat.sub_mul]
      rw [Nat.cast_sub (Nat.mul_le_mul_right p hM)]
      ring
    rw [he]
    exact (hpin (M - j) (by omega)).1
  · intro j hj
    have hb := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hb
    have hL : j * p + 1 ≤ span S := by rw [hN]; omega
    apply physical_cut_of_preceding_singleton (isConnectedSkew_rotate hS) (by omega)
      (by simpa only [span_rotate] using hL)
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      hwd_rotate_normalized hS (k := ((j * p : ℕ) : ℤ)) (by positivity)
        (by exact_mod_cast (show j * p < span S by omega))]
    have hr : M - j - 1 + 1 = M - j := by omega
    have he : (span S : ℤ) - 1 - (((j * p : ℕ) : ℤ)) =
        ((((M - j - 1 + 1) * p : ℕ) : ℤ)) - 1 := by
      rw [hN, hr, Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right p hj.le)]
      ring
    rw [he]
    exact (hpin (M - j - 1) (by omega)).2

private theorem physical_cut_translate {S : Diagram} (hS : IsConnectedSkew S)
    (v : ℤ × ℤ) (L : ℕ) :
    HasPhysicalSquareCutBefore (translate v S) L ↔ HasPhysicalSquareCutBefore S L := by
  unfold HasPhysicalSquareCutBefore
  rw [cellProfile_translate hS v]

/-- The actual mate and its actual half-turn have all the indicated EMPTY square cuts.
The only chart used is the given source chart. -/
theorem empty_ribbon_mate_cuts {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (hω : χ.ω.IsLegalEmpty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) :
    let M := span χ.D
    let p := χ.ω.period.toNat
    span H = M * p ∧ EmptyRibbonGridCuts H M p ∧ EmptyRibbonGridCuts (rotate H) M p := by
  dsimp only
  obtain ⟨v, hF⟩ := hchart
  have hparent : IsConnectedSkew χ.parent := hω.1.isConnectedSkew_compose hχ.1
  have hFc : IsConnectedSkew F := by rw [hF]; exact isConnectedSkew_translate _ hparent
  have hpNat : 2 ≤ χ.ω.period.toNat := hχ.two_le_period
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hpNat
  have hN : span F = span χ.D * χ.ω.period.toNat := by
    rw [hF, span_translate]
    exact SkewRibbonPeriod.span_compose_empty hω hχ.1
  obtain ⟨c, c'⟩ := empty_ribbon_source_cuts hω hp hχ.1 hI
  have transcut (L : ℕ) (hl : L ≤ span F)
      (h : HasPhysicalSquareCutBefore χ.parent L)
      (hr : HasPhysicalSquareCutBefore (rotate χ.parent) L) :
      HasPhysicalSquareCutBefore H L ∧ HasPhysicalSquareCutBefore (rotate H) L := by
    have h₁ : HasPhysicalSquareCutBefore F L := by
      rw [hF]
      exact (physical_cut_translate hparent v L).mpr h
    have h₂ : HasPhysicalSquareCutBefore (rotate F) L := by
      rw [hF, rotate_translate_eq]
      exact (physical_cut_translate (isConnectedSkew_rotate hparent) _ L).mpr hr
    exact paired_physical_square_cut_of_whole hFc hH hwhole hl h₁ h₂
  have left (j : ℕ) (hj : 0 < j) (hM : j ≤ span χ.D) :=
    transcut (j * χ.ω.period.toNat) (by rw [hN]; exact Nat.mul_le_mul_right _ hM)
      (c.1 j hj hM) (c'.1 j hj hM)
  have right (j : ℕ) (hj : j < span χ.D) :
      HasPhysicalSquareCutBefore H (j * χ.ω.period.toNat + 1) ∧
        HasPhysicalSquareCutBefore (rotate H) (j * χ.ω.period.toNat + 1) := by
    have hb := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at hb
    exact transcut (j * χ.ω.period.toNat + 1) (by rw [hN]; omega) (c.2 j hj) (c'.2 j hj)
  exact ⟨(span_eq_of_cellSchur_eq hFc hH hwhole).symm.trans hN,
    ⟨fun j hj hM => (left j hj hM).1, fun j hj => (right j hj).1⟩,
    ⟨fun j hj hM => (left j hj hM).2, fun j hj => (right j hj).2⟩⟩

/-- At an interior grid the source inherits the paired ribbon bits, while the non-grid
positions are the actual original private words of its marked inner. -/
theorem empty_ribbon_source_seam_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    {j : ℕ} (hj : 0 < j) (hjD : j < span D) :
    wordA (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = wordA D j ∧
    wordB (ω.compose D) ((j * ω.period.toNat : ℕ) : ℤ) = wordA D j := by
  obtain ⟨ha, hb⟩ := SkewRibbonPeriod.word_compose_empty_join hω hD hj hjD
  have hw := SkewRibbonPeriod.words_eq_of_ribbon hD hI (k := (j : ℤ))
    (by exact_mod_cast Nat.one_le_of_lt hj) (by exact_mod_cast hjD)
  exact ⟨ha, hb.trans hw.symm⟩

/-- Off the grid the complete source flags literally repeat the inner's proper words. -/
theorem empty_ribbon_source_private_words {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalEmpty) (hD : IsConnectedSkew D)
    {k : ℕ} (hk : 0 < k) (hkN : k < span (ω.compose D)) (hn : k % ω.period.toNat ≠ 0) :
    wordA (ω.compose D) k = wordA ω.E (k % ω.period.toNat : ℕ) ∧
      wordB (ω.compose D) k = wordB ω.E (k % ω.period.toNat : ℕ) :=
  ⟨SkewRibbonPeriod.wordA_compose_empty_off hω hD hk hkN hn,
    SkewRibbonPeriod.wordB_compose_empty_off hω hD hk hkN hn⟩

/-- The two actual cuts force matching row and column membership at the singleton seam.
This does not choose between vacancy and a genuine unit. -/
theorem physical_singleton_flags_of_two_cuts (S : Diagram) (L : ℕ)
    (hleft : HasPhysicalSquareCutBefore S L) (hright : HasPhysicalSquareCutBefore S (L + 1)) :
    let B := profileBetaDiagram (cellProfile S).2
    L ∈ SkewCoframeRigidity.Coframe.rowSet B ↔ L ∈ SkewCoframeRigidity.Coframe.colSet B := by
  let B := profileBetaDiagram (cellProfile S).2
  change L ∈ SkewCoframeRigidity.Coframe.rowSet B ↔ L ∈ SkewCoframeRigidity.Coframe.colSet B
  have ha : HasSquareCutBefore (rowPos B) (colPos B) L := hleft
  have hb : HasSquareCutBefore (rowPos B) (colPos B) (L + 1) := hright
  constructor
  · intro hr
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
    have hlow := (row_col_from_cut_iff ha i).1 (by omega)
    have hhigh := (hb i).1 (by omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩
  · intro hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
    have hlow := (row_col_from_cut_iff ha i).2 (by omega)
    have hhigh := (hb i).2 (by omega)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩

private theorem physical_beta_span (S : Diagram) (hS : IsConnectedSkew S) :
    SkewCoframeRigidity.Coframe.span (profileBetaDiagram (cellProfile S).2) = span S := by
  obtain ⟨v, hv⟩ := hS.exists_translate_cells
  rw [SkewAreaInduction.profileBetaDiagram_span]
  exact ((congrArg span hv).trans (span_translate v)).symm

/-- The true proper flags exclude both normalized exterior positions. -/
theorem physical_exterior_flags_absent (S : Diagram) (hS : IsConnectedSkew S) :
    let B := profileBetaDiagram (cellProfile S).2
    ∀ i, 0 < rowPos B i ∧ 0 < colPos B i ∧ rowPos B i < span S ∧ colPos B i < span S := by
  intro B i
  have hN : SkewCoframeRigidity.Coframe.span B = span S := physical_beta_span S hS
  exact ⟨SkewCoframeRigidity.Coframe.rowPos_pos B i,
    SkewCoframeRigidity.Coframe.colPos_pos B i,
    hN ▸ SkewCoframeRigidity.Coframe.rowPos_lt_span B i,
    hN ▸ SkewCoframeRigidity.Coframe.colPos_lt_span B i⟩

/-- In a square singleton the actual row flag in the turned reading is exactly the
actual row flag at the complementary position in the original reading. -/
theorem physical_singleton_row_flag_rotate (S : Diagram) (hS : IsConnectedSkew S)
    {L : ℕ} (hL : L ≤ span S)
    (hleft : HasPhysicalSquareCutBefore S (span S - L))
    (hright : HasPhysicalSquareCutBefore S (span S - L + 1)) :
    L ∈ SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile (rotate S)).2) ↔
      span S - L ∈ SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile S).2) := by
  rw [cellProfile_rotate hS]
  change L ∈ SkewCoframeRigidity.Coframe.rowSet
    (profileBetaDiagram (cellProfile S).2.rotate) ↔ _
  have he :
      span S - L ∈ SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile S).2) ↔
      span S - L ∈ SkewCoframeRigidity.Coframe.colSet (profileBetaDiagram (cellProfile S).2) :=
    physical_singleton_flags_of_two_cuts S (span S - L) hleft hright
  rw [SkewAreaInduction.profileBetaDiagram_rotate, he]
  constructor
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
    have he := SkewCoframeRigidity.Coframe.rowPos_rotation_add
      (profileBetaDiagram (cellProfile S).2) i
    rw [physical_beta_span S hS, hi] at he
    omega
  · intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    refine Finset.mem_image.mpr ⟨i.rev, Finset.mem_univ _, ?_⟩
    have he := SkewCoframeRigidity.Coframe.rowPos_rotation_add
      (profileBetaDiagram (cellProfile S).2) i.rev
    rw [Fin.rev_rev, physical_beta_span S hS, hi] at he
    omega

section Stride

variable {n : ℕ}
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

private def NortheastZero (A : Mat) (L : ℕ) : Prop :=
  ∀ i j, i.val < L → L ≤ j.val → A i j = 0

private theorem northeastZero_mul {A B : Mat} {L : ℕ}
    (ha : NortheastZero A L) (hb : NortheastZero B L) : NortheastZero (A * B) L := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < L
  · rw [hb k j hk hj, mul_zero]
  · rw [ha i k hi (le_of_not_gt hk), zero_mul]

private theorem northeastZero_toeplitz (a : ℕ → CohField) (L : ℕ) :
    NortheastZero (Shields.toeplitzLower a (n + 1)) L := by
  intro i j hi hj
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

private theorem proper_embedding_positions (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let P := (cellProfile S).2
    let B := profileBetaDiagram P
    (∀ i, (wholeProperRows P hN i).val = rowPos B i) ∧
      ∀ i, (wholeProperCols P hN i).val = colPos B i := by
  intro P B
  constructor
  · intro i
    have h := rowPos_cast B i
    change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_row_int P hN i).trans h.symm
  · intro i
    have h := colPos_cast B i
    change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at h
    rw [P.zeta_last, sub_zero] at h
    exact_mod_cast (whole_proper_col_int P hN i).trans h.symm

private theorem proper_inverse_cross_cut (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {L : ℕ}
    (hc : HasPhysicalSquareCutBefore S L)
    (i j : Fin (cellProfile S).1)
    (hi : (wholeProperCols (cellProfile S).2 hN i).val < L)
    (hj : L ≤ (wholeProperRows (cellProfile S).2 hN j).val) :
    wholeProperInverse (cellProfile S).2 i j = 0 := by
  let P := (cellProfile S).2
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let R := fun i => (rows i).val
  let C := fun i => (cols i).val
  let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
  let A := cutRawMatrix raw R C
  have hA : A = (physicalRawMatrix (n + 1)).submatrix rows cols := by
    ext i j
    exact (physical_raw_matrix_apply (rows i) (cols j)).symm
  have hInv := (whole_proper_inverse_laws P hN).2
  change wholeProperInverse P * (physicalRawMatrix (n + 1)).submatrix rows cols = 1 at hInv
  rw [← hA] at hInv
  have hB : A⁻¹ = wholeProperInverse P := Matrix.inv_eq_left_inv hInv
  have hunit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hInv)
  have hcut : HasSquareCutBefore R C L := by
    intro i
    obtain ⟨hr, hcols⟩ := proper_embedding_positions S hN
    change (rows i).val < L ↔ (cols i).val < L
    rw [hr i, hcols i]
    exact hc i
  have hsplit := full_inverse_reindexed_at_cut raw
    (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h) R C L hcut hunit
  let i₀ : BeforeCut R L := ⟨i, (hcut i).mpr hi⟩
  let j₀ : FromCut R L := ⟨j, not_lt.mpr hj⟩
  have hz := congrFun (congrFun hsplit (Sum.inl i₀)) (Sum.inr j₀)
  change A⁻¹ i j = 0 at hz
  rwa [hB] at hz

private theorem embedded_cut_zero {r : ℕ} (rows cols : Fin r ↪ Fin (n + 1))
    (B : Matrix (Fin r) (Fin r) CohField) (L : ℕ)
    (hb : ∀ i j, (cols i).val < L → L ≤ (rows j).val → B i j = 0) :
    NortheastZero (embeddedNegativeInverse rows cols B) L := by
  intro x y hx hy
  change (-(((1 : Mat).submatrix cols id).transpose * B *
    (1 : Mat).submatrix rows id)) x y = 0
  rw [Matrix.neg_apply, Matrix.transpose_submatrix, Matrix.transpose_one, Matrix.mul_assoc]
  suffices hz : (((1 : Mat).submatrix id cols) * (B * (1 : Mat).submatrix rows id)) x y = 0 by
    rw [hz, neg_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : x = cols i
  · suffices hs : (B * (1 : Mat).submatrix rows id) i y = 0 by rw [hs, mul_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : rows j = y
    · rw [hb i j (by rwa [← hi]) (by rwa [hj]), zero_mul]
    · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hj, mul_zero]
  · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_ne hi, zero_mul]

/-- The actual own normalized inverse of the complete original proper matrix. No flag
or inverse is prescribed on a reference chart for this definition. -/
noncomputable def emptyRibbonPhysicalQ (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) : Mat :=
  let P := (cellProfile S).2
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  let W := embeddedNegativeInverse rows cols B
  let g := creationColumn W (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  normalizedInverse (toeplitzGaugeUnit (n + 1) (a := columnCoefficients g)
    (embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN))) W

private theorem empty_q_zero_across_cut (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) {L : ℕ}
    (hcut : HasPhysicalSquareCutBefore S L) :
    NortheastZero (emptyRibbonPhysicalQ S hN) L := by
  let P := (cellProfile S).2
  let W := embeddedNegativeInverse (wholeProperRows P hN) (wholeProperCols P hN)
    (wholeProperInverse P)
  let g := creationColumn W (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  have hW : NortheastZero W L := embedded_cut_zero _ _ _ L
    (fun i j hi hj => proper_inverse_cross_cut S hN hcut i j hi hj)
  change NortheastZero
    (Shields.toeplitzLower (Shields.recipCoeff (columnCoefficients g)) (n + 1) * W *
      Shields.toeplitzLower (columnCoefficients g) (n + 1)) L
  exact northeastZero_mul (northeastZero_mul (northeastZero_toeplitz _ _) hW)
    (northeastZero_toeplitz _ _)

/-- Physical projection `eq:empty-two-strides-ET3` in one actual direction. This works
for the source, mate, and their two actual turns, with the already earned grid cuts.
The derivative is in the single positive raw `h_(t*p+q)`, also when `q = 0`. -/
theorem empty_ribbon_projected_stride {S : Diagram} {M p j t q : ℕ}
    (hsize : M * p = n + 1) (hp : 2 ≤ p)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hc : EmptyRibbonGridCuts S M p)
    (ht : 0 < t) (hj : j + t < M) (hq : q < p - 1) :
    let hdriver : t * p + q < n + 1 := by
      have hb := Nat.mul_le_mul_right p (show t + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul, hsize] at hb
      omega
    let hleft : (j * p + 1) + (p - 1) ≤ n + 1 := by
      have hb := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul, hsize] at hb
      omega
    let hright : (j * p + 1) + t * p + (p - 1) ≤ n + 1 := by
      have hb := Nat.mul_le_mul_right p (show j + t + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul, Nat.add_mul, hsize] at hb
      omega
    let Q := emptyRibbonPhysicalQ S hN
    let u : Fin (n + 1) := ⟨t * p + q, hdriver⟩
    let W := Shields.toeplitzLower
      (fun r => columnCoefficients (Q *ᵥ Pi.single u 1) (t * p + r)) (p - 1)
    (matrixDerivative (rawLetterDerivation (t * p + q)) Q).submatrix
        (strideWindow hright) (strideWindow hleft) =
      pathEdge (ordinaryStrideShift CohField (p - 1) q) W
        (Q.submatrix (strideWindow hleft) (strideWindow hleft))
        (Q.submatrix (strideWindow hright) (strideWindow hright)) := by
  intro hdriver hleft hright Q u W
  let P := (cellProfile S).2
  have hd : 0 < u.val := by
    have hm : 0 < t * p := Nat.mul_pos ht (by omega)
    change 0 < t * p + q
    omega
  have hleftCut : NortheastZero Q (j * p + 1) :=
    empty_q_zero_across_cut S hN (hc.2 j (by omega))
  have hrightCut : NortheastZero Q ((j + t + 1) * p) :=
    empty_q_zero_across_cut S hN (hc.1 (j + t + 1) (by omega) (by omega))
  have hdriverCut : NortheastZero Q (t * p) :=
    empty_q_zero_across_cut S hN (hc.1 t ht (by omega))
  have hrightGrid : (j + t + 1) * p = (j * p + 1) + t * p + (p - 1) := by
    rw [Nat.add_mul, one_mul, Nat.add_mul]
    omega
  apply ordinary_stride_project_embedded_derivative
    (wholeProperRows P hN) (wholeProperCols P hN) (wholeProperInverse P)
    (whole_proper_cols_ne_zero P hN) u hd (whole_proper_inverse_laws P hN).1
    (whole_proper_inverse_laws P hN).2 q hleft hright rfl
  · intro k i hk
    apply hleftCut k (strideWindow hleft i) hk
    change j * p + 1 ≤ j * p + 1 + i.val
    omega
  · intro i k hk
    apply hrightCut (strideWindow hright i) k ?_ (by rwa [hrightGrid])
    change (j * p + 1) + t * p + i.val < (j + t + 1) * p
    rw [hrightGrid]
    have := i.isLt
    omega
  · intro k hk
    apply hdriverCut k u hk
    change t * p ≤ t * p + q
    omega

private theorem unit_diagonal_of_cut {P : Mat} (a : ℕ → CohField) (ha : a 0 = 1)
    (x : Fin (n + 1)) (hleft : NortheastZero P x.val)
    (hright : NortheastZero P (x.val + 1)) :
    normalizedInverse (toeplitzGaugeUnit (n + 1) ha) P x x = P x x := by
  let G : Mat := Shields.toeplitzLower a (n + 1)
  let B : Mat := Shields.toeplitzLower (Shields.recipCoeff a) (n + 1)
  have hPG : NortheastZero (P * G) x.val := northeastZero_mul hleft (northeastZero_toeplitz _ _)
  have hrightDiag : (P * G) x x = P x x := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [G, ha]
    · intro y _ hy
      by_cases ht : y.val < x.val
      · have hz := northeastZero_toeplitz a x.val y x ht le_rfl
        change G y x = 0 at hz
        rw [hz, mul_zero]
      · have ht' : x.val + 1 ≤ y.val := by
          have hne : y.val ≠ x.val := fun h => hy (Fin.ext h)
          omega
        rw [hright x y (by omega) ht', zero_mul]
    · simp
  change (B * P * G) x x = P x x
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [B, hrightDiag]
  · intro y _ hy
    by_cases ht : y.val < x.val
    · rw [hPG y x ht le_rfl, mul_zero]
    · have ht' : x.val + 1 ≤ y.val := by
        have hne : y.val ≠ x.val := fun h => hy (Fin.ext h)
        omega
      have hz := northeastZero_toeplitz (Shields.recipCoeff a) (x.val + 1)
        x y (by omega) ht'
      change B x y = 0 at hz
      rw [hz, zero_mul]
  · simp

private theorem embedded_entry_at_grid {r : ℕ} (rows cols : Fin r ↪ Fin (n + 1))
    (B : Matrix (Fin r) (Fin r) CohField) (i j : Fin r) :
    embeddedNegativeInverse rows cols B (cols i) (rows j) = -B i j := by
  classical
  change (-(((1 : Mat).submatrix cols id).transpose * B *
    (1 : Mat).submatrix rows id)) (cols i) (rows j) = _
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · change -((1 : Mat) (cols i) (cols i) * B i j * (1 : Mat) (rows j) (rows j)) = -B i j
      simp only [Matrix.one_apply_eq, one_mul, mul_one]
    · intro k _ hk
      have hn : cols k ≠ cols i := fun h => hk (cols.injective h)
      simp [hn]
    · simp
  · intro k _ hk
    have hn : rows k ≠ rows j := fun h => hk (rows.injective h)
    simp [hn]
  · simp

private theorem actual_grid_row_iff_col (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (x : Fin (n + 1))
    (hleft : HasPhysicalSquareCutBefore S x.val)
    (hright : HasPhysicalSquareCutBefore S (x.val + 1)) :
    ∀ i, wholeProperRows (cellProfile S).2 hN i = x ↔
      wholeProperCols (cellProfile S).2 hN i = x := by
  obtain ⟨hr, hc⟩ := proper_embedding_positions S hN
  intro i
  have hl := hleft i
  have hh := hright i
  have hri := hr i
  have hci := hc i
  constructor
  · intro he
    apply Fin.ext
    have h := congrArg Fin.val he
    omega
  · intro he
    apply Fin.ext
    have h := congrArg Fin.val he
    omega

/-- The singleton diagonal is the negative inverse of its actual unit, or zero for
vacancy. No choice of seam bit is assumed and no ambient zero is inverted. -/
theorem empty_ribbon_grid_diagonal (S : Diagram)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (x : Fin (n + 1))
    (hleft : HasPhysicalSquareCutBefore S x.val)
    (hright : HasPhysicalSquareCutBefore S (x.val + 1)) :
    emptyRibbonPhysicalQ S hN x x =
      -(if ∃ i, wholeProperRows (cellProfile S).2 hN i = x then 1 else 0 : CohField) := by
  classical
  let P := (cellProfile S).2
  let rows := wholeProperRows P hN
  let cols := wholeProperCols P hN
  let B := wholeProperInverse P
  let W := embeddedNegativeInverse rows cols B
  let g := creationColumn W (physicalRawMatrix (n + 1)) (Pi.single 0 1)
  have hnecut {L : ℕ} (hc : HasPhysicalSquareCutBefore S L) : NortheastZero W L :=
    embedded_cut_zero _ _ _ L (fun i j hi hj => proper_inverse_cross_cut S hN hc i j hi hj)
  have hdiag : emptyRibbonPhysicalQ S hN x x = W x x :=
    unit_diagonal_of_cut (columnCoefficients g)
      (embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hN))
      x (hnecut hleft) (hnecut hright)
  rw [hdiag]
  change W x x = -(if ∃ i, rows i = x then 1 else 0 : CohField)
  by_cases hex : ∃ i, rows i = x
  · obtain ⟨i, hi⟩ := hex
    rw [ite_eq_left ⟨i, hi⟩]
    have hci : cols i = x := (actual_grid_row_iff_col S hN x hleft hright i).mp hi
    have hb : B i i = 1 := by
      let A := (physicalRawMatrix (n + 1)).submatrix rows cols
      have hI : B * A = 1 := (whole_proper_inverse_laws P hN).2
      have hv := congrFun (congrFun hI i) i
      rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at hv
      · have hA : A i i = 1 := by
          change physicalRawMatrix (n + 1) (rows i) (cols i) = 1
          rw [hi, hci]
          simp [physicalRawMatrix, physicalLetters, Shields.toeplitzLower_apply]
        rwa [hA, mul_one] at hv
      · intro j _ hj
        have hneq : (rows j).val ≠ x.val := by
          intro he
          exact hj (rows.injective ((Fin.ext he).trans hi.symm))
        by_cases ht : x.val < (rows j).val
        · have hz : B i j = 0 := proper_inverse_cross_cut S hN hright i j
            (by change (cols i).val < x.val + 1; rw [hci]; omega)
            (by change x.val + 1 ≤ (rows j).val; omega)
          rw [hz, zero_mul]
        · have hr : (rows j).val < x.val := by omega
          have hz : A j i = 0 := by
            change physicalRawMatrix (n + 1) (rows j) (cols i) = 0
            rw [hci, physical_raw_matrix_apply]
            exact SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters (by omega)
          rw [hz, mul_zero]
      · simp
    calc
      W x x = W (cols i) (rows i) := by rw [hi, hci]
      _ = -B i i := embedded_entry_at_grid rows cols B i i
      _ = -1 := by rw [hb]
  · rw [ite_eq_right hex, neg_zero]
    change (-(((1 : Mat).submatrix cols id).transpose * B *
      (1 : Mat).submatrix rows id)) x x = 0
    rw [Matrix.neg_apply]
    suffices hh : (((1 : Mat).submatrix cols id).transpose * B *
      (1 : Mat).submatrix rows id) x x = 0 by rw [hh, neg_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : ((1 : Mat).submatrix rows id) i x = 0 :=
      Matrix.one_apply_ne (fun hi => hex ⟨i, hi⟩)
    rw [hz, mul_zero]

/-- The first coefficient of the actual `ET3` connection is zero at a positive residue.
At residual index zero it reads minus the actual seam unit bit, with vacancy as zero. -/
theorem empty_ribbon_driver_constant {S : Diagram} {M p t q : ℕ}
    (_hp : 2 ≤ p) (hc : EmptyRibbonGridCuts S M p)
    (hN : (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ht : 0 < t) (htM : t < M) (u : Fin (n + 1)) (hu : u.val = t * p + q) :
    columnCoefficients (emptyRibbonPhysicalQ S hN *ᵥ Pi.single u 1) (t * p) =
      if q = 0 then
        -(if ∃ i, (wholeProperRows (cellProfile S).2 hN i).val = t * p then 1 else 0 : CohField)
      else 0 := by
  have hL : t * p < n + 1 := by have := u.isLt; omega
  let x : Fin (n + 1) := ⟨t * p, hL⟩
  rw [ordinary_stride_driver_constant _ u hL]
  by_cases hq : q = 0
  · have he : x = u := Fin.ext (by change t * p = u.val; omega)
    have hd := empty_ribbon_grid_diagonal S hN x (hc.1 t ht htM.le) (hc.2 t htM)
    have hex : (∃ i, wholeProperRows (cellProfile S).2 hN i = x) ↔
        (∃ i, (wholeProperRows (cellProfile S).2 hN i).val = t * p) := by
      constructor
      · rintro ⟨i, h⟩
        exact ⟨i, congrArg Fin.val h⟩
      · rintro ⟨i, h⟩
        exact ⟨i, Fin.ext h⟩
    change emptyRibbonPhysicalQ S hN x u = _
    rw [← he, hd, ite_eq_left hq]
    simp only [hex]
  · rw [ite_eq_right hq]
    exact empty_q_zero_across_cut S hN (hc.2 t htM) x u
      (by change t * p < t * p + 1; omega) (by omega)

end Stride

end SkewRestorationBash
