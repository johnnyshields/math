/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/CommonCut.lean (dependency closure of the cell admission)
import Mathlib.Tactic.FieldSimp
import SkewCoframeRigidity.FixedCap.Deriv
import SkewAreaInduction.HalfBand
import SkewCoframeRigidity.Stationary.UnitCase.HatCoframe

/-!
# Physical readout at a common square cut

The two sides of a cut use the actual matched proper flags. The complete inverse retains its
lower crossing. Its creation solve below the cut is the solve on the complete earlier square.
The product observation comes from the two original whole functions, not
from whole equality of diagrams formed by restricting to the cut.
-/

open scoped Matrix Polynomial

namespace SkewRestorationClock

open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (colPos rowPos letterOf properMatrixOf topVecOf coframeVecOf
  rowPos_sub_colPos)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters physicalCoframe
  cellPhysicalCoframe profileBetaDiagram profileBetaDiagram_connected)

/-- The ordered row and column lists split at the same index: both flags in each matched
position are strictly before `L`, or neither is. -/
def HasSquareCutBefore {ι : Type*} (row col : ι → ℕ) (L : ℕ) : Prop :=
  ∀ i, row i < L ↔ col i < L

/-- The actual retained positions to the left of the square cut. -/
abbrev BeforeCut {ι : Type*} (row : ι → ℕ) (L : ℕ) := {i : ι // row i < L}

/-- The other retained positions, including any genuine flag at `L`. -/
abbrev FromCut {ι : Type*} (row : ι → ℕ) (L : ℕ) := {i : ι // ¬ row i < L}

/-- A matched row and column at the boundary both belong to the later square. In particular
merely starting a new component at the boundary does not violate the cut. -/
theorem row_col_from_cut_iff {ι : Type*} {row col : ι → ℕ} {L : ℕ}
    (hcut : HasSquareCutBefore row col L) (i : ι) : L ≤ row i ↔ L ≤ col i := by
  simpa only [not_lt] using not_congr (hcut i)

/-- Split all the matched positions, without suppressing units or padded zeros. -/
def cutFlagEquiv {ι : Type*} (row : ι → ℕ) (L : ℕ) :
    BeforeCut row L ⊕ FromCut row L ≃ ι := Equiv.sumCompl (fun i => row i < L)

section CompleteInverse

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The physical square on its separate, ordered row and column labels. -/
def cutRawMatrix (raw : ℤ → K) (row col : ι → ℕ) : Matrix ι ι K :=
  fun i j => raw ((row i : ℤ) - col j)

omit [Fintype ι] [DecidableEq ι] in
private theorem raw_matrix_reindexed_at_cut (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L) :
    let A := cutRawMatrix raw row col
    let e := cutFlagEquiv row L
    A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp (fun i => row i < L)) 0
      (A.toBlock (fun i => ¬ row i < L) (fun i => row i < L))
      (A.toSquareBlockProp (fun i => ¬ row i < L)) := by
  dsimp only
  ext (i | i) (j | j)
  · rfl
  · have hj : L ≤ col j.val := (row_col_from_cut_iff hcut j.val).mp (not_lt.mp j.property)
    change raw ((row i.val : ℤ) - col j.val) = 0
    exact hneg _ (by have hi := i.property; omega)
  · rfl
  · rfl

/-- At a real square flag cut the full inverse has the two actual diagonal inverses, a zero
upper block, and the full lower crossing `-D⁻¹ C A⁻¹`. The diagonal inverses are invertible
because the complete retained matrix is; they need not be supplied separately. -/
theorem full_inverse_reindexed_at_cut (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col)) :
    let A := cutRawMatrix raw row col
    let e := cutFlagEquiv row L
    let A₀ := A.toSquareBlockProp (fun i => row i < L)
    let A₁ := A.toSquareBlockProp (fun i => ¬ row i < L)
    let C := A.toBlock (fun i => ¬ row i < L) (fun i => row i < L)
    A⁻¹.submatrix e e = Matrix.fromBlocks A₀⁻¹ 0 (-(A₁⁻¹ * C * A₀⁻¹)) A₁⁻¹ := by
  intro A e A₀ A₁ C
  have hs : A.submatrix e e = Matrix.fromBlocks A₀ 0 C A₁ :=
    raw_matrix_reindexed_at_cut raw hneg row col L hcut
  have hu : IsUnit (A.submatrix e e) := (Matrix.isUnit_submatrix_equiv e e).mpr hA
  rw [hs] at hu
  have hd := Matrix.isUnit_fromBlocks_zero₁₂.mp hu
  rw [← Matrix.inv_submatrix_equiv, hs]
  exact Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A₀ C A₁ ⟨fun _ => hd.2, fun _ => hd.1⟩

/-- The full inverse's solve on an early output uses exactly the earlier square and the
original incoming entries there; the later entries of the incoming vector do not enter. -/
theorem inverse_mulVec_before_cut (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col))
    (b : ι → K) (i : BeforeCut row L) :
    let A := cutRawMatrix raw row col
    let A₀ := A.toSquareBlockProp (fun i => row i < L)
    (A⁻¹ *ᵥ b) i.val = (A₀⁻¹ *ᵥ (b ∘ Subtype.val)) i := by
  intro A A₀
  let A₁ := A.toSquareBlockProp (fun i => ¬ row i < L)
  let C := A.toBlock (fun i => ¬ row i < L) (fun i => row i < L)
  let e := cutFlagEquiv row L
  let B := Matrix.fromBlocks A₀⁻¹ 0 (-(A₁⁻¹ * C * A₀⁻¹)) A₁⁻¹
  have hinv : A⁻¹.submatrix e e = B :=
    full_inverse_reindexed_at_cut raw hneg row col L hcut hA
  calc
    (A⁻¹ *ᵥ b) i.val = ∑ j, A⁻¹ i.val j * b j := rfl
    _ = ∑ j : BeforeCut row L ⊕ FromCut row L, B (Sum.inl i) j * b (e j) := by
      rw [← e.sum_comp (fun j => A⁻¹ i.val j * b j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun z : K => z * b (e j))
        (congrFun (congrFun hinv (Sum.inl i)) j)
    _ = (A₀⁻¹ *ᵥ (b ∘ Subtype.val)) i := by
      rw [Fintype.sum_sum_type]
      simp [B, e, cutFlagEquiv, Matrix.mulVec, dotProduct]

end CompleteInverse

section PhysicalCoframes

local notation "K" => PhysicalCoframeField

/-- The actual initial coframe of the earlier square, with its original absolute column
labels and the same physical incoming column from zero. -/
noncomputable def coframeBeforeCut {r : ℕ} (D : BetaDiagram (r + 1)) (L : ℕ) : K[X] :=
  let A₀ := (properMatrixOf physicalCoframeLetters D).toSquareBlockProp (fun i => rowPos D i < L)
  let b := topVecOf physicalCoframeLetters D ∘ Subtype.val
  1 + ∑ j : BeforeCut (rowPos D) L,
    Polynomial.C (-(A₀⁻¹ *ᵥ b) j) * Polynomial.X ^ colPos D j.val

private theorem physical_proper_matrix_isUnit {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) : IsUnit (properMatrixOf physicalCoframeLetters D) := by
  have hm : SkewAreaInduction.physicalEmbed.mapMatrix
      (properMatrixOf physicalCoframeLetters D) =
      properMatrixOf SkewCoframeRigidity.UnitCase.normLetters D := by
    rw [← SkewCoframeRigidity.Coframe.properMatrixOf_map]
    exact congrArg (fun h => properMatrixOf h D)
      (funext SkewAreaInduction.physicalEmbed_letter)
  have hd : (properMatrixOf physicalCoframeLetters D).det ≠ 0 := by
    intro hz
    have he := congrArg Matrix.det hm
    rw [← RingHom.map_det, hz, map_zero] at he
    exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero hD he.symm
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hd.isUnit

private theorem physical_before_cut_solution {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {L : ℕ} (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (i : BeforeCut (rowPos D) L) :
    let A₀ := (properMatrixOf physicalCoframeLetters D).toSquareBlockProp (fun i => rowPos D i < L)
    ((properMatrixOf physicalCoframeLetters D)⁻¹ *ᵥ topVecOf physicalCoframeLetters D) i.val =
      (A₀⁻¹ *ᵥ (topVecOf physicalCoframeLetters D ∘ Subtype.val)) i := by
  let raw := letterOf physicalCoframeLetters
  have he : cutRawMatrix raw (rowPos D) (colPos D) = properMatrixOf physicalCoframeLetters D := by
    ext i j
    change raw ((rowPos D i : ℤ) - colPos D j) =
      raw (D.row i.succ - D.col j.castSucc)
    rw [rowPos_sub_colPos]
  have hneg : ∀ s < 0, raw s = 0 := fun s hs =>
    SkewCoframeRigidity.Coframe.letterOf_of_neg _ hs
  have hu : IsUnit (cutRawMatrix raw (rowPos D) (colPos D)) := by
    rw [he]
    exact physical_proper_matrix_isUnit hD
  simpa only [he] using
    (inverse_mulVec_before_cut raw hneg (rowPos D) (colPos D) L hcut hu
      (topVecOf physicalCoframeLetters D) i)

/-- The actual physical coframe and the complete earlier-square coframe have the same
coefficients strictly below the cut. No comparison of whole functions is needed. -/
theorem physical_coframe_coeff_eq_before_cut {r : ℕ} {D : BetaDiagram (r + 1)}
    (hD : D.Connected) {L k : ℕ} (hcut : HasSquareCutBefore (rowPos D) (colPos D) L)
    (hk : k < L) :
    (physicalCoframe D).coeff k = (coframeBeforeCut D L).coeff k := by
  classical
  unfold physicalCoframe SkewCoframeRigidity.Coframe.coframeOf coframeBeforeCut
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  congr 1
  simp only [Polynomial.finsetSum_coeff]
  let f (j : Fin r) := (Polynomial.C (coframeVecOf physicalCoframeLetters D j) *
    Polynomial.X ^ colPos D j).coeff k
  calc
    (∑ j : Fin r, f j) =
        ∑ j ∈ (Finset.univ : Finset (Fin r)).filter (fun j => rowPos D j < L), f j := by
      symm
      apply Finset.sum_filter_of_ne
      intro j _ hj
      by_contra hnot
      have hcol : L ≤ colPos D j :=
        (row_col_from_cut_iff hcut j).mp (not_lt.mp hnot)
      apply hj
      simp [f, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        show k ≠ colPos D j by omega]
    _ = ∑ j : BeforeCut (rowPos D) L, f j.val :=
      Finset.sum_subtype ((Finset.univ : Finset (Fin r)).filter (fun j => rowPos D j < L))
        (fun j => by simp) f
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      rw [SkewCoframeRigidity.Coframe.coframeVecOf, Pi.neg_apply,
        physical_before_cut_solution hD hcut j]

private theorem product_coeff_eq_of_prefix {f g f' g' : K[X]} {L k : ℕ}
    (hf : ∀ j < L, f.coeff j = f'.coeff j) (hg : ∀ j < L, g.coeff j = g'.coeff j)
    (hk : k < L) : (f * g).coeff k = (f' * g').coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [hf _ (by omega), hg _ (by omega)]

/-- The original whole equality supplies the paired product receipt
below the cutoff. It is a receipt for the complete originals, not a whole equality
between restriction diagrams. -/
theorem original_paired_coframe_product_before_cut {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {L : ℕ} (hL : L ≤ SkewGluing.span F) :
    ∀ k < L,
      (cellPhysicalCoframe (SkewGluing.rotate H) * cellPhysicalCoframe H).coeff k =
      (cellPhysicalCoframe (SkewGluing.rotate F) * cellPhysicalCoframe F).coeff k :=
  fun _ hk => (SkewAreaInduction.cell_coframe_product_band_of_cellSchur_eq
    hF hH hwhole (hk.trans_le hL)).symm

/-- Once the four physical cuts have actually been earned, the entire paired equality below
`L` can be read using only their four earlier squares. No later flag is removed from its board
and no whole function is assigned to an earlier square. -/
theorem paired_coframe_product_restrict_at_cut {r₁ r₂ r₃ r₄ : ℕ}
    {F₁ : BetaDiagram (r₁ + 1)} {F₂ : BetaDiagram (r₂ + 1)}
    {H₁ : BetaDiagram (r₃ + 1)} {H₂ : BetaDiagram (r₄ + 1)} {L : ℕ}
    (hF₁ : F₁.Connected) (hF₂ : F₂.Connected) (hH₁ : H₁.Connected) (hH₂ : H₂.Connected)
    (cF₁ : HasSquareCutBefore (rowPos F₁) (colPos F₁) L)
    (cF₂ : HasSquareCutBefore (rowPos F₂) (colPos F₂) L)
    (cH₁ : HasSquareCutBefore (rowPos H₁) (colPos H₁) L)
    (cH₂ : HasSquareCutBefore (rowPos H₂) (colPos H₂) L)
    (hprod : ∀ k < L, (physicalCoframe H₁ * physicalCoframe H₂).coeff k =
      (physicalCoframe F₁ * physicalCoframe F₂).coeff k) :
    ∀ k < L, (coframeBeforeCut H₁ L * coframeBeforeCut H₂ L).coeff k =
      (coframeBeforeCut F₁ L * coframeBeforeCut F₂ L).coeff k := by
  intro k hk
  have hH := product_coeff_eq_of_prefix (fun _ hj => physical_coframe_coeff_eq_before_cut hH₁ cH₁ hj)
    (fun _ hj => physical_coframe_coeff_eq_before_cut hH₂ cH₂ hj) hk
  have hF := product_coeff_eq_of_prefix (fun _ hj => physical_coframe_coeff_eq_before_cut hF₁ cF₁ hj)
    (fun _ hj => physical_coframe_coeff_eq_before_cut hF₂ cF₂ hj) hk
  exact hH.symm.trans ((hprod k hk).trans hF)

/-- The square-cut condition on the actual translation-normalized proper flags of a diagram. -/
def HasPhysicalSquareCutBefore (D : SkewGluing.Diagram) (L : ℕ) : Prop :=
  let B := profileBetaDiagram (SkewGluing.cellProfile D).2
  HasSquareCutBefore (rowPos B) (colPos B) L

/-- The earlier square of the original diagram in its normalized content frame. -/
noncomputable def cellCoframeBeforeCut (D : SkewGluing.Diagram) (L : ℕ) : K[X] :=
  coframeBeforeCut (profileBetaDiagram (SkewGluing.cellProfile D).2) L

/-- The full original whole produces the paired restriction on the four actually cut
earlier squares. The four geometric cuts are independent of this restriction step. -/
theorem paired_cell_coframe_product_restrict_of_whole {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {L : ℕ} (hL : L ≤ SkewGluing.span F)
    (cF : HasPhysicalSquareCutBefore F L) (cF' : HasPhysicalSquareCutBefore (SkewGluing.rotate F) L)
    (cH : HasPhysicalSquareCutBefore H L) (cH' : HasPhysicalSquareCutBefore (SkewGluing.rotate H) L) :
    ∀ k < L,
      (cellCoframeBeforeCut (SkewGluing.rotate H) L * cellCoframeBeforeCut H L).coeff k =
      (cellCoframeBeforeCut (SkewGluing.rotate F) L * cellCoframeBeforeCut F L).coeff k :=
  paired_coframe_product_restrict_at_cut (profileBetaDiagram_connected _)
    (profileBetaDiagram_connected _) (profileBetaDiagram_connected _) (profileBetaDiagram_connected _)
    cF' cF cH' cH (original_paired_coframe_product_before_cut hF hH hwhole hL)

end PhysicalCoframes

section TopResponse

open SkewCoframeRigidity.Coframe (CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterDeriv letterDeriv_mul letterDeriv_apply_letter)

/-- The original paired product can be used in the derivative field by the faithful physical
embedding. In particular the zeroth letter in these mapped coframes remains one. -/
theorem original_paired_product_in_derivative_field {F H : SkewGluing.Diagram}
    (hF : SkewGluing.IsConnectedSkew F) (hH : SkewGluing.IsConnectedSkew H)
    (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {L : ℕ} (hL : L ≤ SkewGluing.span F) :
    let e := SkewAreaInduction.physicalEmbed
    ∀ k < L,
      ((cellPhysicalCoframe (SkewGluing.rotate H)).map e *
        (cellPhysicalCoframe H).map e).coeff k =
      ((cellPhysicalCoframe (SkewGluing.rotate F)).map e *
        (cellPhysicalCoframe F).map e).coeff k := by
  intro e k hk
  rw [← Polynomial.map_mul, ← Polynomial.map_mul, Polynomial.coeff_map, Polynomial.coeff_map,
    original_paired_coframe_product_before_cut hF hH hwhole hL k hk]

/-- A reading contributes either nothing at the selected far raw, or the negative inverse
of the monic whole of an actual maximal crossing component. Its lower part fixes the
component's own fresh top letter. -/
def IsMonicCutResponse (v : ℕ) (s : CohField) : Prop :=
  s = 0 ∨ ∃ a : CohField, letterDeriv v a = 0 ∧ cohLetters v + a ≠ 0 ∧
    s = -(cohLetters v + a)⁻¹

private theorem add_ne_zero_of_monic_cut_responses {v : ℕ} {a b : CohField}
    (ha : IsMonicCutResponse v a) (hb : IsMonicCutResponse v b) (hne : a ≠ 0 ∨ b ≠ 0) :
    a + b ≠ 0 := by
  rcases ha with rfl | ⟨r, hr, hrne, rfl⟩
  · simpa using hne
  rcases hb with rfl | ⟨s, hs, hsne, rfl⟩
  · simpa using neg_ne_zero.mpr (inv_ne_zero hrne)
  intro h
  have hinv : (cohLetters v + r)⁻¹ + (cohLetters v + s)⁻¹ = 0 := by
    calc
      (cohLetters v + r)⁻¹ + (cohLetters v + s)⁻¹ =
          (- (-(cohLetters v + r)⁻¹ + -(cohLetters v + s)⁻¹)) := by ring
      _ = 0 := by rw [h, neg_zero]
  have hadd : (cohLetters v + r) + (cohLetters v + s) = 0 := by
    have hm := congrArg (fun x => x * ((cohLetters v + r) * (cohLetters v + s))) hinv
    calc
      (cohLetters v + r) + (cohLetters v + s) =
          ((cohLetters v + r)⁻¹ + (cohLetters v + s)⁻¹) *
            ((cohLetters v + r) * (cohLetters v + s)) := by
              field_simp [hrne, hsne]
              <;> ring
      _ = 0 := by simpa only [zero_mul] using hm
  have hd := congrArg (letterDeriv v) hadd
  simp only [map_add, map_zero, letterDeriv_apply_letter, hr, hs, add_zero] at hd
  norm_num at hd

private theorem letterDeriv_product_coeff_at_first {t k : ℕ} (f g : CohField[X])
    (hf₀ : f.coeff 0 = 1) (hg₀ : g.coeff 0 = 1)
    (hf : ∀ i < k, letterDeriv t (f.coeff i) = 0)
    (hg : ∀ i < k, letterDeriv t (g.coeff i) = 0) :
    letterDeriv t ((f * g).coeff k) = letterDeriv t (f.coeff k) + letterDeriv t (g.coeff k) := by
  rw [Polynomial.coeff_mul, map_sum]
  simp_rw [letterDeriv_mul]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  · rw [Finset.sum_eq_single (k, 0)]
    · simp [hg₀]
    · intro p hp hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hlt : p.1 < k := by
        by_contra! hk
        exact hne (Prod.ext (by omega) (by omega))
      rw [hf _ hlt, mul_zero]
    · simp
  · rw [Finset.sum_eq_single (0, k)]
    · simp [hf₀]
    · intro p hp hne
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hlt : p.2 < k := by
        by_contra! hk
        exact hne (Prod.ext (by omega) (by omega))
      rw [hg _ hlt, mul_zero]
    · simp

/-- The top-response and logarithmic coefficient argument. If the
least crossing furnishes the displayed derivative receipts, the paired product rules it
out. The receipts concern the differentiated complete coframes at the one physical raw;
this theorem does not obtain them from arbitrary formal coframe series. -/
theorem no_crossing_from_paired_top_responses {G₁ G₂ C₁ C₂ : CohField[X]}
    {L q v : ℕ} (hq : q < L)
    (hprod : ∀ k < L, (G₁ * G₂).coeff k = (C₁ * C₂).coeff k)
    (hg₁ : G₁.coeff 0 = 1) (hg₂ : G₂.coeff 0 = 1)
    (hB₁ : ∀ k < q, letterDeriv (q + v) (G₁.coeff k) = 0)
    (hB₂ : ∀ k < q, letterDeriv (q + v) (G₂.coeff k) = 0)
    (hRef : letterDeriv (q + v) ((C₁ * C₂).coeff q) = 0)
    (hr₁ : IsMonicCutResponse v (letterDeriv (q + v) (G₁.coeff q)))
    (hr₂ : IsMonicCutResponse v (letterDeriv (q + v) (G₂.coeff q))) :
    letterDeriv (q + v) (G₁.coeff q) = 0 ∧ letterDeriv (q + v) (G₂.coeff q) = 0 := by
  have hz := congrArg (letterDeriv (q + v)) (hprod q hq)
  rw [letterDeriv_product_coeff_at_first G₁ G₂ hg₁ hg₂ hB₁ hB₂, hRef] at hz
  by_cases hg : letterDeriv (q + v) (G₁.coeff q) = 0
  · exact ⟨hg, by simpa only [hg, zero_add] using hz⟩
  · exact False.elim (add_ne_zero_of_monic_cut_responses hr₁ hr₂ (Or.inl hg) hz)

end TopResponse

end SkewRestorationClock
