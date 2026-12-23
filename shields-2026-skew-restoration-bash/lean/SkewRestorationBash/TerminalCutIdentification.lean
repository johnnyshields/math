/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRestorationBash.TerminalMeasurement
import SkewRibbonPeriod.Reduction.BandComponents
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# Actual terminal cuts and their weak solve

This module uses the source's private pin heights and the unchanged whole to
obtain the two actual terminal cuts in both readings (`a20local:inclusive`).
The block solve retains the full crossing from the preceding weak forest into
the terminal square. That crossing is exactly the contribution of the
preceding coframe to the measured incoming column (`a20local:anchor-end`).
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (nativeCut_of_hwd_pred)
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos letterOf properMatrixOf topVecOf
  letterOf_natCast rowPos_cast rowPos_sub_colPos)

section Cuts

private theorem terminal_rotated_hwd {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℤ} (hj : 0 ≤ j) (hj' : j < (span D : ℤ)) :
    hwd (rotate D) j = hwd D ((span D : ℤ) - 1 - j) := by
  rw [hwd_eq_height (isConnectedSkew_rotate hD) hj (by simpa only [span_rotate] using hj'),
    SkewRibbonPeriod.height_rotate_at hD, hwd_eq_height hD (by omega) (by omega)]

private theorem coarse_pin_of_no_interior {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℤ} (hj : 0 ≤ j) (hj' : j < (span D : ℤ))
    (hno : ∀ x ∈ SkewRibbonPeriod.interior D, content x ≠ minContent D + j) :
    hwd D j = 1 := by
  have hspan := span_eq_of_isConnectedSkew hD
  have hc : minContent D + j ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  have hpos : 1 ≤ height D (minContent D + j) := by
    have h := diagLo_le_diagHi hc
    unfold height
    omega
  rw [hwd_eq_height hD hj hj']
  by_contra! hn
  have ht : 2 ≤ height D (minContent D + j) := by omega
  obtain ⟨x, hx, he⟩ := SkewRibbonPeriod.exists_interior_of_height hD.1 hc ht
  exact hno x hx he

/-- At grid `t`, strictly inside the true lower and upper coarse exteriors, the
source supplies cuts just before its terminal window and just after it, in both
readings. The two reflected heights use the complementary genuine source pins. -/
theorem source_terminal_grid_cuts {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D) {t : ℕ}
    (ht : 0 < t)
    (hl : minContent D + (t : ℤ) < minContent (SkewRibbonPeriod.interior D))
    (hu : maxContent (SkewRibbonPeriod.interior D) <
      minContent D + ((span D : ℤ) - 1 - t))
    (hT : (SkewRibbonPeriod.interior D).Nonempty) :
    let F := ω.compose D
    let q := t * ω.period.toNat
    let s := q + ω.width
    s < span F ∧
      HasPhysicalSquareCutBefore F q ∧ HasPhysicalSquareCutBefore (rotate F) q ∧
      HasPhysicalSquareCutBefore F (s + 1) ∧ HasPhysicalSquareCutBefore (rotate F) (s + 1) := by
  intro F q s
  have hF : IsConnectedSkew F := hω.isConnectedSkew_compose hD
  have hspan := span_eq_of_isConnectedSkew hD
  have hTmin : minContent D ≤ minContent (SkewRibbonPeriod.interior D) := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT)
    have h := minContent_le (content_mem_contents (Finset.mem_filter.mp hx).1)
    omega
  have hTmax : minContent D ≤ maxContent (SkewRibbonPeriod.interior D) :=
    hTmin.trans (minContent_le (maxContent_mem hT))
  have hTi : minContent (SkewRibbonPeriod.interior D) ≤ maxContent D := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (minContent_mem hT)
    have h := le_maxContent (content_mem_contents (Finset.mem_filter.mp hx).1)
    omega
  have htM : (t : ℤ) < (span D : ℤ) := by omega
  have hpos : 0 < ω.period := hω.period_pos
  have hpCast : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hq : (q : ℤ) = (t : ℤ) * ω.period := by
    dsimp only [q]
    rw [Nat.cast_mul, hpCast]
  have hs : (s : ℤ) = (t : ℤ) * ω.period + ω.widthZ := by
    change ((q + ω.width : ℕ) : ℤ) = (t : ℤ) * ω.period + (ω.width : ℤ)
    rw [Nat.cast_add, hq]
  have hFspan : (span F : ℤ) = (span D : ℤ) * ω.period + ω.widthZ :=
    MarkedInner.span_compose_Z hω hD
  have hqpos : 0 < q := by
    have h := mul_pos (show (0 : ℤ) < t by exact_mod_cast ht) hpos
    omega
  have hsF : s < span F := by
    have h := mul_lt_mul_of_pos_right htM hpos
    omega
  have lower_one (j : ℤ) (hj : 0 ≤ j) (hjt : j ≤ t) : hwd D j = 1 := by
    apply coarse_pin_of_no_interior hD hj (by omega)
    intro x hx he
    have hmin := minContent_le (content_mem_contents hx)
    omega
  have upper_one (j : ℤ) (hj : 0 ≤ j) (hj' : j < (span D : ℤ))
      (hjt : (span D : ℤ) - 1 - t ≤ j) : hwd D j = 1 := by
    apply coarse_pin_of_no_interior hD hj hj'
    intro x hx he
    have hmax := le_maxContent (content_mem_contents hx)
    omega
  have l₀ := (hω.hwd_compose_private hp hD (j := (t : ℤ) - 1) (by omega) (by omega)).2
  have l₁ := (hω.hwd_compose_private hp hD (j := (t : ℤ)) (by omega) htM).1
  have u₀ := (hω.hwd_compose_private hp hD (j := (span D : ℤ) - t)
    (by omega) (by omega)).1
  have u₁ := (hω.hwd_compose_private hp hD (j := (span D : ℤ) - 1 - t)
    (by omega) (by omega)).2
  rw [lower_one ((t : ℤ) - 1) (by omega) (by omega)] at l₀
  rw [lower_one (t : ℤ) (by omega) le_rfl] at l₁
  rw [upper_one ((span D : ℤ) - t) (by omega) (by omega) (by omega)] at u₀
  rw [upper_one ((span D : ℤ) - 1 - t) (by omega) (by omega) le_rfl] at u₁
  have hL₀ : hwd F ((q : ℤ) - 1) = 1 := by
    change hwd (ω.compose D) ((q : ℤ) - 1) = 1
    rw [hq]
    rw [show (t : ℤ) * ω.period - 1 = ((t : ℤ) - 1) * ω.period + ω.period - 1 by ring]
    exact l₀
  have hL₁ : hwd F (s : ℤ) = 1 := by simpa only [F, hs] using l₁
  have hU₀ : hwd (rotate F) ((q : ℤ) - 1) = 1 := by
    rw [terminal_rotated_hwd hF (by omega) (by dsimp only [s] at hsF; omega), hFspan, hq]
    change hwd (ω.compose D)
      ((span D : ℤ) * ω.period + ω.widthZ - 1 - ((t : ℤ) * ω.period - 1)) = 1
    rw [show (span D : ℤ) * ω.period + ω.widthZ - 1 - ((t : ℤ) * ω.period - 1) =
      ((span D : ℤ) - t) * ω.period + ω.widthZ by ring]
    exact u₀
  have hU₁ : hwd (rotate F) (s : ℤ) = 1 := by
    rw [terminal_rotated_hwd hF (by omega) (by omega), hFspan, hs]
    change hwd (ω.compose D)
      ((span D : ℤ) * ω.period + ω.widthZ - 1 - ((t : ℤ) * ω.period + ω.widthZ)) = 1
    rw [show (span D : ℤ) * ω.period + ω.widthZ - 1 -
      ((t : ℤ) * ω.period + ω.widthZ) =
      ((span D : ℤ) - 1 - t) * ω.period + ω.period - 1 by ring]
    exact u₁
  refine ⟨hsF, nativeCut_of_hwd_pred hF hqpos (by dsimp only [s] at hsF; omega) hL₀,
    nativeCut_of_hwd_pred (isConnectedSkew_rotate hF) hqpos
      (by rw [span_rotate]; dsimp only [s] at hsF; omega) hU₀, ?_, ?_⟩
  · apply nativeCut_of_hwd_pred hF (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hL₁
  · apply nativeCut_of_hwd_pred (isConnectedSkew_rotate hF) (by omega)
      (by rw [span_rotate]; omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hU₁

/-- Source pin geometry and the unchanged whole transport both terminal cuts to
the two actual readings of the specified mate. No cap residue is used for cuts. -/
theorem mate_terminal_grid_cuts {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    {t : ℕ} (ht : 0 < t)
    (hl : minContent D + (t : ℤ) < minContent (SkewRibbonPeriod.interior D))
    (hu : maxContent (SkewRibbonPeriod.interior D) <
      minContent D + ((span D : ℤ) - 1 - t))
    (hT : (SkewRibbonPeriod.interior D).Nonempty) :
    let q := t * ω.period.toNat
    let s := q + ω.width
    HasPhysicalSquareCutBefore H q ∧ HasPhysicalSquareCutBefore (rotate H) q ∧
      HasPhysicalSquareCutBefore H (s + 1) ∧ HasPhysicalSquareCutBefore (rotate H) (s + 1) := by
  dsimp only
  let q := t * ω.period.toNat
  let s := q + ω.width
  have hF := hω.isConnectedSkew_compose hD
  obtain ⟨hspan, hFl, hFr, hFl', hFr'⟩ := source_terminal_grid_cuts hω hp hD ht hl hu hT
  have hq : q ≤ span (ω.compose D) := by dsimp only [q, s] at *; omega
  have hs : s + 1 ≤ span (ω.compose D) := by dsimp only [q, s] at *; omega
  obtain ⟨ha, hb⟩ := paired_physical_square_cut_of_whole hF hH hwhole hq hFl hFr
  obtain ⟨hc, hd⟩ := paired_physical_square_cut_of_whole hF hH hwhole hs hFl' hFr'
  exact ⟨ha, hb, hc, hd⟩

/-- The long-margin hypothesis of `a20local:inclusive` puts both coarse samples
outside the actual connected source interior. The unchanged whole therefore
produces the two terminal cuts at this physical grid. -/
theorem mate_terminal_grid_cuts_of_long_margins {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D H : Diagram} (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (hT : IsConnectedSkew (SkewRibbonPeriod.interior D)) {t : ℕ} (ht : 0 < t)
    (ha : (t : ℤ) * ω.period + ω.widthZ <
      (minContent (SkewRibbonPeriod.interior D) - minContent D) * ω.period)
    (hb : (t : ℤ) * ω.period + ω.widthZ <
      (maxContent D - maxContent (SkewRibbonPeriod.interior D)) * ω.period) :
    let q := t * ω.period.toNat
    let s := q + ω.width
    HasPhysicalSquareCutBefore H q ∧ HasPhysicalSquareCutBefore (rotate H) q ∧
      HasPhysicalSquareCutBefore H (s + 1) ∧ HasPhysicalSquareCutBefore (rotate H) (s + 1) := by
  have hp₀ := hω.period_pos.le
  have hw : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hleft : minContent D + (t : ℤ) < minContent (SkewRibbonPeriod.interior D) := by
    by_contra! he
    have hm := mul_le_mul_of_nonneg_right
      (show minContent (SkewRibbonPeriod.interior D) - minContent D ≤ t by omega) hp₀
    omega
  have hright : maxContent (SkewRibbonPeriod.interior D) <
      minContent D + ((span D : ℤ) - 1 - t) := by
    by_contra! he
    have hd := span_eq_of_isConnectedSkew hD
    have hm := mul_le_mul_of_nonneg_right
      (show maxContent D - maxContent (SkewRibbonPeriod.interior D) ≤ t by omega) hp₀
    omega
  exact mate_terminal_grid_cuts hω hp hD hH hwhole ht hleft hright hT.2.1

end Cuts

section CompleteSolve

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The actual late solve at a square cut retains the full lower crossing.
Here `b` is the physical creation right-hand side, not a vector made from
an isolated terminal board. -/
theorem inverse_mulVec_from_terminal_cut (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L : ℕ) (hcut : HasSquareCutBefore row col L)
    (hA : IsUnit (cutRawMatrix raw row col)) (b : ι → K) (i : FromCut row L) :
    let A := cutRawMatrix raw row col
    let A₀ := A.toSquareBlockProp (fun j => row j < L)
    let A₁ := A.toSquareBlockProp (fun j => ¬ row j < L)
    let C := A.toBlock (fun j => ¬ row j < L) (fun j => row j < L)
    (A⁻¹ *ᵥ b) i.val =
      (A₁⁻¹ *ᵥ ((b ∘ Subtype.val) - C *ᵥ (A₀⁻¹ *ᵥ (b ∘ Subtype.val)))) i := by
  intro A A₀ A₁ C
  let e := cutFlagEquiv row L
  let B := Matrix.fromBlocks A₀⁻¹ 0 (-(A₁⁻¹ * C * A₀⁻¹)) A₁⁻¹
  have hInv : A⁻¹.submatrix e e = B :=
    full_inverse_reindexed_at_cut raw hneg row col L hcut hA
  calc
    (A⁻¹ *ᵥ b) i.val = ∑ j, A⁻¹ i.val j * b j := rfl
    _ = ∑ j : BeforeCut row L ⊕ FromCut row L, B (Sum.inr i) j * b (e j) := by
      rw [← e.sum_comp (fun j => A⁻¹ i.val j * b j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun x : K => x * b (e j)) (congrFun (congrFun hInv (Sum.inr i)) j)
    _ = ((-(A₁⁻¹ * C * A₀⁻¹)) *ᵥ (b ∘ Subtype.val)) i +
          (A₁⁻¹ *ᵥ (b ∘ Subtype.val)) i := by
      rw [Fintype.sum_sum_type]
      simp [B, e, cutFlagEquiv, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
    _ = _ := by
      simp only [Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Pi.neg_apply, Pi.sub_apply, Matrix.mul_assoc]
      abel

/-- The actual early square at a genuine cut has invertible raw matrix. This
allows the terminal solve to be performed inside the cut after the window,
without retaining later rows as if they were terminal rows. -/
theorem actual_square_before_terminal_cut_isUnit (raw : ℤ → K)
    (hneg : ∀ s < 0, raw s = 0) (row col : ι → ℕ) (L : ℕ)
    (hcut : HasSquareCutBefore row col L) (hA : IsUnit (cutRawMatrix raw row col)) :
    IsUnit (cutRawMatrix raw (row ∘ (Subtype.val : BeforeCut row L → ι))
      (col ∘ (Subtype.val : BeforeCut row L → ι))) := by
  let A := cutRawMatrix raw row col
  let e := cutFlagEquiv row L
  have he : A.submatrix e e = Matrix.fromBlocks
      (A.toSquareBlockProp (fun i => row i < L)) 0
      (A.toBlock (fun i => ¬ row i < L) (fun i => row i < L))
      (A.toSquareBlockProp (fun i => ¬ row i < L)) := by
    ext (i | i) (j | j)
    · rfl
    · have hj := (row_col_from_cut_iff hcut j.val).mp (not_lt.mp j.property)
      change raw ((row i.val : ℤ) - col j.val) = 0
      exact hneg _ (by have hi := i.property; omega)
    · rfl
    · rfl
  have hu : IsUnit (A.submatrix e e) := (Matrix.isUnit_submatrix_equiv e e).mpr hA
  rw [he] at hu
  exact (Matrix.isUnit_fromBlocks_zero₁₂.mp hu).1

/-- Retain only original rows strictly before the cut after the terminal window,
then solve its actual suffix. The two square restrictions and the crossing all
use the original matched positions. -/
theorem inverse_mulVec_between_terminal_cuts (raw : ℤ → K) (hneg : ∀ s < 0, raw s = 0)
    (row col : ι → ℕ) (L U : ℕ)
    (hl : HasSquareCutBefore row col L) (hu : HasSquareCutBefore row col U)
    (hA : IsUnit (cutRawMatrix raw row col)) (b : ι → K)
    (i : FromCut (row ∘ (Subtype.val : BeforeCut row U → ι)) L) :
    let r := row ∘ (Subtype.val : BeforeCut row U → ι)
    let s := col ∘ (Subtype.val : BeforeCut row U → ι)
    let A := cutRawMatrix raw r s
    let b₀ := b ∘ (Subtype.val : BeforeCut row U → ι)
    let A₀ := A.toSquareBlockProp (fun j => r j < L)
    let A₁ := A.toSquareBlockProp (fun j => ¬ r j < L)
    let C := A.toBlock (fun j => ¬ r j < L) (fun j => r j < L)
    ((cutRawMatrix raw row col)⁻¹ *ᵥ b) i.val.val =
      (A₁⁻¹ *ᵥ ((b₀ ∘ Subtype.val) - C *ᵥ (A₀⁻¹ *ᵥ (b₀ ∘ Subtype.val)))) i := by
  dsimp only
  have hPrefix := actual_square_before_terminal_cut_isUnit raw hneg row col U hu hA
  have hfirst := inverse_mulVec_before_cut raw hneg row col U hu hA b i.val
  have hlate := inverse_mulVec_from_terminal_cut raw hneg
    (row ∘ (Subtype.val : BeforeCut row U → ι)) (col ∘ (Subtype.val : BeforeCut row U → ι))
    L (fun j => hl j.val) hPrefix (b ∘ Subtype.val) i
  exact hfirst.trans hlate

omit [Fintype ι] [DecidableEq ι] [Field K] in
/-- Both flags of each retained matched seat in the terminal square lie in the
same original closed window; an actual terminal unit is included. -/
theorem terminal_seat_bounds {row col : ι → ℕ} {q w : ℕ}
    (hl : HasSquareCutBefore row col q) (hu : HasSquareCutBefore row col (q + w + 1))
    (i : FromCut (row ∘ (Subtype.val : BeforeCut row (q + w + 1) → ι)) q) :
    q ≤ row i.val.val ∧ row i.val.val ≤ q + w ∧
      q ≤ col i.val.val ∧ col i.val.val ≤ q + w := by
  have hrow : q ≤ row i.val.val := not_lt.mp i.property
  have hrow' := i.val.property
  exact ⟨hrow, by omega, (row_col_from_cut_iff hl _).mp hrow,
    Nat.le_of_lt_succ ((hu _).mp hrow')⟩

/-- The raw matrix and incoming vector in the cut solve are literally the
proper Jacobi--Trudi matrix and genuine creation column of the same profile. -/
theorem terminal_cut_profile_inputs {n : ℕ} (D : BetaDiagram (n + 1)) (a : ℕ → K) :
    cutRawMatrix (letterOf a) (rowPos D) (colPos D) = properMatrixOf a D ∧
      (fun i => a (rowPos D i)) = topVecOf a D := by
  constructor
  · ext i j
    change letterOf a ((rowPos D i : ℤ) - colPos D j) =
      letterOf a (D.row i.succ - D.col j.castSucc)
    rw [rowPos_sub_colPos]
  · funext i
    unfold topVecOf
    rw [← letterOf_natCast a (rowPos D i), rowPos_cast]

end CompleteSolve

section IncomingColumn

open MvPolynomial

variable {ι R K : Type*} [Fintype ι] [CommRing R] [Field K]

/-- The preceding coframe keeps all old solved columns in their actual
physical slots and the genuine fixed constant at slot zero. -/
def terminalPrecedingCoefficients (col : ι → ℕ) (old : ι → R) (n : ℕ) : R :=
  (if n = 0 then 1 else 0) + ∑ j, if n = col j then old j else 0

/-- Genuine proper columns are positive, so the preceding coframe's zeroth
coefficient is exactly its original constant, even when the forest is empty. -/
theorem terminal_preceding_constant (col : ι → ℕ) (old : ι → R)
    (hc : ∀ j, 0 < col j) : terminalPrecedingCoefficients col old 0 = 1 := by
  unfold terminalPrecedingCoefficients
  rw [ite_eq_left rfl]
  suffices (∑ j, if 0 = col j then old j else 0) = 0 by rw [this, add_zero]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (Nat.ne_of_lt (hc j))

/-- The preceding vector has no slots at or after its actual cut. -/
theorem terminal_preceding_zero_after (col : ι → ℕ) (old : ι → R) {q n : ℕ}
    (hq : 0 < q) (hc : ∀ j, col j < q) (hn : q ≤ n) :
    terminalPrecedingCoefficients col old n = 0 := by
  have hzero : n ≠ 0 := by omega
  have hcol (j : ι) : n ≠ col j := by have := hc j; omega
  simp [terminalPrecedingCoefficients, hzero, hcol]

/-- The complete lower crossing is the convolution with the preceding coframe,
including the original incoming raw itself. No crossing term is dropped. -/
theorem terminal_incoming_of_preceding_columns (raw : ℕ → R)
    (col : ι → ℕ) (old : ι → R) (m : ℕ) (hc : ∀ j, col j ≤ m) :
    Shields.convCoeff raw (terminalPrecedingCoefficients col old) m =
      raw m + ∑ j, raw (m - col j) * old j := by
  unfold Shields.convCoeff terminalPrecedingCoefficients
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos m))]
    · simp
    · intro j _ hj
      simp [hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (col j) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hc j)))]
    · simp
    · intro k _ hk
      simp [hk]

private theorem terminal_conv_comm (raw γ : ℕ → R) :
    Shields.convCoeff raw γ = Shields.convCoeff γ raw := by
  funext n
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun k => γ (n - k) * raw k) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn := Finset.mem_range_succ_iff.1 hk
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]

/-- The selected-raw polynomial of the incoming column is the actual original
border plus every crossing from the preceding solve. The old coefficients are
fixed before the true cut; the physical occurrences use `q+i`, not new copies
of an independently varied matrix entry. -/
theorem measured_terminal_incoming_eq_crossing (q w : ℕ) (a : ℕ → K)
    (col : ι → ℕ) (old : ι → K) (hc : ∀ j, col j < q) (i : Fin (w + 1)) :
    measuredTerminalIncoming q w a (terminalPrecedingCoefficients col old) i =
      selectedTerminalRaws q w a (q + i.val) +
        ∑ j, selectedTerminalRaws q w a (q + i.val - col j) * C (old j) := by
  let φ : K →+* MvPolynomial (Fin (w + 1)) K := C
  have hmap (n : ℕ) : φ (terminalPrecedingCoefficients col old n) =
      terminalPrecedingCoefficients col (fun j => φ (old j)) n := by
    unfold terminalPrecedingCoefficients
    simp only [map_add, map_sum, apply_ite φ, map_one, map_zero]
  unfold measuredTerminalIncoming
  change Shields.convCoeff (fun k => φ (terminalPrecedingCoefficients col old k)) _ _ = _
  simp only [hmap]
  rw [terminal_conv_comm (terminalPrecedingCoefficients col (fun j => φ (old j)))
    (selectedTerminalRaws q w a)]
  exact terminal_incoming_of_preceding_columns (selectedTerminalRaws q w a) col
    (fun j => C (old j)) _ (fun j => by have := hc j; omega)

/-- Signed Jacobi--Trudi entry with the actual selected positive offsets and
zero for negative offsets. The zeroth raw is still `a 0`. -/
noncomputable def terminalSymbolicRaw (q w : ℕ) (a : ℕ → K) (d : ℤ) :
    MvPolynomial (Fin (w + 1)) K :=
  if d < 0 then 0 else selectedTerminalRaws q w a d.toNat

/-- Assigning each selected variable its original physical raw restores every
signed entry, including the complete lower crossing and the fixed zeroth raw. -/
theorem terminal_symbolic_raw_eval (q w : ℕ) (a : ℕ → K) (d : ℤ) :
    eval (fun i : Fin (w + 1) => a (q + i.val)) (terminalSymbolicRaw q w a d) =
      if d < 0 then 0 else a d.toNat := by
  by_cases hd : d < 0
  · simp [terminalSymbolicRaw, hd]
  simp only [terminalSymbolicRaw, if_neg hd]
  by_cases hk : q ≤ d.toNat ∧ d.toNat ≤ q + w
  · let i : Fin (w + 1) := ⟨d.toNat - q, by omega⟩
    have he : q + i.val = d.toNat := by dsimp only [i]; omega
    rw [← he, selected_terminal_raw_at, eval_X]
  · have hn (i : Fin (w + 1)) : d.toNat ≠ q + i.val := by
      intro he
      apply hk
      have := i.isLt
      omega
    unfold selectedTerminalRaws fixedTerminalRaws
    rw [ite_eq_right hk]
    simp only [hn, ite_false, Finset.sum_const_zero, add_zero, eval_C]

/-- Every signed entry below the selected cut is the original lower raw,
including negative zeros and the fixed unit. -/
theorem terminal_symbolic_raw_before (q w : ℕ) (a : ℕ → K) {d : ℤ} (hd : d < (q : ℤ)) :
    terminalSymbolicRaw q w a d = C (if d < 0 then 0 else a d.toNat) := by
  unfold terminalSymbolicRaw
  by_cases hn : d < 0
  · simp [hn]
  · rw [if_neg hn, if_neg hn, selected_terminal_raw_before q w a (by omega)]

/-- The early block and its own incoming column are fixed when the actual
selected terminal raws are varied. This is why the solved preceding vector
contains no selected variables, although its later crossing can contain them. -/
theorem terminal_symbolic_square_before_cut (q w : ℕ) (a : ℕ → K)
    {J : Type*} (row col : J → ℕ) (hr : ∀ i, row i < q) :
    ((fun i j => terminalSymbolicRaw q w a ((row i : ℤ) - col j)) =
      fun i j => C (letterOf a ((row i : ℤ) - col j))) ∧
      ((fun i => terminalSymbolicRaw q w a (row i : ℤ)) =
        fun i => C (a (row i))) := by
  constructor
  · funext i j
    exact terminal_symbolic_raw_before q w a (by have := hr i; omega)
  · funext i
    simpa only [ite_eq_right (not_lt.mpr (Int.natCast_nonneg _)), Int.toNat_natCast] using
      (terminal_symbolic_raw_before q w a (d := (row i : ℤ)) (by exact_mod_cast hr i))

/-- The complete terminal weak matrix uses only raws below the first selected
one, in each of the original ordered positions. The crossing matrix, by
contrast, can use selected raws. -/
theorem terminal_symbolic_square_after_cut {q w : ℕ} (hqw : w < q) (a : ℕ → K)
    {J : Type*} (row col : J → Fin (w + 1)) :
    (fun i j => terminalSymbolicRaw q w a
        (((q + (row i).val : ℕ) : ℤ) - (q + (col j).val : ℕ))) =
      fun i j => C (if ((row i).val : ℤ) - (col j).val < 0 then 0
        else a (((row i).val : ℤ) - (col j).val).toNat) := by
  funext i j
  have he : (((q + (row i).val : ℕ) : ℤ) - (q + (col j).val : ℕ)) =
      ((row i).val : ℤ) - (col j).val := by push_cast; ring
  rw [he]
  exact terminal_symbolic_raw_before q w a (by
    have := (row i).isLt
    omega)

/-- The crossing formula uses the signed raw at the actual row-minus-column
difference, not a fresh local crossing variable. -/
theorem selected_terminal_crossing_rhs (q w : ℕ) (a : ℕ → K)
    (col : ι → ℕ) (old : ι → K) (hc : ∀ j, col j < q) (i : Fin (w + 1)) :
    terminalSymbolicRaw q w a ((q + i.val : ℕ) : ℤ) +
        ∑ j, terminalSymbolicRaw q w a (((q + i.val : ℕ) : ℤ) - col j) * C (old j) =
      measuredTerminalIncoming q w a (terminalPrecedingCoefficients col old) i := by
  rw [measured_terminal_incoming_eq_crossing q w a col old hc i]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hcol := hc j
  have hn : ¬ ((q + i.val : ℕ) : ℤ) - (col j : ℤ) < 0 := by omega
  have ht : (((q + i.val : ℕ) : ℤ) - (col j : ℤ)).toNat = q + i.val - col j := by
    omega
  rw [terminalSymbolicRaw, ite_eq_right hn, ht]

/-- At the original values of the selected raws, the full physical inverse
between the two actual cuts is the terminal inverse acting on the evaluated
measured column. The vector used in the measurement is the signed preceding
solve, rather than an independent vector of free coframe coefficients. -/
theorem measured_terminal_output_eval_of_actual_cuts [DecidableEq ι]
    (q w : ℕ) (a : ℕ → K) (row col : ι → ℕ)
    (hl : HasSquareCutBefore row col q) (hu : HasSquareCutBefore row col (q + w + 1))
    (hA : IsUnit (cutRawMatrix (fun d => if d < 0 then 0 else a d.toNat) row col))
    (i : FromCut (row ∘ (Subtype.val : BeforeCut row (q + w + 1) → ι)) q) :
    let U := q + w + 1
    let r := row ∘ (Subtype.val : BeforeCut row U → ι)
    let s := col ∘ (Subtype.val : BeforeCut row U → ι)
    let raw : ℤ → K := fun d => if d < 0 then 0 else a d.toNat
    let A := cutRawMatrix raw r s
    let A₀ := A.toSquareBlockProp (fun j => r j < q)
    let A₁ := A.toSquareBlockProp (fun j => ¬ r j < q)
    let old : BeforeCut r q → K := -(A₀⁻¹ *ᵥ (fun j => a (r j.val)))
    let γ := terminalPrecedingCoefficients (fun j : BeforeCut r q => s j.val) old
    let phase : FromCut r q → Fin (w + 1) := fun z =>
      ⟨r z.val - q, by
        have hz := terminal_seat_bounds hl hu z
        change row z.val.val - q < w + 1
        omega⟩
    ((cutRawMatrix raw row col)⁻¹ *ᵥ fun j => a (row j)) i.val.val =
      (A₁⁻¹ *ᵥ fun j => eval (fun z : Fin (w + 1) => a (q + z.val))
        (measuredTerminalIncoming q w a γ (phase j))) i := by
  intro U r s raw A A₀ A₁ old γ phase
  have hneg (d : ℤ) (hd : d < 0) : raw d = 0 := by simp [raw, hd]
  rw [inverse_mulVec_between_terminal_cuts raw hneg row col q U hl hu hA]
  let cross := A.toBlock (fun j => ¬ r j < q) (fun j => r j < q)
  have hv : ((fun z : FromCut r q => a (r z.val)) -
        cross *ᵥ (A₀⁻¹ *ᵥ (fun j : BeforeCut r q => a (r j.val)))) =
      fun z => eval (fun j : Fin (w + 1) => a (q + j.val))
        (measuredTerminalIncoming q w a γ (phase z)) := by
    funext z
    have hz := terminal_seat_bounds hl hu z
    have ha : q + (phase z).val = r z.val := by
      change q + (row z.val.val - q) = row z.val.val
      omega
    have hs (j : BeforeCut r q) : s j.val < q := (hl j.val.val).mp j.property
    change _ = eval _ (measuredTerminalIncoming q w a
      (terminalPrecedingCoefficients (fun j : BeforeCut r q => s j.val) old) (phase z))
    rw [← selected_terminal_crossing_rhs q w a _ old hs (phase z)]
    simp only [map_add, map_sum, map_mul, eval_C, terminal_symbolic_raw_eval, ha]
    change a (r z.val) - (∑ j : BeforeCut r q, raw ((r z.val : ℤ) - s j.val) *
      (A₀⁻¹ *ᵥ (fun j => a (r j.val))) j) =
        raw (r z.val : ℤ) + ∑ j : BeforeCut r q, raw ((r z.val : ℤ) - s j.val) * old j
    have hzero : raw (r z.val : ℤ) = a (r z.val) := by simp [raw]
    simp only [old, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hzero, sub_eq_add_neg]
  exact congrArg (fun v => (A₁⁻¹ *ᵥ v) i) hv

/-- Applying the complete weak inverse to the actual border and crossing gives
the literal local affine symbol in the selected raw variables. The row input
and the column output of the weak inverse occupy their separate physical slots. -/
theorem measured_affine_symbol_of_actual_cut (q w : ℕ) (a : ℕ → K)
    (col : ι → ℕ) (old : ι → K) (hc : ∀ j, col j < q)
    (I C₀ : Finset (Fin (w + 1))) (B : Matrix C₀ I K) (i : Fin (w + 1)) :
    let γ := terminalPrecedingCoefficients col old
    let P := terminalWeakInverse I C₀ B
    let v : Fin (w + 1) → MvPolynomial (Fin (w + 1)) K := fun j =>
      terminalSymbolicRaw q w a ((q + j.val : ℕ) : ℤ) +
        ∑ k, terminalSymbolicRaw q w a (((q + j.val : ℕ) : ℤ) - col k) * C (old k)
    (P.map (C : K →+* MvPolynomial (Fin (w + 1)) K) *ᵥ v) i =
      terminalAffineForm (Shields.toeplitzLower γ (w + 1)) (terminalIncomingBase q w a γ)
        (P.row i) := by
  intro γ P v
  have hv : v = measuredTerminalIncoming q w a γ :=
    funext fun j => selected_terminal_crossing_rhs q w a col old hc j
  rw [hv]
  exact measured_terminal_weak_response q w a γ P i

/-- Reading an affine response in the original raw variables gives its actual
constant and its complete selected row. The latter is `rG`, with no truncation
or division by its terminal component. -/
theorem terminal_affine_form_normal_form {α : Type*} [Fintype α]
    (G : Matrix α α K) (b r : α → K) :
    terminalAffineForm G b r = C (r ⬝ᵥ b) + terminalLinearForm (r ᵥ* G) := by
  unfold terminalAffineForm terminalLinearForm
  simp only [mul_add, Finset.sum_add_distrib, map_sum, map_mul, Matrix.vecMul, Matrix.row,
    Matrix.col, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1
  rw [Finset.sum_comm]

/-- Once the unchanged opposite low coframe is multiplied in, the full selected
matrix of one terminal response is `UPG`, with both actual Toeplitz factors.
This reads the symbol used by either order of the matched high caps. -/
theorem terminal_weighted_selected_symbol (q w : ℕ) (a γ : ℕ → K)
    (U P : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)) :
    let G := Shields.toeplitzLower γ (w + 1)
    let b := terminalIncomingBase q w a γ
    (∑ j : Fin (w + 1), C (U i j) * terminalAffineForm G b (P.row j)) =
      C (((U * P) *ᵥ b) i) + terminalLinearForm ((U * P * G).row i) := by
  intro G b
  let V := measuredTerminalIncoming q w a γ
  let φ : K →+* MvPolynomial (Fin (w + 1)) K := C
  have hmap (j : Fin (w + 1)) :
      terminalAffineForm G b (P.row j) = (P.map φ *ᵥ V) j :=
    (measured_terminal_weak_response q w a γ P j).symm
  calc
    _ = (U.map φ *ᵥ (P.map φ *ᵥ V)) i := by
      simp only [hmap, Matrix.mulVec, Matrix.map_apply, dotProduct, φ]
    _ = ((U * P).map φ *ᵥ V) i := by rw [Matrix.mulVec_mulVec, Matrix.map_mul]
    _ = terminalAffineForm G b ((U * P).row i) :=
      measured_terminal_weak_response q w a γ (U * P) i
    _ = _ := by
      rw [terminal_affine_form_normal_form] <;> rfl

/-- Reading the same monic anchor whole in its two actual affine coordinates
forces one common selected residual row. The incoming constants and the
preceding forests may differ. -/
theorem terminal_residual_rows_of_same_affine_whole {α : Type*} [Fintype α]
    [DecidableEq α] (G U : Matrix α α K) (b d r s : α → K)
    (h : terminalAffineForm G b r = terminalAffineForm U d s) :
    r ᵥ* G = s ᵥ* U := by
  rw [terminal_affine_form_normal_form, terminal_affine_form_normal_form] at h
  have eval_form (a v : α → K) : MvPolynomial.eval v (terminalLinearForm a) = a ⬝ᵥ v := by
    simp [terminalLinearForm, dotProduct]
  have hzero := congrArg (MvPolynomial.eval (0 : α → K)) h
  have hz (v : α → K) : v ⬝ᵥ (0 : α → K) = 0 := by simp [dotProduct]
  simp only [map_add, MvPolynomial.eval_C, eval_form, hz, add_zero] at hzero
  funext i
  have hi := congrArg (MvPolynomial.eval (Pi.single i (1 : K))) h
  simp only [map_add, MvPolynomial.eval_C, eval_form] at hi
  rw [hzero] at hi
  have he := add_left_cancel hi
  simpa [dotProduct, Pi.single_apply, mul_ite] using he

end IncomingColumn

end SkewRestorationBash
