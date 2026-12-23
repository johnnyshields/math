/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.Funext
import SkewGluing.OrdinaryFold.Empty
import SkewRibbonPeriod.Aligned.Conormal.CapCut
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.EmptyRibbonCuts
import SkewRestorationBash.GlobalWholeQ
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# Energy of the two actual EMPTY strides

The argument uses the true nonwrapped period edges, including the positive raw at
residual phase zero. The adjacent and extreme strides have opposite seam scalars.
Their energies can be added before recovering any individual unit bit.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohRing CohField)
open SkewGluing MarkedInner

/-- A finite sum of squares in the physical rational-function field vanishes
only when each summand vanishes. The proof uses no choice of field order. -/
theorem empty_eq_zero_of_sum_squares {ι : Type*} [Fintype ι]
    (x : ι → CohField) (hx : ∑ i, (x i) ^ 2 = 0) : ∀ i, x i = 0 := by
  classical
  let f := algebraMap CohRing CohField
  choose a b hb he using fun i => IsFractionRing.div_surjective CohRing (x i)
  let D := ∏ j, b j
  have hD : f D ≠ 0 := by
    change f (∏ j, b j) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := CohField) (hb i)
  let c (i : ι) := (∏ j ∈ Finset.univ.erase i, b j) * a i
  have hc (i : ι) : f (c i) = f D * x i := by
    have hd : (∏ j ∈ Finset.univ.erase i, b j) * b i = D :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    change f ((∏ j ∈ Finset.univ.erase i, b j) * a i) = _
    rw [map_mul, ← he i, ← hd, map_mul f _ (b i), mul_assoc,
      mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (K := CohField) (hb i))]
  have hpoly : ∑ i, (c i) ^ 2 = 0 := by
    apply IsFractionRing.injective CohRing CohField
    change f (∑ i, (c i) ^ 2) = f 0
    simp only [map_sum, map_pow, map_zero, hc, mul_pow, ← Finset.mul_sum, hx, mul_zero]
  intro i
  have hi : c i = 0 := by
    apply MvPolynomial.funext
    intro u
    have hu := congrArg (MvPolynomial.eval u) hpoly
    simp only [map_sum, map_pow, map_zero] at hu
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
      (MvPolynomial.eval u (c j)))).mp hu i (Finset.mem_univ i)
    simpa only [map_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] using hsq
  have hz := hc i
  have hm : f D * x i = 0 := by simpa only [hi, map_zero] using hz.symm
  exact (mul_eq_zero.mp hm).resolve_left hD

section Energy

variable {d : ℕ}
local notation "PMat" => Matrix (Fin d) (Fin d) CohField

private def emptyLower (A : PMat) : Prop := ∀ i j, i < j → A i j = 0

private theorem empty_toeplitz_lower (c : ℕ → CohField) :
    emptyLower (Shields.toeplitzLower c d) := by
  intro i j hij
  rw [Shields.toeplitzLower_apply, ite_eq_right (show ¬ j.val ≤ i.val from not_le.mpr hij)]

private theorem empty_toeplitz_diag (c : ℕ → CohField) (i : Fin d) :
    Shields.toeplitzLower c d i i = c 0 := by simp

private theorem empty_shift_zero : ordinaryStrideShift CohField d 0 = (1 : PMat) := by
  ext i j
  simp [ordinaryStrideShift, Matrix.one_apply, Fin.ext_iff]

private theorem empty_shift_mul (q : ℕ) (X : PMat) (i j : Fin d) (h : q ≤ i.val) :
    (ordinaryStrideShift CohField d q * X) i j = X ⟨i.val - q, by
      have := i.isLt; omega⟩ j := by
  classical
  let k : Fin d := ⟨i.val - q, by have := i.isLt; omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    simp [ordinaryStrideShift, hk]
  · intro a _ ha
    have hne : i.val ≠ a.val + q := by
      intro hh
      apply ha
      apply Fin.ext
      change a.val = i.val - q
      omega
    simp [ordinaryStrideShift, hne]
  · simp

private theorem empty_shift_mul_of_lt (q : ℕ) (X : PMat) (i j : Fin d) (h : i.val < q) :
    (ordinaryStrideShift CohField d q * X) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hn : i.val ≠ k.val + q := by omega
  simp [ordinaryStrideShift, hn]

private theorem empty_shift_mul_lower (q : ℕ) (X : PMat)
    (hX : ∀ i j : Fin d, i.val + q < j.val → X i j = 0) :
    emptyLower (ordinaryStrideShift CohField d q * X) := by
  intro i j hij
  by_cases h : q ≤ i.val
  · rw [empty_shift_mul q X i j h]
    exact hX _ _ (by change i.val - q + q < j.val; exact (Nat.sub_add_cancel h).trans_lt hij)
  · exact empty_shift_mul_of_lt q X i j (Nat.lt_of_not_ge h)

/-- The pointwise energy at an actual projected stride, before summing over
origins. Both residue phases and both moving normalizers are retained. -/
theorem empty_edge_polarization (T Wm Wp Vm Vp Am Ap Bm Bp Sm Sp : PMat)
    (hWm : Commute T Wm) (hWp : Commute T Wp)
    (hVm : Commute T Vm) (hVp : Commute T Vp)
    (hNode : Bm + Bp = Am + Ap)
    (hEdge : pathEdge T Wm Am Bm + pathEdge T Wp Ap Bp =
      pathEdge T Vm Sm Sm + pathEdge T Vp Sp Sp)
    (hSelfA : tracePair T T Am Am + tracePair T T Ap Ap =
      tracePair T T Sm Sm + tracePair T T Sp Sp)
    (hSelfB : tracePair T T Bm Bm + tracePair T T Bp Bp =
      tracePair T T Sm Sm + tracePair T T Sp Sp) :
    tracePair T T (Bm - Am) (Bm - Am) = Matrix.trace (T * (Bm - Am) * (Wm - Wp)) := by
  let s := 2 * (tracePair T T Sm Sm + tracePair T T Sp Sp)
  have he : crossedEdgeTrace T T Wm Wm Am Bm + crossedEdgeTrace T T Wp Wp Ap Bp = s := by
    have ht := congrArg (fun X : PMat => Matrix.trace (T * X)) hEdge
    simp only [mul_add, Matrix.trace_add, trace_pathEdge _ _ _ _ _ hVm,
      trace_pathEdge _ _ _ _ _ hVp, sub_self, mul_zero, zero_mul,
      Matrix.trace_zero, add_zero] at ht
    unfold crossedEdgeTrace s
    linear_combination 2 * ht
  have hs : crossedSelfTrace T T Am Bm + crossedSelfTrace T T Ap Bp = s := by
    unfold crossedSelfTrace s
    linear_combination hSelfA + hSelfB
  have h := paired_crossed_polarization T T Wm Wp Wm Wp Am Ap Bm Bp s
    hWm hWp hWm hWp hNode he hs
  have h₂ : (2 : CohField) *
      (tracePair T T (Bm - Am) (Bm - Am) - Matrix.trace (T * (Bm - Am) * (Wm - Wp))) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left (by norm_num))

/-- The greatest actual positive upper offset would give a nonzero square sum with
zero right-hand side. The conclusion includes every adjacent physical origin. -/
private theorem empty_adjacent_lower {M : ℕ} (A : ℕ → PMat)
    (c : ℕ → ℕ → ℕ → CohField)
    (hConst : ∀ q, 0 < q → q < d → c 1 q 0 = 0)
    (hEnergy : ∀ j q, j + 1 < M → q < d →
      tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q)
        (A (j + 1) - A j) (A (j + 1) - A j) =
        Matrix.trace (ordinaryStrideShift CohField d q * (A (j + 1) - A j) *
          Shields.toeplitzLower (c 1 q) d)) :
    ∀ j, j + 1 < M → emptyLower (A (j + 1) - A j) := by
  classical
  let s := (Finset.range d).filter fun q =>
    ∃ j, j + 1 < M ∧ ∃ i k : Fin d, k.val = i.val + q ∧ (A (j + 1) - A j) i k ≠ 0
  intro j hj i k hik
  by_contra hn
  have hk := k.isLt
  have hq : k.val - i.val ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), j, hj, i, k, by omega, hn⟩
  let v := s.max' ⟨_, hq⟩
  have hv := Finset.max'_mem s (show s.Nonempty from ⟨_, hq⟩)
  change v ∈ s at hv
  have hvpos : 0 < v := by
    have hle : k.val - i.val ≤ v := Finset.le_max' s _ hq
    omega
  obtain ⟨hvd, l, hl, a, b, hab, hne⟩ := Finset.mem_filter.mp hv
  have hvd' := Finset.mem_range.mp hvd
  let X := A (l + 1) - A l
  let T := ordinaryStrideShift CohField d v
  have hbound (r u : Fin d) (hru : r.val + v < u.val) : X r u = 0 := by
    by_contra hnu
    have hu := u.isLt
    have hn' : u.val - r.val ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), l, hl, r, u, by omega, hnu⟩
    have hle : u.val - r.val ≤ v := Finset.le_max' s _ hn'
    omega
  have hL : emptyLower (T * X) := empty_shift_mul_lower v X hbound
  have he := hEnergy l v hl hvd'
  change tracePair T T X X = Matrix.trace (T * X * Shields.toeplitzLower (c 1 v) d) at he
  rw [tracePair_self_eq_sum_squares T X hL, trace_mul_lower _ _ hL (empty_toeplitz_lower _)] at he
  simp only [empty_toeplitz_diag, hConst v hvpos hvd', mul_zero, Finset.sum_const_zero] at he
  have hz := empty_eq_zero_of_sum_squares _ he b
  rw [empty_shift_mul v X b b (by omega)] at hz
  have hba : (⟨b.val - v, by have := b.isLt; omega⟩ : Fin d) = a :=
    Fin.ext (by change b.val - v = a.val; omega)
  rw [hba] at hz
  exact hne hz

/-- Adding the adjacent and endpoint zero-phase energies cancels the opposed seam
terms exactly. This proves stationarity before splitting the diagonal into positive
components and binary occupancy seats. The endpoint stride is valid even when `M = 2`. -/
private theorem empty_upper_stationary {M : ℕ} (A : ℕ → PMat) (hM : 2 ≤ M) (δ : CohField)
    (hLower : ∀ j, j + 1 < M → emptyLower (A (j + 1) - A j))
    (hAdj : ∀ j, j + 1 < M →
      (∑ i, ((A (j + 1) - A j) i i) ^ 2) = δ * Matrix.trace (A (j + 1) - A j))
    (hEnd : (∑ i, ((A (M - 1) - A 0) i i) ^ 2) =
      -δ * Matrix.trace (A (M - 1) - A 0)) :
    ∀ j < M, ∀ i k : Fin d, i ≤ k → A j i k = A 0 i k := by
  let L := M - 1
  have ht : (∑ j ∈ Finset.range L, Matrix.trace (A (j + 1) - A j)) =
      Matrix.trace (A L - A 0) := by
    simpa only [Matrix.trace_sub] using Finset.sum_range_sub (fun j => Matrix.trace (A j)) L
  have hs : (∑ j : Fin L, ∑ i, ((A (j.val + 1) - A j.val) i i) ^ 2) =
      δ * Matrix.trace (A L - A 0) := by
    let f (j : ℕ) : CohField := ∑ i : Fin d, ((A (j + 1) - A j) i i) ^ 2
    change (∑ j : Fin L, f j.val) = _
    rw [Fin.sum_univ_eq_sum_range f, ← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact hAdj j (by have := Finset.mem_range.mp hj; omega)
  let x : (Fin L × Fin d) ⊕ Fin d → CohField :=
    Sum.elim (fun z => (A (z.1.val + 1) - A z.1.val) z.2 z.2) (fun i => (A L - A 0) i i)
  have hs' : ∑ z, (x z) ^ 2 = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ j : Fin L, ∑ i, ((A (j.val + 1) - A j.val) i i) ^ 2) +
      (∑ i, ((A L - A 0) i i) ^ 2) = 0
    rw [hs, hEnd, neg_mul, add_neg_cancel]
  have hz := empty_eq_zero_of_sum_squares x hs'
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => rfl
  | succ j ih =>
    intro hj i k hik
    have he : (A (j + 1) - A j) i k = 0 := by
      rcases lt_or_eq_of_le hik with hlt | rfl
      · exact hLower j hj i k hlt
      · exact hz (Sum.inl (⟨j, by omega⟩, i))
    exact (sub_eq_zero.mp he).trans (ih (by omega) i k hik)

end Energy

section Physical

variable {n M p : ℕ}
local notation "Whole" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField
local notation "Private" => Matrix (Fin (p - 1)) (Fin (p - 1)) CohField
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private structure EmptyEnergyRead (n M p : ℕ) where
  diagram : Diagram
  top : (cellProfile diagram).2.xi 0 = ((n + 1 : ℕ) : ℤ)
  cuts : EmptyRibbonGridCuts diagram M p

private noncomputable def EmptyEnergyRead.Q (S : EmptyEnergyRead n M p) : Whole :=
  emptyRibbonPhysicalQ S.diagram S.top

private theorem empty_window_bound (hSize : M * p = n + 1) {j : ℕ} (hj : j < M)
    (hp : 2 ≤ p) : j * p + 1 + (p - 1) ≤ n + 1 := by
  have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul, hSize] at h
  omega

private noncomputable def empty_private (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) (j : ℕ) : Private :=
  if hj : j < M then
    S.Q.submatrix (strideWindow (empty_window_bound hSize hj hp))
      (strideWindow (empty_window_bound hSize hj hp))
  else 0

private theorem empty_private_eq (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j : ℕ} (hj : j < M) :
    empty_private S hSize hp j =
      S.Q.submatrix (strideWindow (empty_window_bound hSize hj hp))
        (strideWindow (empty_window_bound hSize hj hp)) := by
  unfold empty_private
  rw [dite_eq_left hj]

private theorem empty_square_flags (S : EmptyEnergyRead n M p)
    {L : ℕ} (hcut : HasPhysicalSquareCutBefore S.diagram L) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile S.diagram).2 S.top i).val)
      (fun i => (wholeProperCols (cellProfile S.diagram).2 S.top i).val) L := by
  let P := (cellProfile S.diagram).2
  let D := SkewAreaInduction.profileBetaDiagram P
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast D i
  have hc := SkewCoframeRigidity.Coframe.colPos_cast D i
  change ((SkewCoframeRigidity.Coframe.rowPos D i : ℕ) : ℤ) =
    wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change ((SkewCoframeRigidity.Coframe.colPos D i : ℕ) : ℤ) =
    wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  have hr' : (wholeProperRows P S.top i).val = SkewCoframeRigidity.Coframe.rowPos D i := by
    exact_mod_cast (whole_proper_row_int P S.top i).trans hr.symm
  have hc' : (wholeProperCols P S.top i).val = SkewCoframeRigidity.Coframe.colPos D i := by
    exact_mod_cast (whole_proper_col_int P S.top i).trans hc.symm
  change (wholeProperRows P S.top i).val < L ↔ (wholeProperCols P S.top i).val < L
  rw [hr', hc']
  exact hcut i
private theorem empty_phys_q_cut (S : EmptyEnergyRead n M p)
    {L : ℕ} (hcut : HasPhysicalSquareCutBefore S.diagram L) : ordinarySeatCut S.Q L := by
  let P := (cellProfile S.diagram).2
  let row := wholeProperRows P S.top
  let col := wholeProperCols P S.top
  let B := wholeProperInverse P
  exact ordinary_normalized_cut_of_square_flags row col B (whole_proper_inverse_laws P S.top).2 L
    (empty_square_flags S hcut) _
    (embedded_creation_coefficient_zero row col B (whole_proper_cols_ne_zero P S.top))

private theorem empty_physical_split (S : EmptyEnergyRead n M p)
    (hp : 2 ≤ p) {j : ℕ} (hj : j < M) :
    ordinarySeatCut S.Q (j * p + 1) ∧ ordinarySeatCut S.Q (j * p + 1 + (p - 1)) := by
  have h : j * p + 1 + (p - 1) = (j + 1) * p := by rw [Nat.add_mul, one_mul]; omega
  refine ⟨empty_phys_q_cut S (S.cuts.2 j hj), ?_⟩
  rw [h]
  exact empty_phys_q_cut S (S.cuts.1 (j + 1) (by omega) (Nat.succ_le_of_lt hj))

private theorem empty_low_project (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j q : ℕ} (hj : j < M)
    (hq : q < p - 1) (hpos : 0 < q) :
    let h := empty_window_bound hSize hj hp
    let A := empty_private S hSize hp j
    let u : Fin (n + 1) := ⟨q, by have := empty_window_bound hSize hj hp; omega⟩
    (matrixDerivative (rawLetterDerivation q) S.Q).submatrix (strideWindow h) (strideWindow h) =
      pathEdge (ordinaryStrideShift CohField (p - 1) q)
        (Shields.toeplitzLower (columnCoefficients (S.Q *ᵥ Pi.single u 1)) (p - 1)) A A := by
  intro h A u
  dsimp only [A]
  rw [empty_private_eq S hSize hp hj]
  let P := (cellProfile S.diagram).2
  obtain ⟨hl, hr⟩ := empty_physical_split S hp hj
  have h' : j * p + 1 + 0 + (p - 1) ≤ n + 1 := by simpa only [add_zero] using h
  have he := ordinary_stride_project_embedded_derivative
    (wholeProperRows P S.top) (wholeProperCols P S.top) (wholeProperInverse P)
    (whole_proper_cols_ne_zero P S.top) u hpos
    (whole_proper_inverse_laws P S.top).1 (whole_proper_inverse_laws P S.top).2
    q h h' (show u.val = 0 + q by simp [u])
    (fun k i hk => hl k _ hk (by change j * p + 1 ≤ j * p + 1 + i.val; omega))
    (fun i k hk => hr _ k (by change j * p + 1 + 0 + i.val < _; have := i.isLt; omega)
      (by simpa only [add_zero] using hk))
    (fun _ hk => (Nat.not_lt_zero _ hk).elim)
  change (matrixDerivative (rawLetterDerivation q) S.Q).submatrix
      (strideWindow h) (strideWindow h) =
    pathEdge (ordinaryStrideShift CohField (p - 1) q)
      (Shields.toeplitzLower
        (fun r => columnCoefficients (S.Q *ᵥ Pi.single u 1) (0 + r)) (p - 1))
      (S.Q.submatrix (strideWindow h) (strideWindow h))
      (S.Q.submatrix (strideWindow h) (strideWindow h)) at he
  simp only [Nat.zero_add] at he
  exact he

private theorem empty_toeplitz_commutes_shift (c : ℕ → CohField) (q : ℕ) :
    Commute (ordinaryStrideShift CohField (p - 1) q) (Shields.toeplitzLower c (p - 1)) := by
  let a : ℕ → CohField := fun k => if k = q then 1 else 0
  have h : ordinaryStrideShift CohField (p - 1) q = Shields.toeplitzLower a (p - 1) := by
    apply Matrix.ext
    intro i j
    by_cases hij : j.val ≤ i.val
    · have he : i.val = j.val + q ↔ i.val - j.val = q := by omega
      simp [ordinaryStrideShift, a, hij, he]
    · have he : i.val ≠ j.val + q := by omega
      simp [ordinaryStrideShift, a, hij, he]
  rw [h]
  change _ * _ = _ * _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun i => c (k - i) * a i) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show k + 1 - 1 - i = k - i from by omega, show k - (k - i) = i from by omega, mul_comm]

private theorem empty_same_slot_trace (S U F G : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p)
    (hWhole : S.Q + U.Q = F.Q + G.Q) {j q v : ℕ} (hj : j < M)
    (hq : q < p - 1) (hpos : 0 < q) :
    let T := ordinaryStrideShift CohField (p - 1) q
    let V := ordinaryStrideShift CohField (p - 1) v
    let A := empty_private S hSize hp j
    let B := empty_private U hSize hp j
    let C := empty_private F hSize hp j
    let D := empty_private G hSize hp j
    tracePair V T A A + tracePair V T B B = tracePair V T C C + tracePair V T D D := by
  intro T V A B C D
  let w := strideWindow (empty_window_bound hSize hj hp)
  have hd := congrArg (fun X : Whole =>
    (matrixDerivative (rawLetterDerivation q) X).submatrix w w) hWhole
  have hm (X Y : Whole) :
      matrixDerivative (rawLetterDerivation q) (X + Y) =
        matrixDerivative (rawLetterDerivation q) X +
          matrixDerivative (rawLetterDerivation q) Y := by
    apply Matrix.ext
    intro i k
    exact map_add (rawLetterDerivation q) (X i k) (Y i k)
  rw [hm, hm] at hd
  change (matrixDerivative (rawLetterDerivation q) S.Q).submatrix w w +
    (matrixDerivative (rawLetterDerivation q) U.Q).submatrix w w =
      (matrixDerivative (rawLetterDerivation q) F.Q).submatrix w w +
      (matrixDerivative (rawLetterDerivation q) G.Q).submatrix w w at hd
  rw [empty_low_project S hSize hp hj hq hpos, empty_low_project U hSize hp hj hq hpos,
    empty_low_project F hSize hp hj hq hpos, empty_low_project G hSize hp hj hq hpos] at hd
  have ht := congrArg (fun X : Private => Matrix.trace (V * X)) hd
  simp only [mul_add, Matrix.trace_add] at ht
  have htrace (c : ℕ → CohField) (X : Private) :
      Matrix.trace (V * pathEdge (ordinaryStrideShift CohField (p - 1) q)
        (Shields.toeplitzLower c (p - 1)) X X) =
        tracePair V (ordinaryStrideShift CohField (p - 1) q) X X := by
    rw [trace_pathEdge V _ _ X X (empty_toeplitz_commutes_shift c v)]
    simp only [sub_self, mul_zero, zero_mul, Matrix.trace_zero, add_zero]
  simpa only [T, A, B, C, D, htrace] using ht

private theorem empty_phys_toeplitz_cut (c : ℕ → CohField) (L : ℕ) :
    ordinarySeatCut (Shields.toeplitzLower c (n + 1)) L := by
  intro i j hi hj
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

private theorem empty_phys_product_cut (A B : Whole) {L : ℕ}
    (hA : ordinarySeatCut A L) (hB : ordinarySeatCut B L) : ordinarySeatCut (A * B) L := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < L
  · rw [hB k j hk hj, mul_zero]
  · rw [hA i k hi (by omega), zero_mul]

private theorem empty_phys_raw_window (c : ℕ → CohField) {a d : ℕ}
    (h : a + d ≤ n + 1) :
    (Shields.toeplitzLower c (n + 1)).submatrix (strideWindow h) (strideWindow h) =
      Shields.toeplitzLower c d := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then c ((a + i.val) - (a + j.val)) else 0) = _
  have he : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hs : (a + i.val) - (a + j.val) = i.val - j.val := by omega
  simp only [he, hs]

private theorem empty_low_contract (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j : ℕ} (hj : j < M) :
    let A := empty_private S hSize hp j
    A * Shields.toeplitzLower physicalLetters (p - 1) * A = -A := by
  intro A
  let P := (cellProfile S.diagram).2
  let H := physicalRawMatrix (n + 1)
  let Q := S.Q
  have hs : Q * H * Q = -Q := by
    let u : Fin (n + 1) := ⟨1, by have := empty_window_bound hSize hj hp; omega⟩
    exact (physical_embedded_inverse_identities (wholeProperRows P S.top)
      (wholeProperCols P S.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P S.top)
      u (by change 0 < 1; decide) (whole_proper_inverse_laws P S.top).1
      (whole_proper_inverse_laws P S.top).2).2.2.2.1
  let h := empty_window_bound hSize hj hp
  obtain ⟨hl, hr⟩ := empty_physical_split S hp hj
  have hr' : ordinarySeatCut (Q * H) (j * p + 1 + (p - 1)) :=
    empty_phys_product_cut Q H hr (empty_phys_toeplitz_cut physicalLetters _)
  have he := congrArg (fun X : Whole => X.submatrix (strideWindow h) (strideWindow h)) hs
  rw [ordinary_window_product (Q * H) Q h hr' hl,
    ordinary_window_product Q H h hr (empty_phys_toeplitz_cut physicalLetters _)] at he
  change Q.submatrix (strideWindow h) (strideWindow h) *
      (Shields.toeplitzLower physicalLetters (n + 1)).submatrix (strideWindow h) (strideWindow h) *
      Q.submatrix (strideWindow h) (strideWindow h) =
        -(Q.submatrix (strideWindow h) (strideWindow h)) at he
  rw [empty_phys_raw_window] at he
  simpa only [A, empty_private_eq S hSize hp hj] using he

private theorem empty_raw_shift_sum (d : ℕ) :
    Shields.toeplitzLower physicalLetters d =
      ∑ q ∈ Finset.range d, physicalLetters q • ordinaryStrideShift CohField d q := by
  apply Matrix.ext
  intro i j
  simp only [Shields.toeplitzLower_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ordinaryStrideShift, Matrix.of_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, Finset.sum_eq_single (i.val - j.val)]
    · rw [ite_eq_left (by omega), mul_one]
    · intro q _ hq
      rw [ite_eq_right (by omega), mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt i.isLt))).elim
  · rw [ite_eq_right hij]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (by omega), mul_zero]

private theorem empty_zero_self (S U F G : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p)
    (hWhole : S.Q + U.Q = F.Q + G.Q) {j : ℕ} (hj : j < M) :
    let T := ordinaryStrideShift CohField (p - 1) 0
    let A := empty_private S hSize hp j
    let B := empty_private U hSize hp j
    let C := empty_private F hSize hp j
    let D := empty_private G hSize hp j
    tracePair T T A A + tracePair T T B B = tracePair T T C C + tracePair T T D D := by
  intro T A B C D
  have hAB : A + B = C + D := by
    simp only [A, B, C, D, empty_private_eq _ hSize hp hj]
    exact congrArg (fun X : Whole => X.submatrix (strideWindow (empty_window_bound hSize hj hp))
      (strideWindow (empty_window_bound hSize hj hp))) hWhole
  let E (q : ℕ) (X : Private) := Matrix.trace (X * ordinaryStrideShift CohField (p - 1) q * X)
  have hpos (q : ℕ) (hq : q < p - 1) (h0 : 0 < q) :
      E q A + E q B = E q C + E q D := by
    have ht := empty_same_slot_trace S U F G hSize hp hWhole (v := 0) hj hq h0
    simpa only [A, B, C, D, E, tracePair, empty_shift_zero, one_mul] using ht
  have hsum (X : Private) (hc : X * Shields.toeplitzLower physicalLetters (p - 1) * X = -X) :
      (∑ q ∈ Finset.range (p - 1), physicalLetters q * E q X) = -Matrix.trace X := by
    have ht := congrArg Matrix.trace hc
    rw [empty_raw_shift_sum] at ht
    simpa only [E, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul] using ht
  have h1 := hsum A (empty_low_contract S hSize hp hj)
  have h2 := hsum B (empty_low_contract U hSize hp hj)
  have h3 := hsum C (empty_low_contract F hSize hp hj)
  have h4 := hsum D (empty_low_contract G hSize hp hj)
  have hneg := congrArg Matrix.trace hAB
  simp only [Matrix.trace_add] at hneg
  have htot : (∑ q ∈ Finset.range (p - 1), physicalLetters q * (E q A + E q B)) =
      ∑ q ∈ Finset.range (p - 1), physicalLetters q * (E q C + E q D) := by
    simp only [mul_add, Finset.sum_add_distrib, h1, h2, h3, h4]
    linear_combination -hneg
  have hr : p - 1 = (p - 2) + 1 := by omega
  rw [hr, Finset.sum_range_succ', Finset.sum_range_succ'] at htot
  have hrest : (∑ q ∈ Finset.range (p - 2), physicalLetters (q + 1) * (E (q + 1) A +
        E (q + 1) B)) =
      ∑ q ∈ Finset.range (p - 2), physicalLetters (q + 1) * (E (q + 1) C + E (q + 1) D) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hpos _ (by have := Finset.mem_range.mp hq; omega) (by omega)]
  rw [hrest, show physicalLetters 0 = 1 by rfl, one_mul, one_mul] at htot
  have hz := add_left_cancel htot
  simpa only [E, T, tracePair, empty_shift_zero, one_mul] using hz

private theorem empty_driver_bound (hSize : M * p = n + 1) {t q : ℕ} (ht : t < M)
    (hp : 2 ≤ p) (hq : q < p - 1) : t * p + q < n + 1 := by
  have h := empty_window_bound hSize ht hp
  omega

private noncomputable def empty_connection (S : EmptyEnergyRead n M p) (t q r : ℕ) :
    CohField :=
  if hu : t * p + q < n + 1 then
    columnCoefficients (S.Q *ᵥ Pi.single (⟨t * p + q, hu⟩ : Fin (n + 1)) 1) (t * p + r)
  else 0

private theorem empty_edge_project (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j t q : ℕ}
    (ht : 0 < t) (hj : j + t < M) (hq : q < p - 1) :
    let wl := strideWindow (empty_window_bound hSize (show j < M by omega) hp)
    let wr := strideWindow (empty_window_bound hSize hj hp)
    (matrixDerivative (rawLetterDerivation (t * p + q)) S.Q).submatrix wr wl =
      pathEdge (ordinaryStrideShift CohField (p - 1) q)
        (Shields.toeplitzLower (empty_connection S t q) (p - 1))
        (empty_private S hSize hp j) (empty_private S hSize hp (j + t)) := by
  intro wl wr
  rw [empty_private_eq S hSize hp (show j < M by omega), empty_private_eq S hSize hp hj]
  have he := empty_ribbon_projected_stride hSize hp S.top S.cuts ht hj hq
  dsimp only at he
  have hdisp : j * p + 1 + t * p = (j + t) * p + 1 := by rw [Nat.add_mul]; omega
  have hwr (h : j * p + 1 + t * p + (p - 1) ≤ n + 1) :
      strideWindow h = wr := by
    funext i
    apply Fin.ext
    change j * p + 1 + t * p + i.val = (j + t) * p + 1 + i.val
    rw [hdisp]
  have huw : t * p + q < n + 1 := empty_driver_bound hSize (by omega) hp hq
  simp only [hwr] at he
  have hConn : empty_connection S t q = fun r =>
      columnCoefficients
        (S.Q *ᵥ Pi.single (⟨t * p + q, huw⟩ : Fin (n + 1)) 1) (t * p + r) := by
    funext r
    exact dite_eq_left huw
  rw [hConn]
  exact he

private noncomputable def empty_grid_bit (S : EmptyEnergyRead n M p) (x : ℕ) : CohField :=
  if x ∈ SkewCoframeRigidity.Coframe.rowSet
    (SkewAreaInduction.profileBetaDiagram (cellProfile S.diagram).2) then 1 else 0

private theorem empty_grid_bit_eq (S : EmptyEnergyRead n M p) (x : ℕ) :
    empty_grid_bit S x =
      if ∃ i, (wholeProperRows (cellProfile S.diagram).2 S.top i).val = x then 1 else 0 := by
  have he :
      (x ∈ SkewCoframeRigidity.Coframe.rowSet
        (SkewAreaInduction.profileBetaDiagram (cellProfile S.diagram).2)) ↔
      ∃ i, (wholeProperRows (cellProfile S.diagram).2 S.top i).val = x := by
    let P := (cellProfile S.diagram).2
    let B := SkewAreaInduction.profileBetaDiagram P
    have hpos (i : Fin (cellProfile S.diagram).1) :
        (wholeProperRows P S.top i).val = SkewCoframeRigidity.Coframe.rowPos B i := by
      have h := SkewCoframeRigidity.Coframe.rowPos_cast B i
      change ((SkewCoframeRigidity.Coframe.rowPos B i : ℕ) : ℤ) =
        wholeProperRowFlags P i - P.zeta (Fin.last _) at h
      rw [P.zeta_last, sub_zero] at h
      exact_mod_cast (whole_proper_row_int P S.top i).trans h.symm
    change x ∈ SkewCoframeRigidity.Coframe.rowSet B ↔
      ∃ i, (wholeProperRows P S.top i).val = x
    simp only [SkewCoframeRigidity.Coframe.rowSet, Finset.mem_image, Finset.mem_univ, true_and]
    exact exists_congr fun i => by rw [hpos i]
  unfold empty_grid_bit
  simp only [he]

private theorem empty_driver_scalar (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {t q : ℕ}
    (ht : 0 < t) (htM : t < M) (hq : q < p - 1) :
    empty_connection S t q 0 = if q = 0 then -empty_grid_bit S (t * p) else 0 := by
  let u : Fin (n + 1) := ⟨t * p + q, empty_driver_bound hSize htM hp hq⟩
  have h := empty_ribbon_driver_constant hp S.cuts S.top ht htM u rfl
  have hConn : empty_connection S t q 0 =
      columnCoefficients (S.Q *ᵥ Pi.single u 1) (t * p + 0) := by
    exact dite_eq_left (empty_driver_bound hSize htM hp hq)
  rw [hConn, add_zero, empty_grid_bit_eq S (t * p)]
  exact h

private theorem empty_actual_edge_energy (S U F G : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p)
    (hWhole : S.Q + U.Q = F.Q + G.Q)
    (hF : ∀ j < M, empty_private F hSize hp j = empty_private F hSize hp 0)
    (hG : ∀ j < M, empty_private G hSize hp j = empty_private G hSize hp 0)
    {j t q : ℕ} (ht : 0 < t) (hj : j + t < M) (hq : q < p - 1) :
    let T := ordinaryStrideShift CohField (p - 1) q
    let X := empty_private S hSize hp (j + t) - empty_private S hSize hp j
    tracePair T T X X = Matrix.trace (T * X *
      Shields.toeplitzLower (fun r => empty_connection S t q r - empty_connection U t q r)
        (p - 1)) := by
  intro T X
  have hplace : j < M := by omega
  let wl := strideWindow (empty_window_bound hSize hplace hp)
  let wr := strideWindow (empty_window_bound hSize hj hp)
  let W (R : EmptyEnergyRead n M p) :=
    Shields.toeplitzLower (empty_connection R t q) (p - 1)
  let A (R : EmptyEnergyRead n M p) := empty_private R hSize hp j
  let B (R : EmptyEnergyRead n M p) := empty_private R hSize hp (j + t)
  let C (R : EmptyEnergyRead n M p) := empty_private R hSize hp 0
  have hm (X Y : Whole) : matrixDerivative (rawLetterDerivation (t * p + q)) (X + Y) =
      matrixDerivative (rawLetterDerivation (t * p + q)) X +
        matrixDerivative (rawLetterDerivation (t * p + q)) Y := by
    apply Matrix.ext
    intro i k
    exact map_add (rawLetterDerivation (t * p + q)) (X i k) (Y i k)
  have he := congrArg (fun Y : Whole =>
      (matrixDerivative (rawLetterDerivation (t * p + q)) Y).submatrix wr wl) hWhole
  rw [hm, hm] at he
  change (matrixDerivative (rawLetterDerivation (t * p + q)) S.Q).submatrix wr wl +
    (matrixDerivative (rawLetterDerivation (t * p + q)) U.Q).submatrix wr wl =
      (matrixDerivative (rawLetterDerivation (t * p + q)) F.Q).submatrix wr wl +
      (matrixDerivative (rawLetterDerivation (t * p + q)) G.Q).submatrix wr wl at he
  rw [empty_edge_project S hSize hp ht hj hq, empty_edge_project U hSize hp ht hj hq,
    empty_edge_project F hSize hp ht hj hq, empty_edge_project G hSize hp ht hj hq,
    hF _ hplace, hF _ hj, hG _ hplace, hG _ hj] at he
  have hn (k : ℕ) (hk : k < M) :
      empty_private S hSize hp k + empty_private U hSize hp k =
        C F + C G := by
    dsimp only [C]
    rw [← hF k hk, ← hG k hk]
    simp only [empty_private_eq _ hSize hp hk]
    let w := strideWindow (empty_window_bound hSize hk hp)
    exact congrArg (fun Y : Whole => Y.submatrix w w) hWhole
  have hs (k : ℕ) (hk : k < M) :
      tracePair T T (empty_private S hSize hp k) (empty_private S hSize hp k) +
        tracePair T T (empty_private U hSize hp k) (empty_private U hSize hp k) =
        tracePair T T (C F) (C F) + tracePair T T (C G) (C G) := by
    by_cases hq0 : q = 0
    · simpa only [T, C, hq0, hF k hk, hG k hk] using
        empty_zero_self S U F G hSize hp hWhole hk
    · simpa only [T, C, hF k hk, hG k hk] using
        empty_same_slot_trace S U F G hSize hp hWhole (v := q) hk hq
          (Nat.pos_of_ne_zero hq0)
  have hh := empty_edge_polarization T (W S) (W U) (W F) (W G)
    (A S) (A U) (B S) (B U) (C F) (C G)
    (empty_toeplitz_commutes_shift _ _) (empty_toeplitz_commutes_shift _ _)
    (empty_toeplitz_commutes_shift _ _) (empty_toeplitz_commutes_shift _ _)
    ((hn _ hj).trans (hn _ hplace).symm) he (hs _ hplace) (hs _ hj)
  have hdiff : W S - W U =
      Shields.toeplitzLower (fun r => empty_connection S t q r - empty_connection U t q r)
        (p - 1) := by
    apply Matrix.ext
    intro i k
    by_cases h : k.val ≤ i.val <;>
      simp [W, Shields.toeplitzLower_apply, h]
  rw [hdiff] at hh
  exact hh

private theorem empty_grid_bit_rotate (S U : EmptyEnergyRead n M p)
    (hMirror : U.diagram = rotate S.diagram) (hConn : IsConnectedSkew S.diagram)
    (hSpan : span S.diagram = M * p) {t : ℕ} (ht : 0 < t) (htM : t < M) :
    empty_grid_bit U (t * p) = empty_grid_bit S ((M - t) * p) := by
  have ha : t * p ≤ span S.diagram := by rw [hSpan]; exact Nat.mul_le_mul_right _ htM.le
  have hb : span S.diagram - t * p = (M - t) * p := by rw [hSpan, Nat.sub_mul]
  have hc := physical_singleton_row_flag_rotate S.diagram hConn ha
    (by rw [hb]; exact S.cuts.1 (M - t) (by omega) (by omega))
    (by rw [hb]; exact S.cuts.2 (M - t) (by omega))
  rw [hb] at hc
  have he :
      (t * p ∈ SkewCoframeRigidity.Coframe.rowSet
        (SkewAreaInduction.profileBetaDiagram (cellProfile U.diagram).2)) ↔
      ((M - t) * p ∈ SkewCoframeRigidity.Coframe.rowSet
        (SkewAreaInduction.profileBetaDiagram (cellProfile S.diagram).2)) := by
    have hflag := congrArg (fun Z : Diagram => t * p ∈ SkewCoframeRigidity.Coframe.rowSet
      (SkewAreaInduction.profileBetaDiagram (cellProfile Z).2)) hMirror
    change (t * p ∈ SkewCoframeRigidity.Coframe.rowSet
      (SkewAreaInduction.profileBetaDiagram (cellProfile U.diagram).2)) = _ at hflag
    rw [hflag]
    exact hc
  unfold empty_grid_bit
  by_cases ht' : t * p ∈ SkewCoframeRigidity.Coframe.rowSet
      (SkewAreaInduction.profileBetaDiagram (cellProfile U.diagram).2)
  · rw [ite_eq_left ht', ite_eq_left (he.mp ht')]
  · rw [ite_eq_right ht', ite_eq_right (he.not.mp ht')]

private theorem empty_zero_edge_diagonal {X : Private} (c : ℕ → CohField)
    (hLower : emptyLower X)
    (h : tracePair (ordinaryStrideShift CohField (p - 1) 0)
      (ordinaryStrideShift CohField (p - 1) 0) X X =
        Matrix.trace (ordinaryStrideShift CohField (p - 1) 0 * X *
          Shields.toeplitzLower c (p - 1))) :
    (∑ i, (X i i) ^ 2) = c 0 * Matrix.trace X := by
  have hl : ∀ i j : Fin (p - 1), i < j → ((1 : Private) * X) i j = 0 :=
    fun i j hij => by rw [one_mul]; exact hLower i j hij
  rw [empty_shift_zero, tracePair_self_eq_sum_squares (1 : Private) X hl] at h
  simp only [one_mul] at h
  rw [trace_mul_lower _ _ hLower (empty_toeplitz_lower _)] at h
  rw [Matrix.trace, Finset.mul_sum]
  simpa only [Matrix.diag_apply, empty_toeplitz_diag, mul_comm (c 0)] using h

private theorem empty_actual_upper_stationary (S U F G : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hMirror : U.diagram = rotate S.diagram) (hConn : IsConnectedSkew S.diagram)
    (hSpan : span S.diagram = M * p)
    (hWhole : S.Q + U.Q = F.Q + G.Q)
    (hF : ∀ j < M, empty_private F hSize hp j = empty_private F hSize hp 0)
    (hG : ∀ j < M, empty_private G hSize hp j = empty_private G hSize hp 0) :
    ∀ j < M, ∀ i k : Fin (p - 1), i ≤ k →
      empty_private S hSize hp j i k = empty_private S hSize hp 0 i k := by
  let A := empty_private S hSize hp
  let c (t q r : ℕ) := empty_connection S t q r - empty_connection U t q r
  have hEnergy (j t q : ℕ) (ht : 0 < t) (hj : j + t < M) (hq : q < p - 1) :=
    empty_actual_edge_energy S U F G hSize hp hWhole hF hG ht hj hq
  have hLower : ∀ j, j + 1 < M → emptyLower (A (j + 1) - A j) := by
    refine empty_adjacent_lower A c (fun q hq hqd => ?_)
      (fun j q hj hq => hEnergy j 1 q (by decide) hj hq)
    simp only [c, empty_driver_scalar _ hSize hp (by decide : 0 < 1)
      (show 1 < M by omega) hqd, ite_eq_right (Nat.ne_of_gt hq), sub_self]
  have hStrict : ∀ j < M, ∀ i k : Fin (p - 1), i < k → A j i k = A 0 i k := by
    intro j
    induction j with
    | zero => exact fun _ _ _ _ => rfl
    | succ j ih =>
      intro hj i k hik
      exact (sub_eq_zero.mp (hLower j hj i k hik)).trans (ih (by omega) i k hik)
  have hLast : emptyLower (A (M - 1) - A 0) :=
    fun i k hik => sub_eq_zero.mpr (hStrict _ (by omega) i k hik)
  have hq0 : 0 < p - 1 := by omega
  have hOne : 1 < M := by omega
  have hLast₀ : 0 < M - 1 := by omega
  have hLastM : M - 1 < M := by omega
  have hOpp : c (M - 1) 0 0 = -c 1 0 0 := by
    have he₁ := empty_grid_bit_rotate S U hMirror hConn hSpan (t := 1) (by decide) hOne
    have he₂ := empty_grid_bit_rotate S U hMirror hConn hSpan (t := M - 1) hLast₀ hLastM
    rw [show M - (M - 1) = 1 by omega] at he₂
    unfold c
    simp only [empty_driver_scalar _ hSize hp (by decide : 0 < 1) hOne hq0,
      empty_driver_scalar _ hSize hp hLast₀ hLastM hq0, ite_true]
    rw [he₁, he₂]
    ring
  refine empty_upper_stationary A hM (c 1 0 0) hLower (fun j hj => ?_) ?_
  · exact empty_zero_edge_diagonal (c 1 0) (hLower j hj) (hEnergy j 1 0 (by decide) hj hq0)
  · have hji : 0 + (M - 1) < M := by omega
    let T : Private := ordinaryStrideShift CohField (p - 1) 0
    let X : Private := A (M - 1) - A 0
    have he₀ : tracePair T T X X =
        Matrix.trace (T * X * Shields.toeplitzLower (c (M - 1) 0) (p - 1)) := by
      simpa only [T, X, A, c, zero_add] using hEnergy 0 (M - 1) 0 hLast₀ hji hq0
    have he : (∑ i : Fin (p - 1), (X i i) ^ 2) =
        c (M - 1) 0 0 * Matrix.trace X := empty_zero_edge_diagonal (c (M - 1) 0) hLast he₀
    rw [hOpp] at he
    exact he

private theorem empty_whole_q_eq (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top) :
    (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized = emptyRibbonPhysicalQ D hD := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  have he := (physical_coframe_cap_of_embeddings_preserves rows cols B
    (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P hD i hi)
    (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero P hD i hi)
    (whole_proper_inverse_laws P hD).1 (whole_proper_inverse_laws P hD).2).2.2
  change (wholePhysicalCoframeCap P hD).negativeInverse = embeddedNegativeInverse rows cols B at he
  let U := wholePhysicalCoframeCap P hD
  have hg : U.gauge = toeplitzGaugeUnit (n + 1) (embedded_creation_coefficient_zero rows cols B
      (whole_proper_cols_ne_zero P hD)) := by
    apply Units.ext
    change Shields.toeplitzLower
      (columnCoefficients (creationColumn U.negativeInverse (physicalRawMatrix (n + 1))
        (Pi.single 0 1))) (n + 1) = _
    rw [show U.negativeInverse = _ from he]; rfl
  change normalizedInverse U.gauge U.negativeInverse = _
  rw [hg, show U.negativeInverse = _ from he]; rfl

private theorem empty_cap_congr {P P' : SkewGluing.AnyProfile} (e : P = P')
    (h : P.2.xi 0 = Top) (h' : P'.2.xi 0 = Top) :
    (wholePhysicalCoframeCap P.2 h).normalized =
      (wholePhysicalCoframeCap P'.2 h').normalized := by
  subst P'
  rfl

private theorem empty_original_q_sum {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = Top) (hHT : (cellProfile H).2.xi 0 = Top)
    (hFR : (cellProfile (rotate F)).2.xi 0 = Top) (hHR : (cellProfile (rotate H)).2.xi 0 = Top) :
    emptyRibbonPhysicalQ H hHT + emptyRibbonPhysicalQ (rotate H) hHR =
      emptyRibbonPhysicalQ F hFT + emptyRibbonPhysicalQ (rotate F) hFR := by
  have hs' : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hs
  have he := whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 hFT hHT hs'
  have hf := empty_cap_congr (cellProfile_rotate hF).symm
    ((profile_rotate_top (cellProfile F).2).trans hFT) hFR
  have hh := empty_cap_congr (cellProfile_rotate hH).symm
    ((profile_rotate_top (cellProfile H).2).trans hHT) hHR
  rw [hf, hh, empty_whole_q_eq F hFT, empty_whole_q_eq H hHT,
    empty_whole_q_eq (rotate F) hFR, empty_whole_q_eq (rotate H) hHR] at he
  exact he.symm


private theorem empty_native_entry {I C : Type*} [Fintype I] [Fintype C] {N : ℕ}
    (rows : I ↪ Fin N) (cols : C ↪ Fin N) (B : Matrix C I CohField) (c : C) (r : I) :
    embeddedNegativeInverse rows cols B (cols c) (rows r) = -B c r := by
  classical
  let idN : Matrix (Fin N) (Fin N) CohField := 1
  change (-( (idN.submatrix cols id).transpose * B * idN.submatrix rows id))
    (cols c) (rows r) = _
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · change -(idN (cols c) (cols c) * B c r * idN (rows r) (rows r)) = -B c r
      rw [show idN (cols c) (cols c) = 1 from Matrix.one_apply_eq (cols c),
        show idN (rows r) (rows r) = 1 from Matrix.one_apply_eq (rows r), one_mul, mul_one]
    · intro k _ hk
      have hn : cols k ≠ cols c := fun h => hk (cols.injective h)
      change idN (cols k) (cols c) * B k r = 0
      rw [show idN (cols k) (cols c) = 0 from Matrix.one_apply_ne hn, zero_mul]
    · simp
  · intro i _ hi
    have hn : rows i ≠ rows r := fun h => hi (rows.injective h)
    change (((idN.submatrix cols id).transpose * B) (cols c) i) * idN (rows i) (rows r) = 0
    rw [show idN (rows i) (rows r) = 0 from Matrix.one_apply_ne hn, mul_zero]
  · simp

private theorem empty_native_zero {I C : Type*} [Fintype I] [Fintype C] {N : ℕ}
    (rows : I ↪ Fin N) (cols : C ↪ Fin N) (B : Matrix C I CohField) (x y : Fin N)
    (h : x ∉ Set.range cols ∨ y ∉ Set.range rows) :
    embeddedNegativeInverse rows cols B x y = 0 := by
  let idN : Matrix (Fin N) (Fin N) CohField := 1
  change (-((idN.submatrix cols id).transpose * B * idN.submatrix rows id)) x y = 0
  rcases h with hx | hy
  · rw [Matrix.neg_apply, neg_eq_zero, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h : ((idN.submatrix cols id).transpose) x c = 0 :=
      Matrix.one_apply_ne (fun h => hx ⟨c, h⟩)
    rw [h, zero_mul]
  · rw [Matrix.neg_apply, neg_eq_zero, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h : idN.submatrix rows id r y = 0 := Matrix.one_apply_ne (fun h => hy ⟨r, h⟩)
    rw [h, mul_zero]

/-- Restrict the complete physical inverse to one actual square window. The two
local embeddings record exactly the original flags, including isolated units. -/
theorem empty_window_native {I : Type*} [Fintype I] [DecidableEq I] {a d : ℕ}
    (h : a + d ≤ n + 1) (rows cols : I ↪ Fin (n + 1)) (B : Matrix I I CohField)
    (hAB : (physicalRawMatrix (n + 1)).submatrix rows cols * B = 1)
    (hBA : B * (physicalRawMatrix (n + 1)).submatrix rows cols = 1)
    (hl : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) a)
    (hr : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) (a + d)) :
    ∃ (s : Finset I) (r c : ↥s ↪ Fin d) (D : Matrix ↥s ↥s CohField),
      (physicalRawMatrix d).submatrix r c * D = 1 ∧
      D * (physicalRawMatrix d).submatrix r c = 1 ∧
      (∀ x, x ∈ Set.range r ↔ strideWindow h x ∈ Set.range rows) ∧
      (∀ x, x ∈ Set.range c ↔ strideWindow h x ∈ Set.range cols) ∧
      (embeddedNegativeInverse rows cols B).submatrix (strideWindow h) (strideWindow h) =
        embeddedNegativeInverse r c D := by
  classical
  let s : Finset I := Finset.univ.filter fun i => a ≤ (rows i).val ∧ (rows i).val < a + d
  have hrows (i : I) : i ∈ s ↔ a ≤ (rows i).val ∧ (rows i).val < a + d := by simp [s]
  have hcols (i : I) : i ∈ s ↔ a ≤ (cols i).val ∧ (cols i).val < a + d := by
    rw [hrows i, hr i, row_col_from_cut_iff hl i]
  let w := strideWindow h
  have hw : Function.Injective w := by
    intro x y hxy
    apply Fin.ext
    have hv := congrArg Fin.val hxy
    change a + x.val = a + y.val at hv
    omega
  let restrict (e : I ↪ Fin (n + 1))
      (he : ∀ i : ↥s, a ≤ (e i.val).val ∧ (e i.val).val < a + d) : ↥s ↪ Fin d :=
    { toFun := fun i => ⟨(e i.val).val - a, by have := he i; omega⟩
      inj' := by
        intro i j hij
        apply Subtype.ext
        apply e.injective
        apply Fin.ext
        have ht := congrArg Fin.val hij
        change (e i.val).val - a = (e j.val).val - a at ht
        have := he i
        have := he j
        omega }
  let r := restrict rows (fun i => (hrows i.val).mp i.property)
  let c := restrict cols (fun i => (hcols i.val).mp i.property)
  let D := B.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)
  have hrestrict (e : I ↪ Fin (n + 1))
      (he : ∀ i : ↥s, a ≤ (e i.val).val ∧ (e i.val).val < a + d) (i : ↥s) :
      w (restrict e he i) = e i.val := by
    apply Fin.ext
    change a + ((e i.val).val - a) = (e i.val).val
    have := he i
    omega
  have hrw (i : ↥s) : w (r i) = rows i.val :=
    hrestrict rows (fun k => (hrows k.val).mp k.property) i
  have hcw (i : ↥s) : w (c i) = cols i.val :=
    hrestrict cols (fun k => (hcols k.val).mp k.property) i
  have hmem (e : I ↪ Fin (n + 1)) (he : ∀ i, i ∈ s ↔
      a ≤ (e i).val ∧ (e i).val < a + d) (x : Fin d) :
      x ∈ Set.range (restrict e (fun i => (he i.val).mp i.property)) ↔
        w x ∈ Set.range e := by
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, (hrestrict e (fun k => (he k.val).mp k.property) i).symm⟩
    · rintro ⟨i, hi⟩
      have hwi : (w x).val = a + x.val := rfl
      have hpos := x.isLt
      have hi' := congrArg Fin.val hi
      have hsi : i ∈ s := (he i).mpr (by omega)
      exact ⟨⟨i, hsi⟩, hw ((hrestrict e (fun k => (he k.val).mp k.property) ⟨i, hsi⟩).trans hi)⟩
  have hR (x : Fin d) : x ∈ Set.range r ↔ w x ∈ Set.range rows := hmem rows hrows x
  have hC (x : Fin d) : x ∈ Set.range c ↔ w x ∈ Set.range cols := hmem cols hcols x
  let H := (physicalRawMatrix (n + 1)).submatrix rows cols
  have hraw (i j : ↥s) : physicalRawMatrix d (r i) (c j) = H i.val j.val := by
    have he := congrFun (congrFun (empty_phys_raw_window physicalLetters h) (r i)) (c j)
    change physicalRawMatrix (n + 1) (w (r i)) (w (c j)) =
      physicalRawMatrix d (r i) (c j) at he
    rw [hrw, hcw] at he
    exact he.symm
  have hrawzero (i j : I) (hij : (rows i).val < (cols j).val) : H i j = 0 := by
    change physicalRawMatrix (n + 1) (rows i) (cols j) = 0
    exact empty_phys_toeplitz_cut physicalLetters (cols j).val _ _ hij le_rfl
  have hBzero (L : ℕ)
      (hsq : HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) L)
      (i j : I) (hi : (cols i).val < L) (hj : L ≤ (rows j).val) : B i j = 0 := by
    let raw := SkewCoframeRigidity.Coframe.letterOf physicalLetters
    let R (k : I) := (rows k).val
    let C (k : I) := (cols k).val
    let A := cutRawMatrix raw R C
    have hA : A = H := by
      apply Matrix.ext
      intro l k
      exact (physical_raw_matrix_apply (rows l) (cols k)).symm
    have hInv : B * A = 1 := hA.symm ▸ hBA
    have hunit : IsUnit A :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hInv)
    have hs := full_inverse_reindexed_at_cut raw
      (fun _ h => SkewCoframeRigidity.Coframe.letterOf_of_neg physicalLetters h)
      R C L hsq hunit
    let l : BeforeCut R L := ⟨i, (hsq i).mpr hi⟩
    let k : FromCut R L := ⟨j, not_lt.mpr hj⟩
    have hz := congrFun (congrFun hs (Sum.inl l)) (Sum.inr k)
    change A⁻¹ i j = 0 at hz
    have hB : A⁻¹ = B := Matrix.inv_eq_left_inv hInv
    exact (congrArg (fun X : Matrix I I CohField => X i j) hB).symm.trans hz
  have hsum (f : I → CohField) (hf : ∀ k, k ∉ s → f k = 0) :
      (∑ k : ↥s, f k.val) = ∑ k : I, f k := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) f]
    exact Finset.sum_subset (Finset.subset_univ s) (fun k _ hk => hf k hk)
  have hsubset (k : I) (hk : k ∉ s) : (rows k).val < a ∨ a + d ≤ (rows k).val := by
    have hn := (hrows k).not.mp hk
    omega
  have horI (i j : ↥s) :
      (1 : Matrix I I CohField) i.val j.val = (1 : Matrix ↥s ↥s CohField) i j := by
    simp only [Matrix.one_apply, Subtype.coe_inj]
  have hlaw : (physicalRawMatrix d).submatrix r c * D = 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, D, hraw]
    have hzero : ∀ k : I, k ∉ s → H i.val k * B k j.val = 0 := by
      intro k hk
      rcases hsubset k hk with bk | bk
      · have hkc := (hl k).mp bk
        rw [hBzero a hl k j.val hkc ((hrows j.val).mp j.property).1, mul_zero]
      · have hkc := (row_col_from_cut_iff hr k).mp bk
        rw [hrawzero i.val k (((hrows i.val).mp i.property).2.trans_le hkc), zero_mul]
    have he := congrFun (congrFun hAB i.val) j.val
    change (∑ k : I, H i.val k * B k j.val) = _ at he
    exact (hsum (fun k : I => H i.val k * B k j.val) hzero).trans (he.trans (horI i j))
  have hrlaw : D * (physicalRawMatrix d).submatrix r c = 1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, D, hraw]
    have hzero : ∀ k : I, k ∉ s → B i.val k * H k j.val = 0 := by
      intro k hk
      rcases hsubset k hk with bk | bk
      · rw [hrawzero k j.val (bk.trans_le ((hcols j.val).mp j.property).1), mul_zero]
      · rw [hBzero (a + d) hr i.val k ((hcols i.val).mp i.property).2 bk, zero_mul]
    have he := congrFun (congrFun hBA i.val) j.val
    change (∑ k : I, B i.val k * H k j.val) = _ at he
    exact (hsum (fun k : I => B i.val k * H k j.val) hzero).trans (he.trans (horI i j))
  refine ⟨s, r, c, D, hlaw, hrlaw, hR, hC, ?_⟩
  apply Matrix.ext
  intro x y
  change embeddedNegativeInverse rows cols B (w x) (w y) = embeddedNegativeInverse r c D x y
  by_cases hx : x ∈ Set.range c
  · by_cases hy : y ∈ Set.range r
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      simp only [hrw, hcw, empty_native_entry, D, Matrix.submatrix_apply]
    · rw [empty_native_zero _ _ _ _ _ (Or.inr ((hR y).not.mp hy)),
        empty_native_zero _ _ _ _ _ (Or.inr hy)]
  · rw [empty_native_zero _ _ _ _ _ (Or.inl ((hC x).not.mp hx)),
      empty_native_zero _ _ _ _ _ (Or.inl hx)]

private noncomputable def empty_own_gauge (S : EmptyEnergyRead n M p) :
    (Matrix (Fin (p - 1)) (Fin (p - 1)) CohField)ˣ :=
  let P := (cellProfile S.diagram).2
  toeplitzGaugeUnit (p - 1) (a := wholeCreationCoefficients P S.top)
    (embedded_creation_coefficient_zero (wholeProperRows P S.top) (wholeProperCols P S.top)
      (wholeProperInverse P) (whole_proper_cols_ne_zero P S.top))

private theorem empty_native_private (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j : ℕ} (hj : j < M) :
    let w := strideWindow (empty_window_bound hSize hj hp)
    let rows := wholeProperRows (cellProfile S.diagram).2 S.top
    let cols := wholeProperCols (cellProfile S.diagram).2 S.top
    ∃ (s : Finset (Fin (cellProfile S.diagram).1)) (r c : ↥s ↪ Fin (p - 1))
      (B : Matrix ↥s ↥s CohField),
      (physicalRawMatrix (p - 1)).submatrix r c * B = 1 ∧
      B * (physicalRawMatrix (p - 1)).submatrix r c = 1 ∧
      (∀ x, x ∈ Set.range r ↔ w x ∈ Set.range rows) ∧
      (∀ x, x ∈ Set.range c ↔ w x ∈ Set.range cols) ∧
      empty_private S hSize hp j = normalizedInverse (empty_own_gauge S)
        (embeddedNegativeInverse r c B) := by
  intro w rows cols
  let P := (cellProfile S.diagram).2
  let B := wholeProperInverse P
  let H := physicalRawMatrix (n + 1)
  let U := embeddedNegativeInverse rows cols B
  let g := wholeCreationCoefficients P S.top
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P S.top)
  have hl := empty_square_flags S (S.cuts.2 j hj)
  have he : j * p + 1 + (p - 1) = (j + 1) * p := by rw [Nat.add_mul, one_mul]; omega
  have hr := empty_square_flags S (L := j * p + 1 + (p - 1))
    (by rw [he]; exact S.cuts.1 (j + 1) (by omega) (Nat.succ_le_of_lt hj))
  have hAB := (whole_proper_inverse_laws P S.top).1
  have hBA := (whole_proper_inverse_laws P S.top).2
  obtain ⟨s, r, c, C, h1, h2, hR, hC, hU⟩ :=
    empty_window_native (empty_window_bound hSize hj hp) rows cols B hAB hBA hl hr
  refine ⟨s, r, c, C, h1, h2, hR, hC, ?_⟩
  rw [empty_private_eq S hSize hp hj]
  change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg) U).submatrix w w = _
  rw [ordinary_normalized_window U (empty_window_bound hSize hj hp) g hg
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hl)
    (ordinary_raw_cut_of_square_flags rows cols B hBA _ hr)]
  exact congrArg (normalizedInverse (empty_own_gauge S)) hU

private theorem empty_raw_lower (d : ℕ) : (physicalRawMatrix d).IsLowerTriangular := by
  intro i j hij
  have hn : ¬ j.val ≤ i.val := not_le.mpr (show i.val < j.val from hij)
  change Shields.toeplitzLower physicalLetters d i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right hn]

private theorem empty_gauge_lower (S : EmptyEnergyRead n M p) :
    (↑(empty_own_gauge S) : Private).IsLowerTriangular :=
  empty_toeplitz_lower _

private theorem empty_literal_flag_return (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j k : ℕ} (hj : j < M) (hk : k < M)
    (hQ : ∀ i l : Fin (p - 1), i ≤ l →
      empty_private S hSize hp j i l = empty_private S hSize hp k i l) :
    let wj := strideWindow (empty_window_bound hSize hj hp)
    let wk := strideWindow (empty_window_bound hSize hk hp)
    let rows := wholeProperRows (cellProfile S.diagram).2 S.top
    let cols := wholeProperCols (cellProfile S.diagram).2 S.top
    (∀ x, wj x ∈ Set.range rows ↔ wk x ∈ Set.range rows) ∧
      ∀ x, wj x ∈ Set.range cols ↔ wk x ∈ Set.range cols := by
  intro wj wk rows cols
  obtain ⟨s, r, c, B, hAB, hBA, hjr, hjc, hA⟩ := empty_native_private S hSize hp hj
  obtain ⟨s', r', c', B', hAB', hBA', hkr, hkc, hA'⟩ := empty_native_private S hSize hp hk
  have h := upper_recognition r c r' c' (physicalRawMatrix (p - 1)) (empty_raw_lower _)
    B B' hAB hBA hAB' hBA' (empty_own_gauge S) (empty_own_gauge S)
    (empty_gauge_lower S) (empty_gauge_lower S) (by simpa only [hA, hA'] using hQ)
  exact ⟨fun x => (hjr x).symm.trans (h.1 ▸ hkr x),
    fun x => (hjc x).symm.trans (h.2.1 ▸ hkc x)⟩

private theorem empty_native_stationary (S : EmptyEnergyRead n M p)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j k : ℕ} (hj : j < M) (hk : k < M)
    (hR : ∀ x, strideWindow (empty_window_bound hSize hj hp) x ∈
      Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
      strideWindow (empty_window_bound hSize hk hp) x ∈
        Set.range (wholeProperRows (cellProfile S.diagram).2 S.top))
    (hC : ∀ x, strideWindow (empty_window_bound hSize hj hp) x ∈
      Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
      strideWindow (empty_window_bound hSize hk hp) x ∈
        Set.range (wholeProperCols (cellProfile S.diagram).2 S.top)) :
    empty_private S hSize hp j = empty_private S hSize hp k := by
  obtain ⟨s, r, c, B, _, hBA, hjr, hjc, hA⟩ := empty_native_private S hSize hp hj
  obtain ⟨s', r', c', B', hAB', _, hkr, hkc, hA'⟩ := empty_native_private S hSize hp hk
  have hr : Set.range r = Set.range r' :=
    Set.ext fun x => (hjr x).trans ((hR x).trans (hkr x).symm)
  have hc : Set.range c = Set.range c' :=
    Set.ext fun x => (hjc x).trans ((hC x).trans (hkc x).symm)
  rw [hA, hA', embedded_inverse_eq_of_flag_ranges r c r' c' (physicalRawMatrix _) B B'
    hBA hAB' hr hc]

private theorem empty_word_flags (S : EmptyEnergyRead n M p)
    (hS : IsConnectedSkew S.diagram) (hSpan : span S.diagram = n + 1)
    (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile S.diagram).2 S.top) ↔
      wordB S.diagram (x.val : ℤ) = 1) ∧
    (x ∈ Set.range (wholeProperCols (cellProfile S.diagram).2 S.top) ↔
      wordA S.diagram (x.val : ℤ) = 1) := by
  let P := (cellProfile S.diagram).2
  let R := wholeProperRows P S.top
  let C := wholeProperCols P S.top
  have hxN : (x.val : ℤ) < span S.diagram := by rw [hSpan]; exact_mod_cast x.isLt
  have hx₀ : (0 : ℤ) < x.val := by exact_mod_cast hx
  have hrow : x ∈ Set.range R ↔ (x.val : ℤ) ∈ Finset.univ.image P.xi := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _,
        (whole_proper_row_int P S.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        rw [show P.xi 0 = Top from S.top] at hi
        exact (not_lt_of_ge (by exact_mod_cast hi.le : x.val ≥ n + 1) x.isLt).elim
      · refine ⟨j, Fin.ext ?_⟩
        exact_mod_cast (whole_proper_row_int P S.top j).trans hj
  have hcol : x ∈ Set.range C ↔ (x.val : ℤ) ∈ Finset.univ.image P.zeta := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _,
        (whole_proper_col_int P S.top i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        rw [P.zeta_last] at hi
        omega
      · refine ⟨j, Fin.ext ?_⟩
        exact_mod_cast (whole_proper_col_int P S.top j).trans hj
  refine ⟨hrow.trans ((SkewRibbonPeriod.mem_xi_iff_word hS _).trans ?_),
    hcol.trans ((SkewRibbonPeriod.mem_zeta_iff_word hS _).trans ?_)⟩
  · exact ⟨fun h => h.elim (fun e => (hxN.ne e).elim) fun e => e.2.2,
      fun h => Or.inr ⟨by omega, hxN, h⟩⟩
  · exact ⟨fun h => h.elim (fun e => (hx₀.ne' e).elim) fun e => e.2.2,
      fun h => Or.inr ⟨by omega, hxN, h⟩⟩

private theorem empty_source_word_repeat {F : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (he : χ.ω.IsLegalEmpty)
    {j b : ℕ} (hj : j < span χ.D) (hb : 0 < b) (hbp : b < χ.ω.period.toNat) :
    let p := χ.ω.period.toNat
    wordA F ((j * p + b : ℕ) : ℤ) = wordA χ.ω.E b ∧
      wordB F ((j * p + b : ℕ) : ℤ) = wordB χ.ω.E b := by
  intro p
  obtain ⟨v, hv⟩ := hchart
  have hC : IsConnectedSkew χ.parent := he.1.isConnectedSkew_compose hχ.1
  have hs : span χ.parent = span χ.D * p := SkewRibbonPeriod.span_compose_empty he hχ.1
  have hj' := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hj'
  have hk : j * p + b < span χ.parent := by omega
  have hm : (j * p + b) % p = b := by
    rw [Nat.mul_comm j p, Nat.mul_add_mod, Nat.mod_eq_of_lt hbp]
  have hword := empty_ribbon_source_private_words he hχ.1 (k := j * p + b)
    (by omega) hk (by change (j * p + b) % p ≠ 0; rw [hm]; omega)
  change wordA χ.parent _ = wordA χ.ω.E (((j * p + b) % p : ℕ) : ℤ) ∧
      wordB χ.parent _ = wordB χ.ω.E (((j * p + b) % p : ℕ) : ℤ) at hword
  rw [hm] at hword
  rw [hv, wordA_translate hC v (by omega) (by exact_mod_cast hk),
    wordB_translate hC v (by omega) (by exact_mod_cast hk)]
  exact hword

private theorem empty_source_repeat_at {F : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (he : χ.ω.IsLegalEmpty)
    (hF : IsConnectedSkew F)
    (hSpan : span F = span χ.D * χ.ω.period.toNat)
    {j b : ℕ} (hj : j < span χ.D) (hb : 0 < b) (hbp : b < χ.ω.period.toNat) :
    let p := χ.ω.period.toNat
    (wordA F ((j * p + b : ℕ) : ℤ) = wordA F b ∧
      wordB F ((j * p + b : ℕ) : ℤ) = wordB F b) ∧
    (wordA (rotate F) ((j * p + b : ℕ) : ℤ) = wordA (rotate F) b ∧
      wordB (rotate F) ((j * p + b : ℕ) : ℤ) = wordB (rotate F) b) := by
  intro p
  let M := span χ.D
  have hM : 0 < M := by omega
  have h0 := empty_source_word_repeat hχ hchart he (j := 0) hM hb hbp
  have hj' := empty_source_word_repeat hχ hchart he hj hb hbp
  dsimp only at h0 hj'
  simp only [zero_mul, zero_add] at h0
  refine ⟨⟨hj'.1.trans h0.1.symm, hj'.2.trans h0.2.symm⟩, ?_⟩
  have hturn (k : ℕ) (hk : k < M) :
      (span F : ℤ) - ((k * p + b : ℕ) : ℤ) = (((M - k - 1) * p + (p - b) : ℕ) : ℤ) := by
    have hmul : (M - k - 1) * p + (k + 1) * p = M * p := by
      rw [← Nat.add_mul, show M - k - 1 + (k + 1) = M by omega]
    rw [Nat.add_mul, one_mul] at hmul
    change span F = M * p at hSpan
    rw [hSpan]
    have hint := congrArg (fun x : ℕ => (x : ℤ)) hmul
    push_cast [Nat.cast_sub (show b ≤ p from hbp.le)] at hint ⊢
    omega
  have h0' := empty_source_word_repeat hχ hchart he (j := M - 1)
    (by omega) (b := p - b) (by omega) (by omega)
  have hj'' := empty_source_word_repeat hχ hchart he (j := M - j - 1)
    (by omega) (b := p - b) (by omega) (by omega)
  have hturn0 := hturn 0 hM
  simp only [zero_mul, zero_add, Nat.sub_zero] at hturn0
  constructor
  · rw [wordA_rotate hF, wordA_rotate hF, hturn j hj, hturn0]
    exact hj''.2.trans h0'.2.symm
  · rw [wordB_rotate hF, wordB_rotate hF, hturn j hj, hturn0]
    exact hj''.1.trans h0'.1.symm

private theorem empty_native_from_period_words (S : EmptyEnergyRead n M p)
    (hS : IsConnectedSkew S.diagram) (hSpan : span S.diagram = n + 1)
    (hSize : M * p = n + 1) (hp : 2 ≤ p) {j : ℕ} (hj : j < M)
    (hWord : ∀ b, 0 < b → b < p →
      wordA S.diagram ((j * p + b : ℕ) : ℤ) = wordA S.diagram b ∧
        wordB S.diagram ((j * p + b : ℕ) : ℤ) = wordB S.diagram b) :
    empty_private S hSize hp j = empty_private S hSize hp 0 := by
  have hM : 0 < M := by omega
  let W := strideWindow (empty_window_bound hSize hj hp)
  let V := strideWindow (empty_window_bound hSize hM hp)
  have hF (x : Fin (p - 1)) :
      let rows := wholeProperRows (cellProfile S.diagram).2 S.top
      let cols := wholeProperCols (cellProfile S.diagram).2 S.top
      (W x ∈ Set.range rows ↔ V x ∈ Set.range rows) ∧
        (W x ∈ Set.range cols ↔ V x ∈ Set.range cols) := by
    have hX := x.isLt
    have hW : (W x).val = j * p + (x.val + 1) := by change j * p + 1 + x.val = _; omega
    have hV : (V x).val = x.val + 1 := by change 0 * p + 1 + x.val = _; omega
    have hw := empty_word_flags S hS hSpan (W x) (by omega)
    have hv := empty_word_flags S hS hSpan (V x) (by omega)
    have he := hWord (x.val + 1) (by omega) (by omega)
    simp only [hW] at hw
    simp only [hV] at hv
    exact ⟨hw.1.trans (by rw [he.2]; exact hv.1.symm),
      hw.2.trans (by rw [he.1]; exact hv.2.symm)⟩
  exact empty_native_stationary S hSize hp hj hM (fun x => (hF x).1) (fun x => (hF x).2)

private theorem empty_bits_equal {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with h0 | h1
  · rcases hy with h' | h'
    · exact h0.trans h'.symm
    · have hbad := h.mpr h'
      omega
  · exact h1.trans (h.mp h1).symm

/-- `eq:empty-two-strides-ET4` and `eq:empty-two-strides-ET5` return both literal
private flag words on the unchanged mate. The returned word is the mate's actual
first private word; it need not be either one of the source's individual words. -/
theorem empty_ribbon_private_words_of_whole {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (hω : χ.ω.IsLegalEmpty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) :
    let p := χ.ω.period.toNat
    ∀ j b, j < span χ.D → 0 < b → b < p →
      wordA H ((j * p + b : ℕ) : ℤ) = wordA H b ∧
        wordB H ((j * p + b : ℕ) : ℤ) = wordB H b := by
  intro p j b hj hb hbp
  let M := span χ.D
  have hM : 2 ≤ M := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hp : 2 ≤ p := hχ.two_le_period
  have hFc : IsConnectedSkew F := by
    obtain ⟨v, hv⟩ := hchart
    rw [hv]
    exact isConnectedSkew_translate v (hω.1.isConnectedSkew_compose hχ.1)
  obtain ⟨hSF, cF, cG⟩ := empty_ribbon_mate_cuts hχ hchart hω hI hFc rfl
  obtain ⟨hSH, cH, cU⟩ := empty_ribbon_mate_cuts hχ hchart hω hI hH hwhole
  let n := M * p - 1
  have hSize : M * p = n + 1 := by
    have hm := Nat.mul_pos (show 0 < M by omega) (show 0 < p by omega)
    change M * p = M * p - 1 + 1
    omega
  have hT (D : Diagram) (hD : IsConnectedSkew D) (hs : span D = M * p) :
      (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hD, hs, hSize]
  let S : EmptyEnergyRead n M p := ⟨H, hT H hH hSH, cH⟩
  let U : EmptyEnergyRead n M p := ⟨rotate H, hT _ (isConnectedSkew_rotate hH)
    (by rw [span_rotate]; exact hSH), cU⟩
  let P : EmptyEnergyRead n M p := ⟨F, hT F hFc hSF, cF⟩
  let G : EmptyEnergyRead n M p := ⟨rotate F, hT _ (isConnectedSkew_rotate hFc)
    (by rw [span_rotate]; exact hSF), cG⟩
  have hQ : S.Q + U.Q = P.Q + G.Q :=
    empty_original_q_sum hFc hH hwhole P.top S.top G.top U.top
  have hP (k : ℕ) (hk : k < M) : empty_private P hSize hp k = empty_private P hSize hp 0 :=
    empty_native_from_period_words P hFc (hSF.trans hSize) hSize hp hk
      (fun _ h1 h2 => (empty_source_repeat_at hχ hchart hω hFc hSF hk h1 h2).1)
  have hG (k : ℕ) (hk : k < M) : empty_private G hSize hp k = empty_private G hSize hp 0 :=
    empty_native_from_period_words G (isConnectedSkew_rotate hFc)
      ((span_rotate (D := F)).trans (hSF.trans hSize)) hSize hp hk
      (fun _ h1 h2 => (empty_source_repeat_at hχ hchart hω hFc hSF hk h1 h2).2)
  have hRet := empty_literal_flag_return S hSize hp hj (show 0 < M by omega)
    (empty_actual_upper_stationary S U P G hSize hp hM rfl hH hSH hQ hP hG j hj)
  let x : Fin (p - 1) := ⟨b - 1, by omega⟩
  let W := strideWindow (empty_window_bound hSize hj hp)
  let V := strideWindow (empty_window_bound hSize (show 0 < M by omega) hp)
  have hW : (W x).val = j * p + b := by change j * p + 1 + (b - 1) = _; omega
  have hV : (V x).val = b := by change 0 * p + 1 + (b - 1) = _; omega
  have hw := empty_word_flags S hH (hSH.trans hSize) (W x) (by omega)
  have hv := empty_word_flags S hH (hSH.trans hSize) (V x) (by omega)
  have hWord := ordFold_wordData_wA_wB hH
  have hbitW := hWord.bits (j * p + b) (by omega)
    (by have e := (W x).isLt; rw [hW] at e; rwa [hSH, hSize])
  have hbitV := hWord.bits b (by omega)
    (by have e := (V x).isLt; rw [hV] at e; rwa [hSH, hSize])
  simp only [hW] at hw
  simp only [hV] at hv
  exact ⟨empty_bits_equal hbitW.1 hbitV.1
    (hw.2.symm.trans ((hRet.2 x).trans hv.2)), empty_bits_equal hbitW.2 hbitV.2
    (hw.1.symm.trans ((hRet.1 x).trans hv.1))⟩

end Physical

private theorem empty_height_at_cut {H : Diagram} (hH : IsConnectedSkew H)
    {k : ℕ} (hk : k < span H) (hc : HasPhysicalSquareCutBefore H (k + 1)) :
    heightWord (ordFold_wA H) (ordFold_wB H) k = 1 := by
  let P := (cellProfile H).2
  let B := SkewAreaInduction.profileBetaDiagram P
  have hxi : (span H : ℤ) = P.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hH
  have hcut : HasSquareCutBefore (SkewCoframeRigidity.Coframe.rowPos B)
      (SkewCoframeRigidity.Coframe.colPos B) (k + 1) := hc
  rw [ordFold_heightWord_wA_wB hH k hk, SkewRibbonPeriod.height_eq_labels hH hk]
  apply SkewRibbonPeriod.height_one_of_cut P (by omega) (by omega)
  intro i
  have hr := SkewCoframeRigidity.Coframe.rowPos_cast B i
  have hc' := SkewCoframeRigidity.Coframe.colPos_cast B i
  change ((SkewCoframeRigidity.Coframe.rowPos B i : ℕ) : ℤ) =
    P.xi i.succ - P.zeta (Fin.last _) at hr
  change ((SkewCoframeRigidity.Coframe.colPos B i : ℕ) : ℤ) =
    P.zeta i.castSucc - P.zeta (Fin.last _) at hc'
  rw [P.zeta_last, sub_zero] at hr hc'
  have h := hcut i
  constructor <;> intro hi
  · have hh : SkewCoframeRigidity.Coframe.rowPos B i < k + 1 := by omega
    have ht := h.mp hh
    omega
  · have hh : SkewCoframeRigidity.Coframe.colPos B i < k + 1 := by omega
    have ht := h.mpr hh
    omega

/-- The two literal private flag words and the true end cuts produce a full legal
EMPTY chart of the original specified mate, not a representative of its class. -/
theorem empty_ribbon_chart_of_whole {F H : Diagram} {χ : Chart}
    (hχ : χ.IsProperLegal) (hchart : χ.IsChartOf F) (hω : χ.ω.IsLegalEmpty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧
      ψ.period = (χ.ω.period.toNat : ℤ) ∧ ψ.ω.W = ∅ := by
  let M := span χ.D
  let p := χ.ω.period.toNat
  have hM : 2 ≤ M := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hp : 2 ≤ p := hχ.two_le_period
  obtain ⟨hN, hc, _⟩ := empty_ribbon_mate_cuts hχ hchart hω hI hH hwhole
  have hps : p ≤ span H := by
    change span H = M * p at hN
    rw [hN]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hpin := empty_height_at_cut hH (k := p - 1) (by omega) (by
    rw [show p - 1 + 1 = p by omega, ← Nat.one_mul p]
    exact hc.1 1 (by decide) (by omega))
  have hLastPin := empty_height_at_cut hH (k := span H - p)
    (by omega) (by
      have he : span H - p = (M - 1) * p := by rw [hN, Nat.sub_mul, one_mul]
      rw [he]
      exact hc.2 (M - 1) (by omega))
  let A := ordFold_wA H
  let B := ordFold_wB H
  let A₀ (k : ℕ) := if k = 0 then 0 else A k
  let B₀ (k : ℕ) := if k = 0 then 0 else B k
  have hsum : (∑ k ∈ Finset.range (p - 1), (A (k + 1) - B (k + 1))) = 0 := by
    change 1 + (∑ k ∈ Finset.range (p - 1), (A (k + 1) - B (k + 1))) = 1 at hpin
    omega
  have hdelta : (∑ k ∈ Finset.range p, A₀ k) = ∑ k ∈ Finset.range p, B₀ k := by
    have he : p = (p - 1) + 1 := by omega
    rw [he, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [A₀, B₀, Nat.add_one_ne_zero, ite_false, ite_true, add_zero]
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at hsum
  have hGen (x : ℕ) (hx : 1 ≤ x) (hxN : x < span H) (hxr : x % p ≠ 0) :
      A x = A₀ (x % p) ∧ B x = B₀ (x % p) := by
    have hq : x / p < M := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; simpa only [hN] using hxN)
    have hr : x % p < p := Nat.mod_lt _ (by omega)
    have he := empty_ribbon_private_words_of_whole hχ hchart hω hI hH hwhole
      (x / p) (x % p) hq (Nat.pos_of_ne_zero hxr) hr
    rw [Nat.div_add_mod' x p] at he
    simpa only [A, B, ordFold_wA, ordFold_wB, A₀, B₀, hxr, ite_false] using he
  have hdata : OrdinaryFold.EmptyWords A B A₀ B₀ (span H) p M :=
    ⟨hN, hM, hp, ordFold_wordData_wA_wB hH, fun x h1 h2 h3 => (hGen x h1 h2 h3).1,
      fun x h1 h2 h3 => (hGen x h1 h2 h3).2, hdelta, by simp [A₀, B₀], hpin, hLastPin⟩
  exact hdata.exists_root hH rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- The original lower-area and prescribed-fiber consumer for a proper
source-minimal EMPTY chart with ribbon outer. -/
theorem empty_ribbon_prescribed_fiber {n : ℕ} (hJ : SkewAreaInduction.JointPackage n)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hω : χ.ω.IsLegalEmpty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (hn : F.card = n + 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W = ∅ ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ n) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ n) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨ψ, hp, hc, _, hmark⟩ := empty_ribbon_chart_of_whole hχ.1 hχ.2.1 hω hI hH hwhole
  have hh : H.card = n + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hH hwhole).symm.trans hn
  have hb := chart_factor_bounds hp hc
  rw [hh, Nat.add_sub_cancel] at hb
  exact ⟨ψ, hp, hc, hmark, hb.1, hb.2, prescribed_fiber_of_chart hJ hχ hwhole hn hH hp hc⟩

end SkewRestorationBash
