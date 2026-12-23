/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTails

/-!
# Same-index and nonwrapped physical comparisons without tails

The static contraction uses the fixed physical unit. The two edge comparisons
are projected after differentiating the unchanged complete whole, and retain
both actual moving connections.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing

section PhysicalSelf

open SkewCoframeRigidity.Coframe (CohField)

variable {n d a : ℕ}
local notation "Whole" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField
local notation "Mat" => Matrix (Fin d) (Fin d) CohField

private theorem no_tail_shift_zero : ordinaryStrideShift CohField d 0 = (1 : Mat) := by
  apply Matrix.ext
  intro i j
  simp [ordinaryStrideShift, Matrix.one_apply, Fin.ext_iff]

private theorem no_tail_raw_sum :
    physicalRawMatrix d = ∑ q ∈ Finset.range d, physicalLetters q •
      ordinaryStrideShift CohField d q := by
  apply Matrix.ext
  intro i j
  simp only [physicalRawMatrix, Shields.toeplitzLower_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ordinaryStrideShift, Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, Finset.sum_eq_single (i.val - j.val)]
    · rw [ite_eq_left (by omega), mul_one]
    · intro q _ hq
      rw [ite_eq_right (by omega), mul_zero]
    · intro h'
      exact (h' (Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt i.isLt))).elim
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (by omega), mul_zero]

private theorem no_tail_raw_window (h : a + d ≤ n + 1) :
    (physicalRawMatrix (n + 1)).submatrix (strideWindow h) (strideWindow h) =
      physicalRawMatrix d := by
  apply Matrix.ext
  intro i j
  simp only [physicalRawMatrix, Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then physicalLetters (a + i.val - (a + j.val))
    else 0) = _
  have hi : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hj : a + i.val - (a + j.val) = i.val - j.val := by omega
  simp only [hi, hj]

private theorem no_tail_mul_cut (A B : Whole) (a : ℕ)
    (hA : ordinarySeatCut A a) (hB : ordinarySeatCut B a) : ordinarySeatCut (A * B) a := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k.val < a
  · rw [hB k j h hj, mul_zero]
  · rw [hA i k hi (by omega), zero_mul]

/-- Restrict the actual fixed-unit contraction to a window separated by its
two genuine square cuts. The window keeps the whole's own creation gauge. -/
theorem no_tail_window_contract (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : a + d ≤ n + 1) (hN : 1 < n + 1)
    (hl : HasPhysicalSquareCutBefore D a) (hr : HasPhysicalSquareCutBefore D (a + d)) :
    let A := (emptyRibbonPhysicalQ D hD).submatrix (strideWindow h) (strideWindow h)
    A * physicalRawMatrix d * A = -A := by
  intro A
  let P := (cellProfile D).2
  let R := physicalRawMatrix (n + 1)
  let Q := emptyRibbonPhysicalQ D hD
  let u : Fin (n + 1) := ⟨1, hN⟩
  have hc : Q * R * Q = -Q :=
    (physical_embedded_inverse_identities (wholeProperRows P hD) (wholeProperCols P hD)
      (wholeProperInverse P) (whole_proper_cols_ne_zero P hD) u
      (by change 0 < 1; decide) (whole_proper_inverse_laws P hD).1
      (whole_proper_inverse_laws P hD).2).2.2.2.1
  have ht (b : ℕ) : ordinarySeatCut R b := by
    intro i j hi hj
    change Shields.toeplitzLower physicalLetters (n + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]
  have hL := no_tail_normalized_cut D hD hl
  have hR := no_tail_normalized_cut D hD hr
  have hQR : ordinarySeatCut (Q * R) (a + d) := no_tail_mul_cut Q R _ hR (ht _)
  have he := congrArg (fun X : Whole => X.submatrix (strideWindow h) (strideWindow h)) hc
  rw [ordinary_window_product (Q * R) Q h hQR hL,
    ordinary_window_product Q R h hR (ht _)] at he
  change A * (physicalRawMatrix (n + 1)).submatrix (strideWindow h) (strideWindow h) * A =
    -A at he
  rw [no_tail_raw_window h] at he
  exact he

private theorem no_tail_traces_at_zero (A B C D : Mat) (hd : 0 < d)
    (hNodes : A + B = C + D)
    (hA : A * physicalRawMatrix d * A = -A) (hB : B * physicalRawMatrix d * B = -B)
    (hC : C * physicalRawMatrix d * C = -C) (hD : D * physicalRawMatrix d * D = -D)
    (hPos : ∀ q, 0 < q → q < d →
      Matrix.trace (A * ordinaryStrideShift CohField d q * A) +
        Matrix.trace (B * ordinaryStrideShift CohField d q * B) =
      Matrix.trace (C * ordinaryStrideShift CohField d q * C) +
        Matrix.trace (D * ordinaryStrideShift CohField d q * D)) :
    Matrix.trace (A * A) + Matrix.trace (B * B) =
      Matrix.trace (C * C) + Matrix.trace (D * D) := by
  let E (q : ℕ) (X : Mat) := Matrix.trace (X * ordinaryStrideShift CohField d q * X)
  have hsum (X : Mat) (hx : X * physicalRawMatrix d * X = -X) :
      (∑ q ∈ Finset.range d, physicalLetters q * E q X) = -Matrix.trace X := by
    have h := congrArg Matrix.trace hx
    rw [no_tail_raw_sum] at h
    simpa only [E, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_neg, smul_eq_mul] using h
  have ha := hsum A hA
  have hb := hsum B hB
  have hc := hsum C hC
  have hh := hsum D hD
  have ht := congrArg Matrix.trace hNodes
  simp only [Matrix.trace_add] at ht
  have he : (∑ q ∈ Finset.range d, physicalLetters q * (E q A + E q B)) =
      ∑ q ∈ Finset.range d, physicalLetters q * (E q C + E q D) := by
    simp only [mul_add, Finset.sum_add_distrib, ha, hb, hc, hh]
    linear_combination -ht
  have hd' : d = (d - 1) + 1 := by omega
  rw [hd', Finset.sum_range_succ', Finset.sum_range_succ'] at he
  have hrest : (∑ q ∈ Finset.range (d - 1), physicalLetters (q + 1) * (E (q + 1) A +
        E (q + 1) B)) =
      ∑ q ∈ Finset.range (d - 1), physicalLetters (q + 1) * (E (q + 1) C + E (q + 1) D) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [show E (q + 1) A + E (q + 1) B = E (q + 1) C + E (q + 1) D from
      hPos (q + 1) (by omega) (by have := Finset.mem_range.mp hq; omega)]
  rw [hrest, show physicalLetters 0 = 1 by rfl, one_mul, one_mul] at he
  simpa only [E, no_tail_shift_zero, Matrix.mul_one] using add_left_cancel he

/-- One actual whole reading on its original proper coordinate set. -/
structure NoTailRead (n : ℕ) where
  diagram : Diagram
  top : (cellProfile diagram).2.xi 0 = ((n + 1 : ℕ) : ℤ)

/-- The complete physical negative inverse in the actual whole's own gauge. -/
noncomputable def NoTailRead.Q (D : NoTailRead n) : Whole :=
  emptyRibbonPhysicalQ D.diagram D.top

private theorem no_tail_cut_zero (D : NoTailRead n) :
    HasPhysicalSquareCutBefore D.diagram 0 := by
  intro i
  exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩

/-- Differentiate the complete original paired equality at one physical raw
and then restrict the actual output and input coordinates. -/
theorem no_tail_differentiate_pair (H F : Bool → NoTailRead n)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (q : ℕ) (l r : Fin d → Fin (n + 1)) :
    let Δ := matrixDerivative (rawLetterDerivation q)
    (Δ (H false).Q).submatrix r l + (Δ (H true).Q).submatrix r l =
      (Δ (F false).Q).submatrix r l + (Δ (F true).Q).submatrix r l := by
  intro Δ
  apply Matrix.ext
  intro i j
  have he := congrArg (fun X : Whole => X (r i) (l j)) hEq
  have h := congrArg (rawLetterDerivation q) he
  change rawLetterDerivation q ((H false).Q (r i) (l j) + (H true).Q (r i) (l j)) =
    rawLetterDerivation q ((F false).Q (r i) (l j) + (F true).Q (r i) (l j)) at h
  simp only [map_add (rawLetterDerivation q)] at h
  exact h

/-- At a paid diagonal window the low positive raw derivative gives its
mixed quadratic trace. The testing shift commutes with the moving connection,
so the two derivative gauges cancel within the trace. -/
theorem no_tail_same_index_trace (H F : Bool → NoTailRead n)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (h : a + d ≤ n + 1)
    (hL : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram a)
    (hR : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram (a + d))
    {q : ℕ} (hq : q < d) (hpos : 0 < q) (v : ℕ) :
    let T := ordinaryStrideShift CohField d q
    let V := ordinaryStrideShift CohField d v
    let A (D : NoTailRead n) := D.Q.submatrix (strideWindow h) (strideWindow h)
    tracePair V T (A (H false)) (A (H false)) + tracePair V T (A (H true)) (A (H true)) =
      tracePair V T (A (F false)) (A (F false)) + tracePair V T (A (F true)) (A (F true)) := by
  intro T V A
  let u : Fin (n + 1) := ⟨q, by omega⟩
  let W (D : NoTailRead n) :=
    Shields.toeplitzLower (columnCoefficients (D.Q *ᵥ Pi.single u 1)) d
  have ht (D : NoTailRead n)
      (hd : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n))) :
      let E := (matrixDerivative (rawLetterDerivation q) D.Q).submatrix
        (strideWindow h) (strideWindow h)
      Matrix.trace (V * E) = tracePair V T (A D) (A D) := by
    intro E
    have hproj := ordinary_no_tail_projected_physical D.diagram D.top (ell := 0)
      h (by simpa only [Nat.add_zero] using h) u (by change q = 0 + q; omega) hpos
      (hL D hd) (by simpa only [Nat.add_zero] using hR D hd) (no_tail_cut_zero D)
    change E = pathEdge T
      (Shields.toeplitzLower
        (fun j => columnCoefficients (D.Q *ᵥ Pi.single u 1) (0 + j)) d) (A D) (A D) at hproj
    simp only [Nat.zero_add] at hproj
    change E = pathEdge T (W D) (A D) (A D) at hproj
    change Matrix.trace (V * E) = _
    rw [hproj, trace_pathEdge V T (W D) (A D) (A D) (no_tail_shift_commute v _)]
    simp
  have he := no_tail_differentiate_pair H F hEq q (strideWindow h) (strideWindow h)
  have hObs := congrArg (fun X : Mat => Matrix.trace (V * X)) he
  simp only [mul_add, Matrix.trace_add] at hObs
  rw [ht (H false) (by simp), ht (H true) (by simp),
    ht (F false) (by simp), ht (F true) (by simp)] at hObs
  exact hObs

/-- Recover the paired self traces on a genuine diagonal window. At phase
zero the fixed-unit contraction supplies the test without an independent
zeroth raw variable. -/
theorem no_tail_self_of_original_pair (H F : Bool → NoTailRead n)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q) (h : a + d ≤ n + 1)
    (hN : 1 < n + 1)
    (hL : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram a)
    (hR : ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram (a + d))
    {q : ℕ} (hq : q < d) :
    let T := ordinaryStrideShift CohField d q
    let A (D : NoTailRead n) := D.Q.submatrix (strideWindow h) (strideWindow h)
    tracePair T T (A (H false)) (A (H false)) + tracePair T T (A (H true)) (A (H true)) =
      tracePair T T (A (F false)) (A (F false)) + tracePair T T (A (F true)) (A (F true)) := by
  intro T A
  by_cases hz : q = 0
  · subst q
    have hn : A (H false) + A (H true) = A (F false) + A (F true) :=
      congrArg (fun X : Whole => X.submatrix (strideWindow h) (strideWindow h)) hEq
    have hc (D : NoTailRead n)
        (hd : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n))) :
        A D * physicalRawMatrix d * A D = -A D :=
      no_tail_window_contract D.diagram D.top h hN (hL D hd) (hR D hd)
    have h := no_tail_traces_at_zero _ _ _ _ hq hn
      (hc (H false) (by simp)) (hc (H true) (by simp))
      (hc (F false) (by simp)) (hc (F true) (by simp)) (fun q h0 hq => by
        simpa only [A, tracePair, no_tail_shift_zero, one_mul] using
          no_tail_same_index_trace H F hEq h hL hR hq h0 0)
    simpa only [T, tracePair, no_tail_shift_zero, one_mul, Matrix.mul_one] using h
  · exact no_tail_same_index_trace H F hEq h hL hR hq (Nat.pos_of_ne_zero hz) q

/-- The actual length-`d` diagonal window at `a`, restricted before reading
its entries. Consumers use it only when `a + d ≤ n + 1`. -/
noncomputable def noTailWindow (D : NoTailRead n) (a d : ℕ) :
    Matrix (Fin d) (Fin d) CohField :=
  if h : a + d ≤ n + 1 then D.Q.submatrix (strideWindow h) (strideWindow h) else 0

private theorem no_tail_window_eq (D : NoTailRead n) (h : a + d ≤ n + 1) :
    noTailWindow D a d = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

/-- Coefficient `r` of the moving multiplier driven by the physical raw
`h_(e+q)`, with the known zero prefix offset `e` removed. -/
noncomputable def noTailConnection (D : NoTailRead n) (e q r : ℕ) : CohField :=
  if h : e + q < n + 1 then
    columnCoefficients (D.Q *ᵥ Pi.single (⟨e + q, h⟩ : Fin (n + 1)) 1) (e + r)
  else 0

/-- The two true nonwrapped strata of actual projected derivatives make the
upper entries stationary when the original scalar connections are opposite.
The stationary source squares and both sets of physical cuts are inputs. -/
theorem no_tail_actual_windows_upper {L p : ℕ}
    (H F : Bool → NoTailRead n) (hN : 1 < n + 1) (hp : 0 < p) (hL : 0 < L)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hB : ∀ j ≤ L, a + j * p + d ≤ n + 1)
    (hCuts : ∀ j ≤ L, ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (a + j * p + d))
    (hDriver : ∀ t, t = 1 ∨ t = L →
      ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
        HasPhysicalSquareCutBefore D.diagram (t * p))
    (hSource : ∀ σ j, j ≤ L → noTailWindow (F σ) (a + j * p) d = noTailWindow (F σ) a d)
    (hOpp : ∀ q < d, noTailConnection (H false) (L * p) q 0 -
        noTailConnection (H true) (L * p) q 0 =
      -(noTailConnection (H false) p q 0 - noTailConnection (H true) p q 0)) :
    ∀ j ≤ L, ∀ i k : Fin d, i ≤ k →
      noTailWindow (H false) (a + j * p) d i k = noTailWindow (H false) a d i k := by
  let A (σ : Bool) (j : ℕ) := noTailWindow (H σ) (a + j * p) d
  let B (σ : Bool) := noTailWindow (F σ) a d
  let c (σ : Bool) (t q r : ℕ) := noTailConnection (H σ) (t * p) q r
  let f (σ : Bool) (t q r : ℕ) := noTailConnection (F σ) (t * p) q r
  have hNode (j : ℕ) (hj : j ≤ L) : A false j + A true j = B false + B true := by
    dsimp only [A, B]
    rw [← hSource false j hj, ← hSource true j hj]
    simp only [no_tail_window_eq _ (hB j hj)]
    exact congrArg (fun X : Whole =>
      X.submatrix (strideWindow (hB j hj)) (strideWindow (hB j hj))) hEq
  have hSelf (j : ℕ) (hj : j ≤ L) (q : ℕ) (hq : q < d) :
      let T := ordinaryStrideShift CohField d q
      tracePair T T (A false j) (A false j) + tracePair T T (A true j) (A true j) =
        tracePair T T (B false) (B false) + tracePair T T (B true) (B true) := by
    have he := no_tail_self_of_original_pair H F hEq (hB j hj) hN
      (fun D hd => (hCuts j hj D hd).1) (fun D hd => (hCuts j hj D hd).2) hq
    simpa only [A, B, ← no_tail_window_eq _ (hB j hj), hSource false j hj, hSource true j hj]
      using he
  have hEdge (j t q : ℕ) (ht : t = 1 ∨ t = L) (hj : j + t ≤ L) (hq : q < d) :
      let T := ordinaryStrideShift CohField d q
      pathEdge T (Shields.toeplitzLower (c false t q) d) (A false j) (A false (j + t)) +
        pathEdge T (Shields.toeplitzLower (c true t q) d) (A true j) (A true (j + t)) =
      pathEdge T (Shields.toeplitzLower (f false t q) d) (B false) (B false) +
        pathEdge T (Shields.toeplitzLower (f true t q) d) (B true) (B true) := by
    intro T
    have hj₀ : j ≤ L := by omega
    have hpos : 0 < t * p := Nat.mul_pos (by rcases ht with ht | ht <;> omega) hp
    have hue : t * p + q < n + 1 := by have := hB t (by omega); omega
    let u : Fin (n + 1) := ⟨t * p + q, hue⟩
    have ha : a + j * p + (t * p) = a + (j + t) * p := by rw [Nat.add_mul]; omega
    have hb : a + j * p + (t * p) + d ≤ n + 1 := by rw [ha]; exact hB _ hj
    have hwindow : strideWindow hb = strideWindow (hB _ hj) := by
      funext i
      apply Fin.ext
      change a + j * p + t * p + i.val = a + (j + t) * p + i.val
      rw [ha]
    have he (D : NoTailRead n)
        (hd : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n))) :
        (matrixDerivative (rawLetterDerivation (t * p + q)) D.Q).submatrix
            (strideWindow (hB _ hj)) (strideWindow (hB _ hj₀)) =
          pathEdge T (Shields.toeplitzLower (noTailConnection D (t * p) q) d)
            (noTailWindow D (a + j * p) d) (noTailWindow D (a + (j + t) * p) d) := by
      have hC : HasPhysicalSquareCutBefore D.diagram (a + j * p + (t * p) + d) := by
        rw [ha]
        exact (hCuts _ hj D hd).2
      have hproj := ordinary_no_tail_projected_physical D.diagram D.top (hB _ hj₀) hb
        u rfl (by change 0 < t * p + q; omega) (hCuts _ hj₀ D hd).1 hC (hDriver t ht D hd)
      have hco : noTailConnection D (t * p) q =
          fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (t * p + r) := by
        funext k
        exact dite_eq_left hue
      rw [no_tail_window_eq _ (hB _ hj₀), no_tail_window_eq _ (hB _ hj), hco]
      dsimp only at hproj
      rw [hwindow] at hproj
      exact hproj
    have hobs := no_tail_differentiate_pair H F hEq (t * p + q)
      (strideWindow (hB _ hj₀)) (strideWindow (hB _ hj))
    dsimp only at hobs
    rw [he (H false) (by simp), he (H true) (by simp), he (F false) (by simp),
      he (F true) (by simp), hSource false j hj₀, hSource false (j + t) hj,
      hSource true j hj₀, hSource true (j + t) hj] at hobs
    exact hobs
  have hOpp' (q : ℕ) (hq : q < d) : c false L q 0 - c true L q 0 =
      -(c false 1 q 0 - c true 1 q 0) := by
    simpa only [c, one_mul] using hOpp q hq
  simpa only [A, zero_mul, add_zero] using
    ordinary_no_tail_stationary_upper A B c f hL hNode hSelf hEdge hOpp'

end PhysicalSelf

end SkewRestorationClock
