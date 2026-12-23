/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The entering edge from the initial cap to a marked grid

The original derivative at the physical raw \(h_{tp+q}\), restricted to the inclusive initial
window of length \(w+1\) and the marked window at grid \(t\), is the marked edge from grid zero.
The interior-to-interior version requires a positive left grid; here the left grid is zero, where
the cut is trivial.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Entering

variable {N M p w : ℕ}

/-- TODO-COPIED from the private `one_tail_actual_connection` of `OrdinaryOneTailEntrance`. -/
theorem entering_actual_connection {b a d : ℕ}
    (Q : Matrix (Fin b) (Fin b) CohField) (h : a + d ≤ b) (q : Fin d) :
    let u := strideWindow h q
    Shields.toeplitzLower (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (a + k)) d =
      Shields.toeplitzLower
        (columnCoefficients
          (Q.submatrix (strideWindow h) (strideWindow h) *ᵥ Pi.single q 1)) d := by
  intro u
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, ite_eq_left hij]
    let k : Fin d := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : a + k.val < b := (strideWindow h k).isLt
    change columnCoefficients _ (a + k.val) = columnCoefficients _ k.val
    rw [columnCoefficients, columnCoefficients, dite_eq_left hk, dite_eq_left k.isLt]
    rfl
  · rw [ite_eq_right hij, ite_eq_right hij]

/-- **The entering projection.**  For \(0<t<M\) and a physical raw \(h_{tp+q}\), the derivative of
the whole inverse, restricted to outputs in the marked window at grid \(t\) and inputs in the
initial window, is the marked edge from grid zero to grid \(t\). -/
theorem ordinary_one_tail_entering_projection (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (hc : OrdinaryRibbonGridCuts D.diagram M p w) {t : ℕ}
    (ht : 0 < t) (htM : t < M) (q : Fin (w + 1)) :
    let hl : 0 * p + (w + 1) ≤ N + 1 := by
      have hle := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      rw [one_mul] at hle
      omega
    let hr : (0 + t) * p + (w + 1) ≤ N + 1 := by
      have hle := Nat.mul_le_mul_right p (show 0 + t + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at hle
      omega
    (matrixDerivative (rawLetterDerivation (t * p + q.val)) D.Q).submatrix
        (strideWindow hr) (strideWindow hl) = oneTailMarkedEdge D p w 0 t q := by
  intro hl hr
  have hu : t * p + (w + 1) ≤ N + 1 := by
    have hle := Nat.mul_le_mul_right p (show t + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hle
    omega
  let u := strideWindow hu q
  have hshift : 0 * p + t * p = (0 + t) * p := (Nat.add_mul 0 t p).symm
  have hb : 0 * p + t * p + (w + 1) ≤ N + 1 := by rw [hshift]; exact hr
  have hwin : strideWindow hb = strideWindow hr := by
    funext k
    apply Fin.ext
    change 0 * p + t * p + k.val = (0 + t) * p + k.val
    rw [hshift]
  have hcutL : HasPhysicalSquareCutBefore D.diagram (0 * p) := by
    rw [Nat.zero_mul]
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hcutR : HasPhysicalSquareCutBefore D.diagram (0 * p + t * p + (w + 1)) := by
    rw [hshift, ← Nat.add_assoc]
    exact hc.2 _ (by omega)
  have hp₀ : 0 < t * p := Nat.mul_pos ht (by omega)
  have hproj := ordinary_no_tail_projected_physical D.diagram D.top hl hb u rfl
    (show 0 < t * p + q.val by omega) hcutL hcutR (hc.1 t ht (by omega))
  dsimp only at hproj
  change (matrixDerivative (rawLetterDerivation (t * p + q.val)) D.Q).submatrix
      (strideWindow hb) (strideWindow hl) =
    pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
      (Shields.toeplitzLower
        (fun k => columnCoefficients (D.Q *ᵥ Pi.single (strideWindow hu q) 1)
          (t * p + k)) (w + 1))
      (D.Q.submatrix (strideWindow hl) (strideWindow hl))
      (D.Q.submatrix (strideWindow hb) (strideWindow hb)) at hproj
  rw [hwin, entering_actual_connection D.Q hu q] at hproj
  have e1 : oneTailBand D p w 0 = D.Q.submatrix (strideWindow hl) (strideWindow hl) :=
    dite_eq_left hl
  have e2 : oneTailBand D p w (0 + t) = D.Q.submatrix (strideWindow hr) (strideWindow hr) :=
    dite_eq_left hr
  have e3 : oneTailBand D p w t = D.Q.submatrix (strideWindow hu) (strideWindow hu) :=
    dite_eq_left hu
  rw [oneTailMarkedEdge, e1, e2, e3]
  exact hproj

/-- **The paired entering edge.**  The edges from the initial cap to a marked grid add to the
same sum over the source readings as over the specified mate readings. -/
theorem ordinary_one_tail_original_entering_edges {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {t : ℕ} (ht : 0 < t) (htM : t < M) (q : Fin (w + 1)) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    oneTailMarkedEdge (h false) p w 0 t q + oneTailMarkedEdge (h true) p w 0 t q =
      oneTailMarkedEdge (f false) p w 0 t q + oneTailMarkedEdge (f true) p w 0 t q := by
  intro f h
  have hf : OrdinaryRibbonGridCuts (f false).diagram M p w := cf
  have hf' : OrdinaryRibbonGridCuts (f true).diagram M p w := cfr
  have hh : OrdinaryRibbonGridCuts (h false).diagram M p w := ch
  have hh' : OrdinaryRibbonGridCuts (h true).diagram M p w := chr
  have hpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  rw [← ordinary_one_tail_entering_projection (h false) hN hp hh ht htM q,
    ← ordinary_one_tail_entering_projection (h true) hN hp hh' ht htM q,
    ← ordinary_one_tail_entering_projection (f false) hN hp hf ht htM q,
    ← ordinary_one_tail_entering_projection (f true) hN hp hf' ht htM q]
  apply Matrix.ext
  intro i k
  have he := congrArg (fun Q : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
    rawLetterDerivation (t * p + q.val) (Q
      (strideWindow (show (0 + t) * p + (w + 1) ≤ N + 1 by
        have hle := Nat.mul_le_mul_right p (show 0 + t + 1 ≤ M by omega)
        rw [Nat.add_mul, one_mul] at hle
        omega) i)
      (strideWindow (show 0 * p + (w + 1) ≤ N + 1 by
        have hle := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
        rw [one_mul] at hle
        omega) k))) hpair
  simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
    map_add] using he

/-- **The same-index projection.**  For a marked grid \(0<j<M\) and a low raw \(h_q\), \(0<q\le w\),
the derivative of the whole inverse restricted to the marked window at grid \(j\) on both sides is
the marked edge with zero stride: its connection is the actual column of the initial window. -/
theorem ordinary_one_tail_same_index_projection (D : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (hc : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ}
    (hj : 0 < j) (hjM : j < M) (q : Fin (w + 1)) (hq : 0 < q.val) :
    let hl : j * p + (w + 1) ≤ N + 1 := by
      have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
      rw [Nat.add_mul, one_mul] at hle
      omega
    (matrixDerivative (rawLetterDerivation (0 * p + q.val)) D.Q).submatrix
        (strideWindow hl) (strideWindow hl) = oneTailMarkedEdge D p w j 0 q := by
  intro hl
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by
    have hle := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    rw [one_mul] at hle
    omega
  let u := strideWindow h0 q
  have hb : j * p + 0 * p + (w + 1) ≤ N + 1 := by simpa using hl
  have hcutL : HasPhysicalSquareCutBefore D.diagram (j * p) := hc.1 j hj (by omega)
  have hcutR : HasPhysicalSquareCutBefore D.diagram (j * p + 0 * p + (w + 1)) := by
    rw [Nat.zero_mul, Nat.add_zero]
    exact hc.2 j hjM
  have hcutU : HasPhysicalSquareCutBefore D.diagram (0 * p) := by
    rw [Nat.zero_mul]
    intro i
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  have hproj := ordinary_no_tail_projected_physical D.diagram D.top hl hb u rfl
    (show 0 < 0 * p + q.val by omega) hcutL hcutR hcutU
  dsimp only at hproj
  change (matrixDerivative (rawLetterDerivation (0 * p + q.val)) D.Q).submatrix
      (strideWindow hb) (strideWindow hl) =
    pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
      (Shields.toeplitzLower
        (fun k => columnCoefficients (D.Q *ᵥ Pi.single (strideWindow h0 q) 1)
          (0 * p + k)) (w + 1))
      (D.Q.submatrix (strideWindow hl) (strideWindow hl))
      (D.Q.submatrix (strideWindow hb) (strideWindow hb)) at hproj
  have hwin : strideWindow hb = strideWindow hl := by
    funext k
    apply Fin.ext
    change j * p + 0 * p + k.val = j * p + k.val
    rw [Nat.zero_mul, Nat.add_zero]
  rw [hwin, entering_actual_connection D.Q h0 q] at hproj
  have e0 : oneTailBand D p w 0 = D.Q.submatrix (strideWindow h0) (strideWindow h0) :=
    dite_eq_left h0
  have ej : oneTailBand D p w j = D.Q.submatrix (strideWindow hl) (strideWindow hl) :=
    dite_eq_left hl
  have ej0 : oneTailBand D p w (j + 0) = D.Q.submatrix (strideWindow hl) (strideWindow hl) :=
    dite_eq_left hl
  rw [oneTailMarkedEdge, e0, ej, ej0]
  exact hproj

/-- The multiplier by the column of a band at an input seat. -/
noncomputable def bandConn (w : ℕ) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (q : Fin (w + 1)) : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  Shields.toeplitzLower (columnCoefficients (X *ᵥ Pi.single q 1)) (w + 1)

theorem bandConn_sub (w : ℕ) (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (q : Fin (w + 1)) : bandConn w (X - Y) q = bandConn w X q - bandConn w Y q := by
  unfold bandConn
  ext i k
  simp only [Shields.toeplitzLower_apply, Matrix.sub_apply]
  by_cases h : k.val ≤ i.val
  · simp only [h, ite_true, columnCoefficients, Matrix.sub_mulVec, Pi.sub_apply]
    have : i.val - k.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    simp [this]
  · simp [h]

/-- Entering minus same-index edge at one marked grid, as a defect of the difference
\(D=B-C\) of the marked and initial blocks. -/
theorem entering_sub_sameIndex (w : ℕ) (T B C MB MC : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    pathEdge T MB C B - pathEdge T MC B B =
      -(B * T * (B - C) - B * (MB - MC) + (MB - MC) * B - MB * (B - C)) := by
  unfold pathEdge
  noncomm_ring

/-- **The paired same-index edge.** -/
theorem ordinary_one_tail_original_same_index_edges {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (q : Fin (w + 1)) (hq : 0 < q.val) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    oneTailMarkedEdge (h false) p w j 0 q + oneTailMarkedEdge (h true) p w j 0 q =
      oneTailMarkedEdge (f false) p w j 0 q + oneTailMarkedEdge (f true) p w j 0 q := by
  intro f h
  have hf : OrdinaryRibbonGridCuts (f false).diagram M p w := cf
  have hf' : OrdinaryRibbonGridCuts (f true).diagram M p w := cfr
  have hh : OrdinaryRibbonGridCuts (h false).diagram M p w := ch
  have hh' : OrdinaryRibbonGridCuts (h true).diagram M p w := chr
  have hpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  rw [← ordinary_one_tail_same_index_projection (h false) hN hp hh hj hjM q hq,
    ← ordinary_one_tail_same_index_projection (h true) hN hp hh' hj hjM q hq,
    ← ordinary_one_tail_same_index_projection (f false) hN hp hf hj hjM q hq,
    ← ordinary_one_tail_same_index_projection (f true) hN hp hf' hj hjM q hq]
  apply Matrix.ext
  intro i k
  have hl : j * p + (w + 1) ≤ N + 1 := by
    have hle := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at hle
    omega
  have he := congrArg (fun Q : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
    rawLetterDerivation (0 * p + q.val) (Q (strideWindow hl i) (strideWindow hl k))) hpair
  simpa only [matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
    map_add] using he

/-- The defect of the difference \(D=B-C\) of the marked block at grid \(j\) and the initial block,
for the stride shift \(T_q\) and the columns at the input seat \(q\). -/
noncomputable def enteringDefect (w : ℕ) (q : Fin (w + 1))
    (B C : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  B * ordinaryStrideShift CohField (w + 1) q.val * (B - C) - B * bandConn w (B - C) q +
    bandConn w (B - C) q * B - bandConn w B q * (B - C)

/-- **The entering identity.**  The defect of the marked-minus-initial difference, summed over
the two readings, is the same for the specified mate and for the source. -/
theorem ordinary_one_tail_entering_identity {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    {j : ℕ} (hj : 0 < j) (hjM : j < M) (q : Fin (w + 1)) (hq : 0 < q.val) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    enteringDefect w q (oneTailBand (h false) p w j) (oneTailBand (h false) p w 0) +
        enteringDefect w q (oneTailBand (h true) p w j) (oneTailBand (h true) p w 0) =
      enteringDefect w q (oneTailBand (f false) p w j) (oneTailBand (f false) p w 0) +
        enteringDefect w q (oneTailBand (f true) p w j) (oneTailBand (f true) p w 0) := by
  intro f h
  have e1 := ordinary_one_tail_original_entering_edges hF hH hs hNF hNH hN hp cf cfr ch chr hj hjM q
  have e2 := ordinary_one_tail_original_same_index_edges hF hH hs hNF hNH hN hp cf cfr ch chr hj hjM
    q hq
  have key : ∀ D : NoTailRead N,
      oneTailMarkedEdge D p w 0 j q - oneTailMarkedEdge D p w j 0 q =
        -enteringDefect w q (oneTailBand D p w j) (oneTailBand D p w 0) := by
    intro D
    unfold oneTailMarkedEdge enteringDefect
    rw [Nat.zero_add j, Nat.add_zero j]
    have := entering_sub_sameIndex w (ordinaryStrideShift CohField (w + 1) q.val)
      (oneTailBand D p w j) (oneTailBand D p w 0)
      (bandConn w (oneTailBand D p w j) q) (bandConn w (oneTailBand D p w 0) q)
    rw [← bandConn_sub] at this
    exact this
  have := congrArg₂ (· - ·) e1 e2
  simp only [add_sub_add_comm] at this
  rw [key (h false), key (h true), key (f false), key (f true)] at this
  have := neg_inj.mp (by simpa only [← neg_add] using this)
  exact this

/-- **The paired band identity.**  The marked blocks at any grid, summed over the two readings, agree
for the source and for the specified mate. -/
theorem ordinary_one_tail_original_band_sum {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (j : ℕ) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    oneTailBand (h false) p w j + oneTailBand (h true) p w j =
      oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
  intro f h
  have hpair : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  unfold oneTailBand noTailWindow
  by_cases hb : j * p + (w + 1) ≤ N + 1
  · simp only [hb, dite_true]
    ext x y
    have := congrFun (congrFun hpair (strideWindow hb x)) (strideWindow hb y)
    simpa only [Matrix.add_apply, Matrix.submatrix_apply] using this
  · simp [hb]

/-- The paired differences of the marked block at grid \(j\) and the initial block agree. -/
theorem ordinary_one_tail_original_diff_sum {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (j : ℕ) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    (oneTailBand (h false) p w j - oneTailBand (h false) p w 0) +
        (oneTailBand (h true) p w j - oneTailBand (h true) p w 0) =
      (oneTailBand (f false) p w j - oneTailBand (f false) p w 0) +
        (oneTailBand (f true) p w j - oneTailBand (f true) p w 0) := by
  intro f h
  have e1 := ordinary_one_tail_original_band_sum (p := p) (w := w) hF hH hs hNF hNH j
  have e2 := ordinary_one_tail_original_band_sum (p := p) (w := w) hF hH hs hNF hNH 0
  simp only at e1 e2
  calc _ = (oneTailBand (h false) p w j + oneTailBand (h true) p w j) -
        (oneTailBand (h false) p w 0 + oneTailBand (h true) p w 0) := by abel
    _ = _ := by rw [e1, e2]; abel

/-- The stride shift applied to the first basis vector is the basis vector at the stride. -/
theorem ordinaryStrideShift_mulVec_first (w : ℕ) (q : Fin (w + 1)) :
    ordinaryStrideShift CohField (w + 1) q.val *ᵥ (Pi.single 0 1 : Fin (w + 1) → CohField) =
      Pi.single q 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, ordinaryStrideShift, Matrix.of_apply, Fin.val_zero, zero_add,
    Pi.single_apply]
  by_cases h : i = q
  · subst h; simp
  · have : ¬ (i.val = q.val) := fun e => h (Fin.ext e)
    simp [this, h]

/-- **A first-row difference contributes nothing.**  If the difference of the marked and initial
blocks is \(e_0y\), the entering defect vanishes. -/
theorem enteringDefect_firstRow (w : ℕ) (q : Fin (w + 1))
    (B C : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (y : Fin (w + 1) → CohField)
    (h : B - C = Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y) :
    enteringDefect w q B C = 0 := by
  classical
  unfold enteringDefect
  rw [h]
  have hD : bandConn w (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y) q =
      y q • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) := by
    unfold bandConn
    have hv : Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y *ᵥ Pi.single q 1 =
        y q • (Pi.single 0 1 : Fin (w + 1) → CohField) := by
      funext i
      simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hv]
    ext i k
    rw [Shields.toeplitzLower_apply]
    by_cases hik : k.val ≤ i.val
    · simp only [hik, if_true, columnCoefficients]
      have hi : i.val - k.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
      simp only [dif_pos hi, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hk : i = k
      · subst hk; simp
      · have : ¬ (⟨i.val - k.val, hi⟩ : Fin (w + 1)) = 0 := by
          intro e
          apply hk
          have := congrArg Fin.val e
          simp at this
          exact Fin.ext (by omega)
        simp [this, hk, Matrix.one_apply]
    · have : i ≠ k := fun e => hik (by rw [e])
      simp [hik, Matrix.one_apply, this]
  have hB : B * ordinaryStrideShift CohField (w + 1) q.val *
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y =
      Matrix.vecMulVec (B *ᵥ Pi.single q 1) y := by
    rw [Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, ordinaryStrideShift_mulVec_first]
  have hM : bandConn w B q *
      Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y =
      Matrix.vecMulVec (B *ᵥ Pi.single q 1) y := by
    rw [Matrix.mul_vecMulVec]
    congr 1
    unfold bandConn
    rw [toeplitz_lower_mulVec_first]
    funext i
    simp only [columnCoefficients, dif_pos i.isLt]
  rw [hB, hM, hD]
  simp [Matrix.mul_smul, Matrix.smul_mul]

theorem bandConn_add (w : ℕ) (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (q : Fin (w + 1)) : bandConn w (X + Y) q = bandConn w X q + bandConn w Y q := by
  unfold bandConn
  ext i k
  simp only [Shields.toeplitzLower_apply, Matrix.add_apply]
  by_cases h : k.val ≤ i.val
  · simp only [h, ite_true, columnCoefficients, Matrix.add_mulVec, Pi.add_apply]
    have : i.val - k.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
    simp [this]
  · simp [h]

/-- The entering defect as a function of the marked block and the difference. -/
noncomputable def enteringPhi (w : ℕ) (q : Fin (w + 1))
    (B D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  B * ordinaryStrideShift CohField (w + 1) q.val * D - B * bandConn w D q +
    bandConn w D q * B - bandConn w B q * D

theorem enteringDefect_eq_phi (w : ℕ) (q : Fin (w + 1))
    (B C : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    enteringDefect w q B C = enteringPhi w q B (B - C) := rfl

theorem enteringPhi_add_right (w : ℕ) (q : Fin (w + 1))
    (B D₁ D₂ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    enteringPhi w q B (D₁ + D₂) = enteringPhi w q B D₁ + enteringPhi w q B D₂ := by
  unfold enteringPhi
  rw [bandConn_add]
  noncomm_ring

theorem enteringPhi_neg_right (w : ℕ) (q : Fin (w + 1))
    (B D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    enteringPhi w q B (-D) = -enteringPhi w q B D := by
  have h := enteringPhi_add_right w q B D (-D)
  rw [add_neg_cancel] at h
  have h0 : enteringPhi w q B 0 = 0 := by
    unfold enteringPhi
    have : bandConn w (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) q = 0 := by
      have := bandConn_sub w (0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 q
      simpa using this
    simp [this]
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem enteringPhi_sub_left (w : ℕ) (q : Fin (w + 1))
    (B₁ B₂ D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    enteringPhi w q (B₁ - B₂) D = enteringPhi w q B₁ D - enteringPhi w q B₂ D := by
  unfold enteringPhi
  rw [bandConn_sub]
  noncomm_ring

theorem enteringPhi_firstRow (w : ℕ) (q : Fin (w + 1))
    (B : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (y : Fin (w + 1) → CohField) :
    enteringPhi w q B (Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y) = 0 := by
  have := enteringDefect_firstRow w q B (B - Matrix.vecMulVec (Pi.single 0 1) y) y
    (by simp)
  rw [enteringDefect_eq_phi] at this
  simpa using this

/-- **The entering identity for the first-row-free defect.**  If the two differences of the
marked and initial blocks sum to a first-row matrix and the entering defects sum to zero, then with
\(E\) the first-row-free part of the first difference, \(\Phi(B_--B_+,E)=0\), i.e.
\((BT_q-M_{Be_q})E-[B,M_{Ee_q}]=0\) for \(B=B_--B_+\). -/
theorem entering_identity_E (w : ℕ) (q : Fin (w + 1))
    (Bm Bp Cm Cp : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) (y0 : Fin (w + 1) → CohField)
    (hsum : (Bm - Cm) + (Bp - Cp) = Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField) y0)
    (hdef : enteringDefect w q Bm Cm + enteringDefect w q Bp Cp = 0) :
    enteringPhi w q (Bm - Bp)
      ((Bm - Cm) - Matrix.vecMulVec (Pi.single 0 1 : Fin (w + 1) → CohField)
        ((Pi.single 0 1 : Fin (w + 1) → CohField) ᵥ* (Bm - Cm))) = 0 := by
  set e0 : Fin (w + 1) → CohField := Pi.single 0 1 with he0
  set Dm := Bm - Cm with hDm
  set E := Dm - Matrix.vecMulVec e0 (e0 ᵥ* Dm) with hE
  have hm : Dm = Matrix.vecMulVec e0 (e0 ᵥ* Dm) + E := by rw [hE]; abel
  have hp : Bp - Cp = Matrix.vecMulVec e0 (y0 - e0 ᵥ* Dm) + -E := by
    have : Bp - Cp = Matrix.vecMulVec e0 y0 - Dm := by rw [← hsum]; abel
    rw [this, hE]
    ext a b
    simp [Matrix.vecMulVec_apply, mul_sub]
  rw [enteringDefect_eq_phi, enteringDefect_eq_phi, ← hDm, hm, hp, enteringPhi_add_right,
    enteringPhi_add_right, enteringPhi_firstRow, enteringPhi_firstRow, enteringPhi_neg_right,
    zero_add, zero_add] at hdef
  rw [enteringPhi_sub_left]
  rw [← sub_eq_add_neg] at hdef
  exact hdef

end Entering

end SkewRestorationBash
