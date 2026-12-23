/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryAsymmetricPrivate
import SkewRestorationClock.OrdinaryNoTailsWords

/-!
# Original-cut projection of asymmetric private energy

Both differentiated tests use the original paired whole. The fixed-unit
self comparison at residual offset zero is not a derivative at the unit.
The far-offset coefficient is zero by the actual cut after the marked band.
-/

open scoped BigOperators Matrix

namespace SkewRestorationClock

open SkewGluing SkewGluing.MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

variable {n d : ℕ}

local notation "PMat" => Matrix (Fin d) (Fin d) CohField
local notation "Whole" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField
local notation:max "T" q:max => ordinaryStrideShift CohField d q

private theorem physical_toeplitz_difference_lower (a b : ℕ → CohField) :
    ∀ i j, i < j → (Shields.toeplitzLower a d - Shields.toeplitzLower b d : PMat) i j = 0 := by
  intro i j hij
  have hn : ¬ j.val ≤ i.val := not_le.mpr (Fin.lt_def.mp hij)
  simp only [Matrix.sub_apply, Shields.toeplitzLower_apply, ite_eq_right hn, sub_self]

private theorem physical_toeplitz_difference_diagonal (a b : ℕ → CohField) (i : Fin d) :
    (Shields.toeplitzLower a d - Shields.toeplitzLower b d : PMat) i i = a 0 - b 0 := by
  simp only [Matrix.sub_apply, Shields.toeplitzLower_apply, le_refl, ite_true, Nat.sub_self]

private theorem edge_transpose_trace (S T₁ Wm Wp Vm Vp Uf Ug Zf Zg Am Ap Bm Bp Fm Fp : PMat)
    (hE₁ : pathEdge T₁ Wm Am Bm + pathEdge T₁ Wp Ap Bp =
      pathEdge T₁ Uf Fm Fm + pathEdge T₁ Ug Fp Fp)
    (hE₂ : pathEdge S Vm Am Bm + pathEdge S Vp Ap Bp =
      pathEdge S Zf Fm Fm + pathEdge S Zg Fp Fp)
    (hUf : Commute S Uf) (hUg : Commute S Ug) (hZf : Commute T₁ Zf) (hZg : Commute T₁ Zg) :
    crossedEdgeTrace S T₁ Wm Vm Am Bm + crossedEdgeTrace S T₁ Wp Vp Ap Bp =
      crossedSelfTrace S T₁ Fm Fm + crossedSelfTrace S T₁ Fp Fp := by
  have h₁ := congrArg (fun X : PMat => Matrix.trace (S * X)) hE₁
  have h₂ := congrArg (fun X : PMat => Matrix.trace (T₁ * X)) hE₂
  simp only [mul_add, Matrix.trace_add] at h₁ h₂
  calc
    _ = crossedEdgeTrace S T₁ Uf Zf Fm Fm + crossedEdgeTrace S T₁ Ug Zg Fp Fp := by
      unfold crossedEdgeTrace
      linear_combination h₁ + h₂
    _ = _ := by rw [crossed_edge_eq_self_of_stationary S T₁ Uf Zf Fm hUf hZf,
      crossed_edge_eq_self_of_stationary S T₁ Ug Zg Fp hUg hZg]

/-- Both the original adjacent path and the original endpoint edge are used.
The physical projection retains both moving coframes at every actual edge;
`hTurn` identifies only the opposed top scalars, and `hAsym` needs only one
asymmetric stride. There is no allocation hypothesis on the mate marked heads. -/
theorem ordinary_asymmetric_private_of_original_windows {a p M w t : ℕ}
    (H F : Bool → NoTailRead n) (hN : 1 < n + 1) (hp : 0 < p) (hwa : w < a)
    (hw : 0 < w) (ht : 0 < t) (htM : t < M)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hB : ∀ j < M, a + j * p + d ≤ n + 1)
    (hCuts : ∀ j < M, ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
      HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (a + j * p + d))
    (hDriver : ∀ s, 0 < s → s < M →
      ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)),
        HasPhysicalSquareCutBefore D.diagram (s * p))
    (hMarkedRight : ∀ σ, HasPhysicalSquareCutBefore (H σ).diagram (p + (w + 1)))
    (hSource : ∀ σ j, j < M → noTailWindow (F σ) (a + j * p) d = noTailWindow (F σ) a d)
    (hTurn : noTailConnection (H false) ((M - 1) * p) w 0 -
        noTailConnection (H true) ((M - 1) * p) w 0 =
      -(noTailConnection (H false) p w 0 - noTailConnection (H true) p w 0))
    (hAsym : noTailConnection (H false) (t * p) w 0 ≠ noTailConnection (H true) (t * p) w 0) :
    ∀ j < M, ∀ i k : Fin d, i ≤ k →
      noTailWindow (H false) (a + j * p) d i k = noTailWindow (H false) a d i k := by
  let A (σ : Bool) (j : ℕ) := noTailWindow (H σ) (a + j * p) d
  let B (σ : Bool) := noTailWindow (F σ) a d
  let c (σ : Bool) (s q r : ℕ) := noTailConnection (H σ) (s * p) q r
  let f (σ : Bool) (s q r : ℕ) := noTailConnection (F σ) (s * p) q r
  let e (s q : ℕ) := c false s q 0 - c true s q 0
  have hWindow (D : NoTailRead n) (j : ℕ) (hj : j < M) :
      noTailWindow D (a + j * p) d =
        D.Q.submatrix (strideWindow (hB j hj)) (strideWindow (hB j hj)) :=
    dite_eq_left (hB j hj)
  have hNode (j : ℕ) (hj : j < M) : A false j + A true j = B false + B true := by
    dsimp only [A, B]
    rw [← hSource false j hj, ← hSource true j hj]
    simp only [hWindow _ j hj]
    exact congrArg (fun X : Whole =>
      X.submatrix (strideWindow (hB j hj)) (strideWindow (hB j hj))) hEq
  have hSelf (j : ℕ) (hj : j < M) (q : ℕ) (hq : q < d) :
      tracePair (T q) (T q) (A false j) (A false j) +
        tracePair (T q) (T q) (A true j) (A true j) =
      tracePair (T q) (T q) (B false) (B false) +
        tracePair (T q) (T q) (B true) (B true) := by
    have he := no_tail_self_of_original_pair H F hEq (hB j hj) hN
      (fun D hd => (hCuts j hj D hd).1) (fun D hd => (hCuts j hj D hd).2) hq
    simpa only [A, B, ← hWindow _ j hj, hSource false j hj, hSource true j hj] using he
  have hSelfMixed (j : ℕ) (hj : j < M) (v : ℕ) :
      tracePair (T v) (T w) (A false j) (A false j) +
        tracePair (T v) (T w) (A true j) (A true j) =
      tracePair (T v) (T w) (B false) (B false) +
        tracePair (T v) (T w) (B true) (B true) := by
    by_cases hwd : w < d
    · have he := no_tail_same_index_trace H F hEq (hB j hj)
        (fun D hd => (hCuts j hj D hd).1) (fun D hd => (hCuts j hj D hd).2) hwd hw v
      simpa only [A, B, ← hWindow _ j hj, hSource false j hj, hSource true j hj] using he
    · rw [show (T w : PMat) = 0 from ordinary_stride_shift_eq_zero (Nat.le_of_not_gt hwd)]
      simp only [tracePair, mul_zero, zero_mul, Matrix.trace_zero]
  have hEdge (j s q : ℕ) (hs : 0 < s) (hj : j + s < M) (hq : q < d ∨ q = w) :
      pathEdge (T q) (Shields.toeplitzLower (c false s q) d) (A false j) (A false (j + s)) +
        pathEdge (T q) (Shields.toeplitzLower (c true s q) d) (A true j) (A true (j + s)) =
      pathEdge (T q) (Shields.toeplitzLower (f false s q) d) (B false) (B false) +
        pathEdge (T q) (Shields.toeplitzLower (f true s q) d) (B true) (B true) := by
    have hj₀ : j < M := by omega
    have hsM : s < M := by omega
    have hpos : 0 < s * p := Nat.mul_pos hs hp
    have hue : s * p + q < n + 1 := by
      have hb := hB s hsM
      rcases hq with hq | rfl <;> omega
    let u : Fin (n + 1) := ⟨s * p + q, hue⟩
    have ha : a + j * p + (s * p) = a + (j + s) * p := by rw [Nat.add_mul]; omega
    have hb : a + j * p + (s * p) + d ≤ n + 1 := by rw [ha]; exact hB _ hj
    have hwin : strideWindow hb = strideWindow (hB _ hj) := by
      funext i
      apply Fin.ext
      change a + j * p + s * p + i.val = a + (j + s) * p + i.val
      rw [ha]
    have he (D : NoTailRead n)
        (hd : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n))) :
        (matrixDerivative (rawLetterDerivation (s * p + q)) D.Q).submatrix
            (strideWindow (hB _ hj)) (strideWindow (hB _ hj₀)) =
          pathEdge (T q) (Shields.toeplitzLower (noTailConnection D (s * p) q) d)
            (noTailWindow D (a + j * p) d) (noTailWindow D (a + (j + s) * p) d) := by
      have hC : HasPhysicalSquareCutBefore D.diagram (a + j * p + (s * p) + d) := by
        rw [ha]
        exact (hCuts _ hj D hd).2
      have hproj := ordinary_no_tail_projected_physical D.diagram D.top (hB _ hj₀) hb
        u rfl (by change 0 < s * p + q; omega) (hCuts _ hj₀ D hd).1 hC (hDriver s hs hsM D hd)
      have hco : noTailConnection D (s * p) q =
          fun r => columnCoefficients (D.Q *ᵥ Pi.single u 1) (s * p + r) := by
        funext k
        exact dite_eq_left hue
      rw [hWindow _ _ hj₀, hWindow _ _ hj, hco]
      dsimp only at hproj
      rw [hwin] at hproj
      exact hproj
    have hobs := no_tail_differentiate_pair H F hEq (s * p + q)
      (strideWindow (hB _ hj₀)) (strideWindow (hB _ hj))
    dsimp only at hobs
    rw [he (H false) (by simp), he (H true) (by simp), he (F false) (by simp),
      he (F true) (by simp), hSource false j hj₀, hSource false (j + s) hj,
      hSource true j hj₀, hSource true (j + s) hj] at hobs
    exact hobs
  have hOutside (q : ℕ) (hwq : w < q) : e 1 q = 0 := by
    have hz (σ : Bool) : noTailConnection (H σ) p q 0 = 0 := by
      by_cases hu : p + q < n + 1
      · let u : Fin (n + 1) := ⟨p + q, hu⟩
        have he : noTailConnection (H σ) p q 0 =
            columnCoefficients ((H σ).Q *ᵥ Pi.single u 1) (p + 0) := dite_eq_left hu
        rw [he, add_zero]
        exact ordinary_private_connection_beyond_mark (H σ).Q
          (no_tail_normalized_cut (H σ).diagram (H σ).top (hMarkedRight σ)) u rfl hwq
      · exact dite_eq_right hu
    simp only [e, c, one_mul, hz, sub_self]
  have hSq (j s q : ℕ) (hs : 0 < s) (hj : j + s < M) (hq : q < d)
      (hX : ∀ i k : Fin d, i.val + q < k.val → (A false (j + s) - A false j) i k = 0) :
      (∑ i, ((T q * (A false (j + s) - A false j)) i i) ^ 2) =
        e s q * Matrix.trace (T q * (A false (j + s) - A false j)) := by
    have hj₀ : j < M := by omega
    have he := hEdge j s q hs hj (Or.inl hq)
    have hobs := edge_transpose_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he he
      (no_tail_shift_commute q (f false s q)) (no_tail_shift_commute q (f true s q))
      (no_tail_shift_commute q (f false s q)) (no_tail_shift_commute q (f true s q))
    apply ordinary_private_square_from_crossed_observations q _ _ _ _ _ _ _ (e s q)
      (no_tail_shift_commute q (c false s q)) (no_tail_shift_commute q (c true s q))
      ((hNode _ hj).trans (hNode _ hj₀).symm) hobs _
      (physical_toeplitz_difference_lower _ _) (physical_toeplitz_difference_diagonal _ _) hX
    unfold crossedSelfTrace
    linear_combination hSelf j hj₀ q hq + hSelf (j + s) hj q hq
  have hCr (j v : ℕ) (hj : j + t < M) (hv : v < d) (hvw : v < w)
      (hX : ∀ i k : Fin d, i.val + v < k.val → (A false (j + t) - A false j) i k = 0) :
      e t w * Matrix.trace (T v * (A false (j + t) - A false j)) = 0 := by
    have hj₀ : j < M := by omega
    have hEw := hEdge j t w ht hj (Or.inr rfl)
    have hEv := hEdge j t v ht hj (Or.inl hv)
    have hobs := edge_transpose_trace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEw hEv
      (no_tail_shift_commute v (f false t w)) (no_tail_shift_commute v (f true t w))
      (no_tail_shift_commute w (f false t v)) (no_tail_shift_commute w (f true t v))
    apply ordinary_private_crossed_trace_of_observations hvw _ _ _ _ _ _ _ _ _ (e t w)
      (no_tail_shift_commute v (c false t w)) (no_tail_shift_commute v (c true t w))
      (no_tail_shift_commute w (c false t v)) (no_tail_shift_commute w (c true t v))
      ((hNode _ hj).trans (hNode _ hj₀).symm) hobs _
      (physical_toeplitz_difference_lower _ _) (physical_toeplitz_difference_lower _ _)
      (physical_toeplitz_difference_diagonal _ _) hX
    unfold crossedSelfTrace
    linear_combination hSelfMixed j hj₀ v + hSelfMixed (j + t) hj v
  have hOpp : e (M - 1) w = -e 1 w := by simpa only [e, c, one_mul] using hTurn
  have hNe : e t w ≠ 0 := sub_ne_zero.mpr hAsym
  simpa only [A, zero_mul, add_zero] using
    ordinary_asymmetric_private_upper_stationary (A false) e ht htM hw hOutside hOpp hNe hSq hCr

/-- One application of the actual inverse-support readout returns every
literal private word, not just the positive connected components. -/
theorem ordinary_asymmetric_private_words_of_windows {a p M : ℕ}
    (D : NoTailRead n) (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hM : 0 < M)
    (hB : ∀ j < M, a + j * p + d ≤ n + 1)
    (hCuts : ∀ j < M, HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
      HasPhysicalSquareCutBefore D.diagram (a + j * p + d))
    (hUpper : ∀ j < M, ∀ i k : Fin d, i ≤ k →
      noTailWindow D (a + j * p) d i k = noTailWindow D a d i k) :
    ∀ j < M, ∀ i : Fin d,
      Xw D.diagram ((a + j * p + i.val : ℕ) : ℤ) = Xw D.diagram ((a + i.val : ℕ) : ℤ) ∧
      Yw D.diagram ((a + j * p + i.val : ℕ) : ℤ) = Yw D.diagram ((a + i.val : ℕ) : ℤ) := by
  intro j hj
  have hBase : a + d ≤ n + 1 := by simpa only [zero_mul, add_zero] using hB 0 hM
  have c₀ : HasPhysicalSquareCutBefore D.diagram a ∧
      HasPhysicalSquareCutBefore D.diagram (a + d) := by
    simpa only [zero_mul, add_zero] using hCuts 0 hM
  have c₁ := hCuts j hj
  apply ordinary_no_tail_words_of_upper D.diagram hD D.top (hB j hj) hBase
    (by omega) ha c₁.1 c₁.2 c₀.1 c₀.2
  intro i k hik
  simpa only [noTailWindow, dite_eq_left (hB j hj), dite_eq_left hBase, NoTailRead.Q,
    Matrix.submatrix_apply] using hUpper j hj i k hik

end SkewRestorationClock
