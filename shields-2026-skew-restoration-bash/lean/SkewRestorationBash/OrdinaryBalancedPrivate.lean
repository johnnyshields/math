/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricPrivatePhysical
import SkewRestorationBash.NativeHeadGradient
import SkewRestorationBash.OrdinaryNoTailsPanelAffine
import SkewRestorationBash.OrdinaryOneTailEntrance

/-!
# The active cap span and the balanced private path

In `rs:active-cap-span` the adjacent and extreme strides have the same endpoint
trace and opposite dynamic corrections. Their sum reads the actual cap
logarithmic gradient. There is no asymmetric-stride assumption.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open SkewGluing
open SkewCoframeRigidity.Coframe (CohField)
open Polynomial

variable {d : ℕ}
local notation "Priv" => Matrix (Fin d) (Fin d) CohField
local notation "T" => ordinaryStrideShift CohField d

/-- An upper offset bound on an actual private inverse increment. -/
def BalancedPrivateUpperCut (v : ℕ) (X : Priv) : Prop :=
  ∀ i j : Fin d, i.val + v < j.val → X i j = 0

/-- The two physical traces used after marked/cap calibration. The square
trace and the crossed trace read the original connection at the same stride.
The larger crossed raw can be outside the private square. -/
structure BalancedPrivateTraces (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (M w : ℕ) : Prop where
  square : ∀ j s q : ℕ, 0 < s → j + s < M → q < d →
    BalancedPrivateUpperCut q (A (j + s) - A j) →
    (∑ i : Fin d, ((T q * (A (j + s) - A j)) i i) ^ 2) =
      c s q * Matrix.trace (T q * (A (j + s) - A j))
  crossed : ∀ j s v q : ℕ, 0 < s → j + s < M → v < d → v < q → q ≤ w →
    BalancedPrivateUpperCut v (A (j + s) - A j) →
    c s q * Matrix.trace (T v * (A (j + s) - A j)) = 0

private theorem balanced_private_shift_diagonal (q : ℕ) (X : Priv) (i j : Fin d)
    (h : j.val = i.val + q) : (T q * X) j j = X i j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [ordinaryStrideShift, h]
  · intro k _ hk
    have hk' : j.val ≠ k.val + q := by
      intro h'
      apply hk
      exact Fin.ext (by omega)
    simp [ordinaryStrideShift, hk']
  · simp

private theorem balanced_private_upper_end {M v : ℕ} (A : ℕ → Priv)
    (h : ∀ j, j + 1 < M → BalancedPrivateUpperCut v (A (j + 1) - A j)) :
    ∀ j < M, BalancedPrivateUpperCut v (A j - A 0) := by
  intro j
  induction j with
  | zero => intro _ i k _; rw [sub_self, Matrix.zero_apply]
  | succ j ih =>
      intro hj i k hik
      have hA := h j hj i k hik
      have hB := ih (by omega) i k hik
      change A (j + 1) i k - A j i k = 0 at hA
      change A j i k - A 0 i k = 0 at hB
      exact sub_eq_zero.mpr ((sub_eq_zero.mp hA).trans (sub_eq_zero.mp hB))

private theorem balanced_private_sum_trace (A : ℕ → Priv) (q L : ℕ) :
    (∑ j : Fin L, Matrix.trace (T q * (A (j.val + 1) - A j.val))) =
      Matrix.trace (T q * (A L - A 0)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Matrix.trace (T q * (A (j + 1) - A j)))]
  simpa only [mul_sub, Matrix.trace_sub] using
    Finset.sum_range_sub (fun j => Matrix.trace (T q * A j)) L

/-- The actual adjacent squares read the first stride coefficient times the
whole endpoint trace. This is the equality used for the signed residue count,
before adding the second stride. -/
theorem ordinary_balanced_adjacent_private_energy {M w : ℕ}
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w)
    (q : ℕ) (hq : q < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut q (A (j + 1) - A j)) :
    (∑ j : Fin (M - 1), ∑ i : Fin d, ((T q * (A (j.val + 1) - A j.val)) i i) ^ 2) =
      c 1 q * Matrix.trace (T q * (A (M - 1) - A 0)) := by
  rw [← balanced_private_sum_trace A q (M - 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj := j.isLt
  have h : j.val + 1 < M := by omega
  exact obs.square j.val 1 q (by decide) h hq (hUpper j.val h)

/-- The sum of the original adjacent energy and original extreme energy.
Only their actual common endpoint trace telescopes. -/
theorem ordinary_balanced_two_stride_energy {M w : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (grad : ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q)
    (v : ℕ) (hv : v < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut v (A (j + 1) - A j)) :
    (∑ j : Fin (M - 1), ∑ i : Fin d, ((T v * (A (j.val + 1) - A j.val)) i i) ^ 2) +
      (∑ i : Fin d, ((T v * (A (M - 1) - A 0)) i i) ^ 2) =
    2 * grad v * Matrix.trace (T v * (A (M - 1) - A 0)) := by
  let L := M - 1
  let E := Matrix.trace (T v * (A L - A 0))
  have hL : L < M := by dsimp [L]; omega
  have adj := ordinary_balanced_adjacent_private_energy A c obs v hv hUpper
  have far : (∑ i : Fin d, ((T v * (A L - A 0)) i i) ^ 2) = c L v * E := by
    simpa only [Nat.zero_add] using obs.square 0 L v (by dsimp [L]; omega)
      (by omega) hv (by simpa only [Nat.zero_add] using balanced_private_upper_end A hUpper L hL)
  change (∑ j : Fin L, ∑ i : Fin d, ((T v * (A (j.val + 1) - A j.val)) i i) ^ 2) +
    (∑ i : Fin d, ((T v * (A L - A 0)) i i) ^ 2) = 2 * grad v * E
  rw [adj, far, ← add_mul]
  exact congrArg (fun x : CohField => x * E) (hBias v)

/-- The two original distinct-shift traces give the cap-gradient times the
actual endpoint trace, also when the larger shift is zero on the private square. -/
theorem ordinary_balanced_crossed_endpoint {M w : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (grad : ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q)
    (v q : ℕ) (hv : v < d) (hvq : v < q) (hqw : q ≤ w)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut v (A (j + 1) - A j)) :
    2 * grad q * Matrix.trace (T v * (A (M - 1) - A 0)) = 0 := by
  let L := M - 1
  let E := Matrix.trace (T v * (A L - A 0))
  have hL : L < M := by dsimp [L]; omega
  have adj : c 1 q * E = 0 := by
    change c 1 q * Matrix.trace (T v * (A L - A 0)) = 0
    rw [← balanced_private_sum_trace A v L, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    have h := j.isLt
    have hj : j.val + 1 < M := by dsimp [L] at h; omega
    exact obs.crossed j.val 1 v q (by decide) hj hv hvq hqw (hUpper j.val hj)
  have far : c L q * E = 0 := by
    simpa only [Nat.zero_add] using obs.crossed 0 L v q (by dsimp [L]; omega)
      (by omega) hv hvq hqw (by simpa only [Nat.zero_add] using
        balanced_private_upper_end A hUpper L hL)
  change 2 * grad q * E = 0
  rw [← hBias q, add_mul, adj, far, add_zero]

private theorem balanced_private_not_zero_energy {M : ℕ} (A : ℕ → Priv) (v : ℕ)
    (hEntry : ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
      k.val = i.val + v ∧ (A (j + 1) - A j) i k ≠ 0) :
    (∑ j : Fin (M - 1), ∑ i : Fin d, ((T v * (A (j.val + 1) - A j.val)) i i) ^ 2) +
      (∑ i : Fin d, ((T v * (A (M - 1) - A 0)) i i) ^ 2) ≠ 0 := by
  intro hz
  let I := (Fin (M - 1) × Fin d) ⊕ Fin d
  let f : I → CohField := Sum.elim
    (fun z => (T v * (A (z.1.val + 1) - A z.1.val)) z.2 z.2)
    (fun i => (T v * (A (M - 1) - A 0)) i i)
  have he : ∑ i : I, f i ^ 2 = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact hz
  obtain ⟨j, hj, i, k, hSlot, hne⟩ := hEntry
  have hk := empty_eq_zero_of_sum_squares f he (Sum.inl (⟨j, by omega⟩, k))
  change (T v * (A (j + 1) - A j)) k k = 0 at hk
  rw [balanced_private_shift_diagonal v (A (j + 1) - A j) i k hSlot] at hk
  exact hne hk

/-- A greatest genuinely changing positive private offset must equal the
largest active span of the reduced cap ratio. For a smaller offset the crossed
trace at the active span forces the same endpoint trace to vanish. -/
theorem ordinary_balanced_greatest_private_offset {M w B : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (grad : ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w)
    (hBias : ∀ q, c 1 q + c (M - 1) q = 2 * grad q)
    (hBw : B ≤ w) (hB : grad B ≠ 0) (hAbove : ∀ q, B < q → grad q = 0)
    (v : ℕ) (hv : v < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut v (A (j + 1) - A j))
    (hEntry : ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
      k.val = i.val + v ∧ (A (j + 1) - A j) i k ≠ 0) : v = B := by
  have he := ordinary_balanced_two_stride_energy hM A c grad obs hBias v hv hUpper
  have hne := balanced_private_not_zero_energy A v hEntry
  rcases lt_trichotomy v B with hlt | h | hgt
  · have hc := ordinary_balanced_crossed_endpoint hM A c grad obs hBias v B hv hlt hBw hUpper
    have h₂ : (2 : CohField) * grad B ≠ 0 := mul_ne_zero (by norm_num) hB
    have hz := (mul_eq_zero.mp hc).resolve_left h₂
    rw [hz, mul_zero] at he
    exact (hne he).elim
  · exact h
  · rw [hAbove v hgt, mul_zero, zero_mul] at he
    exact (hne he).elim

/-- No strictly upper private increment can survive when the actual cap ratio
has zero gradient. The diagonal and the detached units are not concluded here. -/
theorem ordinary_balanced_constant_cap_no_positive_change {M w : ℕ} (hM : 2 ≤ M)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField)
    (obs : BalancedPrivateTraces A c M w) (hBias : ∀ q, c 1 q + c (M - 1) q = 0) :
    ∀ j, j + 1 < M → ∀ i k : Fin d, i < k → (A (j + 1) - A j) i k = 0 := by
  classical
  intro j hj i k hik
  by_contra hne
  let X (j : ℕ) := A (j + 1) - A j
  let S := (Finset.range d).filter fun q => ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
    k.val = i.val + q ∧ X j i k ≠ 0
  have hk := k.isLt
  have hS : k.val - i.val ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), j, hj, i, k, by change i.val < k.val at hik; omega, hne⟩
  let v := S.max' ⟨_, hS⟩
  have hv := Finset.mem_filter.mp (Finset.max'_mem S (show S.Nonempty from ⟨_, hS⟩))
  change v ∈ Finset.range d ∧ _ at hv
  have hUpper (a : ℕ) (ha : a + 1 < M) (b e : Fin d) (h : b.val + v < e.val) : X a b e = 0 := by
    by_contra he
    have heN := e.isLt
    have hm : e.val - b.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), a, ha, b, e, by omega, he⟩
    have hm' : e.val - b.val ≤ v := Finset.le_max' S _ hm
    omega
  have he := ordinary_balanced_two_stride_energy hM A c (fun _ => 0) obs
    (by simpa only [mul_zero] using hBias) v (Finset.mem_range.mp hv.1) hUpper
  simp only [mul_zero, zero_mul] at he
  exact balanced_private_not_zero_energy A v hv.2 he

section ActualPaths

variable {N a p M w : ℕ}
local notation "Whole" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

private theorem balanced_trace_pair_of_exact_edges
    (S V Wm Wp Vm Vp Um Up Ym Yp Am Ap Bm Bp Fm Fp : Priv)
    (hE₁ : pathEdge V Wm Am Bm + pathEdge V Wp Ap Bp =
      pathEdge V Um Fm Fm + pathEdge V Up Fp Fp)
    (hE₂ : pathEdge S Vm Am Bm + pathEdge S Vp Ap Bp =
      pathEdge S Ym Fm Fm + pathEdge S Yp Fp Fp)
    (hUm : Commute S Um) (hUp : Commute S Up)
    (hYm : Commute V Ym) (hYp : Commute V Yp) :
    crossedEdgeTrace S V Wm Vm Am Bm + crossedEdgeTrace S V Wp Vp Ap Bp =
      crossedSelfTrace S V Fm Fm + crossedSelfTrace S V Fp Fp := by
  have hm := congrArg (fun X : Priv => Matrix.trace (S * X)) hE₁
  have hp := congrArg (fun X : Priv => Matrix.trace (V * X)) hE₂
  simp only [mul_add, Matrix.trace_add] at hm hp
  calc
    _ = crossedEdgeTrace S V Um Ym Fm Fm + crossedEdgeTrace S V Up Yp Fp Fp := by
      unfold crossedEdgeTrace
      linear_combination hm + hp
    _ = _ := by rw [crossed_edge_eq_self_of_stationary _ _ _ _ _ hUm hYm,
      crossed_edge_eq_self_of_stationary _ _ _ _ _ hUp hYp]

private theorem balanced_connection_lower (x y : ℕ → CohField) (i j : Fin d)
    (h : i < j) : (Shields.toeplitzLower x d - Shields.toeplitzLower y d) i j = 0 := by
  have hn : ¬ j.val ≤ i.val := not_le.mpr (Fin.lt_def.mp h)
  simp only [Matrix.sub_apply, Shields.toeplitzLower_apply, ite_eq_right hn, sub_self]

private theorem balanced_connection_diagonal (x y : ℕ → CohField) (i : Fin d) :
    (Shields.toeplitzLower x d - Shields.toeplitzLower y d) i i = x 0 - y 0 := by
  simp only [Matrix.sub_apply, Shields.toeplitzLower_apply, le_refl, ite_true, Nat.sub_self]

/-- Produce both private trace observations from the same original full
paired equality, the actual private cuts, and the actual marked-driver cut.
There is no hypothesis about an asymmetric stride. The source repetition is
on its exact normalized private blocks, in its own two gauges. -/
theorem ordinary_balanced_private_traces_of_original_windows
    (H F : Bool → NoTailRead N) (hN : 1 < N + 1) (hp : 0 < p) (hwa : w < a)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hB : ∀ j < M, a + j * p + d ≤ N + 1)
    (hCuts : ∀ j < M, ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (a + j * p + d))
    (hDriver : ∀ s, 0 < s → s < M →
      ∀ D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N)),
        HasPhysicalSquareCutBefore D.diagram (s * p))
    (hSource : ∀ σ j, j < M → noTailWindow (F σ) (a + j * p) d = noTailWindow (F σ) a d) :
    let A := fun j => noTailWindow (H false) (a + j * p) d
    let c := fun s q => noTailConnection (H false) (s * p) q 0 -
      noTailConnection (H true) (s * p) q 0
    BalancedPrivateTraces A c M w := by
  intro A c
  let X (σ : Bool) (j : ℕ) := noTailWindow (H σ) (a + j * p) d
  let Y (σ : Bool) := noTailWindow (F σ) a d
  let mc (σ : Bool) (s q : ℕ) := noTailConnection (H σ) (s * p) q
  let fc (σ : Bool) (s q : ℕ) := noTailConnection (F σ) (s * p) q
  have hWindow (D : NoTailRead N) (j : ℕ) (hj : j < M) :
      noTailWindow D (a + j * p) d =
        D.Q.submatrix (strideWindow (hB j hj)) (strideWindow (hB j hj)) :=
    dite_eq_left (hB j hj)
  have hNode (j : ℕ) (hj : j < M) : X false j + X true j = Y false + Y true := by
    dsimp only [X, Y]
    rw [← hSource false j hj, ← hSource true j hj]
    simp only [hWindow _ j hj]
    exact congrArg (fun Q : Whole =>
      Q.submatrix (strideWindow (hB j hj)) (strideWindow (hB j hj))) hEq
  have hSelf (j : ℕ) (hj : j < M) (q : ℕ) (hq : q < d) :
      tracePair (T q) (T q) (X false j) (X false j) +
        tracePair (T q) (T q) (X true j) (X true j) =
      tracePair (T q) (T q) (Y false) (Y false) + tracePair (T q) (T q) (Y true) (Y true) := by
    have h := no_tail_self_of_original_pair H F hEq (hB j hj) hN
      (fun D hd => (hCuts j hj D hd).1) (fun D hd => (hCuts j hj D hd).2) hq
    simpa only [X, Y, ← hWindow _ j hj, hSource false j hj, hSource true j hj] using h
  have hMixed (j : ℕ) (hj : j < M) (v q : ℕ) (hq : 0 < q) :
      tracePair (T v) (T q) (X false j) (X false j) +
        tracePair (T v) (T q) (X true j) (X true j) =
      tracePair (T v) (T q) (Y false) (Y false) + tracePair (T v) (T q) (Y true) (Y true) := by
    by_cases hd : q < d
    · have h := no_tail_same_index_trace H F hEq (hB j hj)
        (fun D he => (hCuts j hj D he).1) (fun D he => (hCuts j hj D he).2) hd hq v
      simpa only [X, Y, ← hWindow _ j hj, hSource false j hj, hSource true j hj] using h
    · rw [show (T q : Priv) = 0 from ordinary_stride_shift_eq_zero (Nat.le_of_not_gt hd)]
      simp only [tracePair, mul_zero, zero_mul, Matrix.trace_zero]
  have hEdge (j s q : ℕ) (hs : 0 < s) (hj : j + s < M) (hq : q < d ∨ q ≤ w) :
      pathEdge (T q) (Shields.toeplitzLower (mc false s q) d) (X false j) (X false (j + s)) +
        pathEdge (T q) (Shields.toeplitzLower (mc true s q) d) (X true j) (X true (j + s)) =
      pathEdge (T q) (Shields.toeplitzLower (fc false s q) d) (Y false) (Y false) +
        pathEdge (T q) (Shields.toeplitzLower (fc true s q) d) (Y true) (Y true) := by
    have hj₀ : j < M := by omega
    have hsM : s < M := by omega
    have hpos : 0 < s * p := Nat.mul_pos hs hp
    have hue : s * p + q < N + 1 := by
      have hb := hB s hsM
      rcases hq with hq | hq <;> omega
    let u : Fin (N + 1) := ⟨s * p + q, hue⟩
    have ha : a + j * p + s * p = a + (j + s) * p := by rw [Nat.add_mul]; omega
    have hb : a + j * p + s * p + d ≤ N + 1 := by rw [ha]; exact hB _ hj
    have hwin : strideWindow hb = strideWindow (hB _ hj) := by
      funext i
      apply Fin.ext
      change a + j * p + s * p + i.val = a + (j + s) * p + i.val
      rw [ha]
    have he (D : NoTailRead N)
        (hD : D ∈ ({H false, H true, F false, F true} : Set (NoTailRead N))) :
        (matrixDerivative (rawLetterDerivation (s * p + q)) D.Q).submatrix
            (strideWindow (hB _ hj)) (strideWindow (hB _ hj₀)) =
          pathEdge (T q) (Shields.toeplitzLower (noTailConnection D (s * p) q) d)
            (noTailWindow D (a + j * p) d) (noTailWindow D (a + (j + s) * p) d) := by
      have hR : HasPhysicalSquareCutBefore D.diagram (a + j * p + s * p + d) := by
        rw [ha]
        exact (hCuts _ hj D hD).2
      have hproj := ordinary_no_tail_projected_physical D.diagram D.top (hB _ hj₀) hb
        u rfl (by change 0 < s * p + q; omega) (hCuts _ hj₀ D hD).1 hR (hDriver s hs hsM D hD)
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
  constructor
  · intro j s q hs hj hq hX
    have hj₀ : j < M := by omega
    have he := hEdge j s q hs hj (Or.inl hq)
    have hobs := balanced_trace_pair_of_exact_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he he
      (no_tail_shift_commute q (fc false s q)) (no_tail_shift_commute q (fc true s q))
      (no_tail_shift_commute q (fc false s q)) (no_tail_shift_commute q (fc true s q))
    apply ordinary_private_square_from_crossed_observations q _ _ _ _ _ _ _ (c s q)
      (no_tail_shift_commute q (mc false s q)) (no_tail_shift_commute q (mc true s q))
      ((hNode _ hj).trans (hNode _ hj₀).symm) hobs _
      (balanced_connection_lower _ _) (balanced_connection_diagonal _ _) hX
    unfold crossedSelfTrace
    linear_combination hSelf j hj₀ q hq + hSelf (j + s) hj q hq
  · intro j s v q hs hj hv hvq hqw hX
    have hj₀ : j < M := by omega
    have hEq := hEdge j s q hs hj (Or.inr hqw)
    have hEv := hEdge j s v hs hj (Or.inl hv)
    have hobs := balanced_trace_pair_of_exact_edges _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hEq hEv
      (no_tail_shift_commute v (fc false s q)) (no_tail_shift_commute v (fc true s q))
      (no_tail_shift_commute q (fc false s v)) (no_tail_shift_commute q (fc true s v))
    apply ordinary_private_crossed_trace_of_observations hvq _ _ _ _ _ _ _ _ _ (c s q)
      (no_tail_shift_commute v (mc false s q)) (no_tail_shift_commute v (mc true s q))
      (no_tail_shift_commute q (mc false s v)) (no_tail_shift_commute q (mc true s v))
      ((hNode _ hj).trans (hNode _ hj₀).symm) hobs _
      (balanced_connection_lower _ _) (balanced_connection_lower _ _)
      (balanced_connection_diagonal _ _) hX
    unfold crossedSelfTrace
    have hq : 0 < q := by omega
    linear_combination hMixed j hj₀ v q hq + hMixed (j + s) hj v q hq

end ActualPaths

section OriginalGrid

variable {N M p w : ℕ}

/-- The actual original private square is `jp+w+1, …, (j+1)p-1`.
The square cuts, the endpoint raw, and both moving multipliers follow from the
original ribbon grid; no width comparison between the marked and private squares
or asymmetry of the reflected inventory is used. -/
theorem ordinary_balanced_private_traces_at_grid {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hM : 2 ≤ M)
    (cF : OrdinaryRibbonGridCuts F M p w) (cFr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    let A := fun j => noTailWindow (h false) (w + 1 + j * p) (p - w - 1)
    let c := fun s q => noTailConnection (h false) (s * p) q 0 -
      noTailConnection (h true) (s * p) q 0
    (∀ σ j, j < M →
      noTailWindow (f σ) (w + 1 + j * p) (p - w - 1) =
        noTailWindow (f σ) (w + 1) (p - w - 1)) →
    BalancedPrivateTraces A c M w := by
  intro f h A c hSource
  have hpos : 0 < p := by omega
  have hN₀ : 1 < N + 1 := by
    have hMp : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
    omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hwhole (f false).top (f true).top (h false).top (h true).top
  have hright (j : ℕ) : w + 1 + j * p + (p - w - 1) = (j + 1) * p := by
    rw [Nat.add_mul, one_mul]
    omega
  have hB (j : ℕ) (hj : j < M) : w + 1 + j * p + (p - w - 1) ≤ N + 1 := by
    rw [hright, hN]
    exact (Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)).trans (Nat.le_add_right _ _)
  let members : Set (NoTailRead N) := {h false, h true, f false, f true}
  have hGrid (D : NoTailRead N) (hD : D ∈ members) :
      OrdinaryRibbonGridCuts D.diagram M p w := by
    simp only [members, Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hCuts (j : ℕ) (hj : j < M) (D : NoTailRead N) (hD : D ∈ members) :
      HasPhysicalSquareCutBefore D.diagram (w + 1 + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (w + 1 + j * p + (p - w - 1)) := by
    have hG := hGrid D hD
    constructor
    · rw [add_comm (w + 1) (j * p), ← Nat.add_assoc]
      exact hG.2 j hj
    · rw [hright]
      exact hG.1 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_le_of_lt hj)
  exact ordinary_balanced_private_traces_of_original_windows h f hN₀ hpos (Nat.lt_succ_self w)
    hEq hB hCuts (fun s hs hsM D hD => (hGrid D hD).1 s hs hsM.le) hSource

/-- Literal transpose and width reversal preserve the coherent full determinant,
including every actual occurrence of the homogeneous unit. -/
theorem ordinary_native_head_det_of_reflected_flags {k : ℕ} (A B : BiasBoard w k)
    (hr : ∀ i, B.rows i = (A.cols i.rev).rev)
    (hc : ∀ i, B.cols i = (A.rows i.rev).rev) :
    B.coherentDet = A.coherentDet := by
  let R := MvPolynomial (Fin (w + 1)) ℤ
  let J (C : BiasBoard w k) : Matrix (Fin k) (Fin k) R := Matrix.of fun i j =>
    if C.cols j ≤ C.rows i then
      MvPolynomial.X ⟨(C.rows i).val - (C.cols j).val, (Nat.sub_le _ _).trans_lt (C.rows i).isLt⟩
    else 0
  have he : J B = (J A).transpose.submatrix Fin.revPerm Fin.revPerm := by
    apply Matrix.ext
    intro i j
    change J B i j = J A j.rev i.rev
    have hle : B.cols j ≤ B.rows i ↔ A.cols i.rev ≤ A.rows j.rev := by
      rw [hc, hr, Fin.rev_le_rev]
    by_cases h : B.cols j ≤ B.rows i
    · simp only [J, Matrix.of_apply, ite_eq_left h, ite_eq_left (hle.mp h)]
      apply congrArg MvPolynomial.X
      apply Fin.ext
      change (B.rows i).val - (B.cols j).val = (A.rows j.rev).val - (A.cols i.rev).val
      rw [hr, hc, Fin.val_rev, Fin.val_rev]
      have h₀ := (A.rows j.rev).isLt
      have h₁ := (A.cols i.rev).isLt
      omega
    · simp only [J, Matrix.of_apply, ite_eq_right h, ite_eq_right (fun e => h (hle.mpr e))]
  change (J B).det = (J A).det
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- The difference of the two actual native first rows is the physical
logarithmic gradient of the ratio of their literal true cap determinants.
For balanced choices the two full head determinants cancel, including at
a spanning or split zero/zero site. -/
theorem ordinary_balanced_native_cap_ratio_gradient {m n k : ℕ}
    (L : BiasLocalRead w m k) (R : BiasLocalRead w n k)
    (hLR : ∀ i, R.head.rows i = (L.head.cols i.rev).rev)
    (hLC : ∀ i, R.head.cols i = (L.head.rows i.rev).rev)
    (hRowsL : Set.range L.cap.rows ⊆ Set.range L.head.rows)
    (hRowsR : Set.range R.cap.rows ⊆ Set.range R.head.rows)
    (hColsL : ∀ i ∈ Set.range L.head.cols, i ≠ 0 → i ∈ Set.range L.cap.cols)
    (hColsR : ∀ i ∈ Set.range R.head.cols, i ≠ 0 → i ∈ Set.range R.cap.cols)
    (q : Fin (w + 1)) :
    L.normalizedHead ordinaryPhysicalBiasEval 0 q -
        R.normalizedHead ordinaryPhysicalBiasEval 0 q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        L.cap.coherentDet R.cap.coherentDet q := by
  rw [L.normalizedHead_logGradient_of_inclusions ordinaryPhysicalBiasEval
    ordinary_physical_bias_eval_injective hRowsL hColsL q,
    R.normalizedHead_logGradient_of_inclusions ordinaryPhysicalBiasEval
    ordinary_physical_bias_eval_injective hRowsR hColsR q,
    ordinary_native_head_det_of_reflected_flags L.head R.head hLR hLC]
  unfold biasLogGradient
  ring

/-- An original marked driver identified with its native balanced return.
The comparison is of whole normalized physical blocks in their original gauges. -/
structure BalancedNativeDriver (D : Bool → NoTailRead N) (ell w : ℕ) where
  leftCapSize : ℕ
  rightCapSize : ℕ
  headSize : ℕ
  left : BiasLocalRead w leftCapSize headSize
  right : BiasLocalRead w rightCapSize headSize
  upper : ell + (w + 1) ≤ N + 1
  leftWindow : noTailWindow (D false) ell (w + 1) =
    left.normalizedHead ordinaryPhysicalBiasEval
  rightWindow : noTailWindow (D true) ell (w + 1) =
    right.normalizedHead ordinaryPhysicalBiasEval
  leftCut : HasPhysicalSquareCutBefore (D false).diagram (ell + (w + 1))
  rightCut : HasPhysicalSquareCutBefore (D true).diagram (ell + (w + 1))
  headRows : ∀ i, right.head.rows i = (left.head.cols i.rev).rev
  headCols : ∀ i, right.head.cols i = (left.head.rows i.rev).rev
  leftRows : Set.range left.cap.rows ⊆ Set.range left.head.rows
  rightRows : Set.range right.cap.rows ⊆ Set.range right.head.rows
  leftCols : ∀ i ∈ Set.range left.head.cols, i ≠ 0 → i ∈ Set.range left.cap.cols
  rightCols : ∀ i ∈ Set.range right.head.cols, i ≠ 0 → i ∈ Set.range right.cap.cols

/-- The physical marked driver difference is the actual native cap logarithmic
gradient on the marked band and zero after its original right cut. -/
theorem BalancedNativeDriver.connection_eq_cap_gradient {D : Bool → NoTailRead N} {ell : ℕ}
    (C : BalancedNativeDriver D ell w) (q : ℕ) :
    noTailConnection (D false) ell q 0 - noTailConnection (D true) ell q 0 =
      if hq : q ≤ w then
        biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
          C.left.cap.coherentDet C.right.cap.coherentDet ⟨q, Nat.lt_succ_of_le hq⟩
      else 0 := by
  by_cases hq : q ≤ w
  · rw [dite_eq_left hq]
    have hu : ell + q < N + 1 := by have h := C.upper; omega
    let u : Fin (N + 1) := ⟨ell + q, hu⟩
    let v : Fin (w + 1) := ⟨q, Nat.lt_succ_of_le hq⟩
    have hLeft : (D false).Q.submatrix (strideWindow C.upper) (strideWindow C.upper) =
        C.left.normalizedHead ordinaryPhysicalBiasEval :=
      (dite_eq_left C.upper).symm.trans C.leftWindow
    have hRight : (D true).Q.submatrix (strideWindow C.upper) (strideWindow C.upper) =
        C.right.normalizedHead ordinaryPhysicalBiasEval :=
      (dite_eq_left C.upper).symm.trans C.rightWindow
    have hEntry (σ : Bool) : noTailConnection (D σ) ell q 0 =
        columnCoefficients ((D σ).Q *ᵥ Pi.single u 1) ell := by
      unfold noTailConnection
      simp only [dite_eq_left hu, Nat.add_zero]
      rfl
    rw [hEntry false, hEntry true,
      ordinary_stride_constant_of_marked_head (D false).Q u v C.upper rfl C.left _ hLeft,
      ordinary_stride_constant_of_marked_head (D true).Q u v C.upper rfl C.right _ hRight]
    exact ordinary_balanced_native_cap_ratio_gradient C.left C.right C.headRows C.headCols
      C.leftRows C.rightRows C.leftCols C.rightCols v
  · rw [dite_eq_right hq]
    have hEntry (σ : Bool) (hc : HasPhysicalSquareCutBefore (D σ).diagram (ell + (w + 1))) :
        noTailConnection (D σ) ell q 0 = 0 := by
      by_cases hu : ell + q < N + 1
      · let u : Fin (N + 1) := ⟨ell + q, hu⟩
        have he : noTailConnection (D σ) ell q 0 =
            columnCoefficients ((D σ).Q *ᵥ Pi.single u 1) (ell + 0) := dite_eq_left hu
        rw [he]
        simp only [Nat.add_zero]
        exact ordinary_private_connection_beyond_mark (D σ).Q
          (no_tail_normalized_cut (D σ).diagram (D σ).top hc) u rfl (lt_of_not_ge hq)
      · exact dite_eq_right hu
    rw [hEntry false C.leftCut, hEntry true C.rightCut, sub_self]

/-- Both original strides read the same cap log-gradient when the two genuine
native cap determinants repeat on each side. This is the scalar in the
combined adjacent and extreme private trace identity. -/
theorem ordinary_balanced_native_two_stride_gradient (D : Bool → NoTailRead N)
    (C₁ : BalancedNativeDriver D (1 * p) w)
    (Cₑ : BalancedNativeDriver D ((M - 1) * p) w)
    (hL : Cₑ.left.cap.coherentDet = C₁.left.cap.coherentDet)
    (hR : Cₑ.right.cap.coherentDet = C₁.right.cap.coherentDet) :
    let c := fun s q => noTailConnection (D false) (s * p) q 0 -
      noTailConnection (D true) (s * p) q 0
    ∀ q, c 1 q + c (M - 1) q =
      2 * (if hq : q ≤ w then
        biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
          C₁.left.cap.coherentDet C₁.right.cap.coherentDet ⟨q, Nat.lt_succ_of_le hq⟩
      else 0) := by
  intro c q
  change (noTailConnection (D false) (1 * p) q 0 -
      noTailConnection (D true) (1 * p) q 0) +
    (noTailConnection (D false) ((M - 1) * p) q 0 -
      noTailConnection (D true) ((M - 1) * p) q 0) = _
  rw [C₁.connection_eq_cap_gradient q, Cₑ.connection_eq_cap_gradient q, hL, hR, two_mul]

end OriginalGrid

section SelectedResidues

variable {L K : Type*} [Field L] [Field K]

/-- Specialization with a denominator nonzero at the selected real affine
root. The evaluation into the original field keeps the physical top raw. -/
def AffineRegularValue (e : L[X] →+* K) (α : L) (x : K) (a : L) : Prop :=
  ∃ n d : L[X], d.eval α ≠ 0 ∧ e n = e d * x ∧ n.eval α = d.eval α * a

namespace AffineRegularValue

variable {e : L[X] →+* K} {α : L} {x y : K} {a b : L}

theorem constant (e : L[X] →+* K) (α a : L) : AffineRegularValue e α (e (C a)) a :=
  ⟨C a, 1, by simp, by simp, by simp⟩

theorem zero (e : L[X] →+* K) (α : L) : AffineRegularValue e α 0 0 := by
  simpa only [Polynomial.C_0, map_zero] using constant e α 0

theorem add (hx : AffineRegularValue e α x a) (hy : AffineRegularValue e α y b) :
    AffineRegularValue e α (x + y) (a + b) := by
  obtain ⟨n, d, hd, hn, hne⟩ := hx
  obtain ⟨m, f, hf, hm, hme⟩ := hy
  refine ⟨n * f + m * d, d * f, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hd hf
  · simp only [map_add, map_mul, hn, hm]
    ring
  · simp only [eval_add, eval_mul, hne, hme]
    ring

theorem neg (hx : AffineRegularValue e α x a) : AffineRegularValue e α (-x) (-a) := by
  obtain ⟨n, d, hd, hn, hne⟩ := hx
  exact ⟨-n, d, hd, by rw [map_neg, hn, mul_neg], by rw [eval_neg, hne, mul_neg]⟩

theorem sub (hx : AffineRegularValue e α x a) (hy : AffineRegularValue e α y b) :
    AffineRegularValue e α (x - y) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul (hx : AffineRegularValue e α x a) (hy : AffineRegularValue e α y b) :
    AffineRegularValue e α (x * y) (a * b) := by
  obtain ⟨n, d, hd, hn, hne⟩ := hx
  obtain ⟨m, f, hf, hm, hme⟩ := hy
  refine ⟨n * m, d * f, ?_, ?_, ?_⟩
  · rw [eval_mul]; exact mul_ne_zero hd hf
  · simp only [map_mul, hn, hm]
    ring
  · simp only [eval_mul, hne, hme]
    ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → K} {r : ι → L}
    (h : ∀ i ∈ s, AffineRegularValue e α (f i) (r i)) :
    AffineRegularValue e α (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero e α
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem unique (he : Function.Injective e)
    (hx : AffineRegularValue e α x a) (hy : AffineRegularValue e α x b) : a = b := by
  obtain ⟨n, d, hd, hn, hne⟩ := hx
  obtain ⟨m, f, hf, hm, hme⟩ := hy
  have hPoly : n * f = m * d := he (by simp only [map_mul, hn, hm]; ring)
  have hEval := congrArg (fun P : L[X] => P.eval α) hPoly
  simp only [eval_mul, hne, hme] at hEval
  apply mul_left_cancel₀ (mul_ne_zero hd hf)
  linear_combination hEval

end AffineRegularValue

variable (B : ℕ)
local notation "Low" => markedCapLowerField B
local notation "e" => noTailTopEval B

/-- The contribution to the cap gradient at the largest active span from its
distinct, reduced affine poles. Lower-span factors are independent of this raw. -/
noncomputable def reducedCapTopGradient {ι : Type*} (poles : Finset ι)
    (root : ι → Low) (μ : ι → ℤ) : CohField :=
  ∑ i ∈ poles, (μ i : CohField) / e (X - C (root i))

/-- Each reduced cap prime contributes exactly its signed multiplicity to the
cleared actual highest-span gradient, with the other poles regular there. -/
theorem reduced_cap_top_gradient_residue {ι : Type*} (hB : 0 < B) (poles : Finset ι)
    (root : ι → Low) (μ : ι → ℤ) (hroot : Set.InjOn root ↑poles)
    {i : ι} (hi : i ∈ poles) :
    AffineRegularValue e (root i)
      (e (X - C (root i)) * reducedCapTopGradient B poles root μ) (μ i : Low) := by
  classical
  let δ (j : ι) : Low[X] := X - C (root j)
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hB)
  have hδ (j : ι) : e (δ j) ≠ 0 :=
    (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero _)
  let f (j : ι) := e (δ i) * ((μ j : CohField) / e (δ j))
  let r (j : ι) : Low := if j = i then (μ i : Low) else 0
  have hReg (j : ι) (hj : j ∈ poles) : AffineRegularValue e (root i) (f j) (r j) := by
    by_cases hs : j = i
    · subst j
      have hf : f i = e (C (μ i : Low)) := by
        change e (δ i) * ((μ i : CohField) / e (δ i)) = _
        calc
          _ = (μ i : CohField) * (e (δ i) * (e (δ i))⁻¹) := by rw [div_eq_mul_inv]; ring
          _ = _ := by rw [mul_inv_cancel₀ (hδ i), mul_one]; simp
      rw [hf, show r i = (μ i : Low) by simp [r]]
      exact AffineRegularValue.constant e (root i) (μ i)
    · refine ⟨δ i * C (μ j : Low), δ j, ?_, ?_, ?_⟩
      · have hr : root i ≠ root j := fun h => hs (hroot hi hj h).symm
        simpa only [δ, eval_sub, eval_X, eval_C] using sub_ne_zero.mpr hr
      · change e (δ i * C (μ j : Low)) = e (δ j) * (e (δ i) * ((μ j : CohField) / e (δ j)))
        rw [map_mul, show e (C (μ j : Low)) = (μ j : CohField) by simp]
        field_simp [hδ j]
      · simp [δ, r, hs]
  have hsum := AffineRegularValue.sum poles hReg
  have hR : (∑ j ∈ poles, r j) = (μ i : Low) := by
    rw [Finset.sum_eq_single i]
    · simp [r]
    · intro j _ hj; simp [r, hj]
    · exact fun h => (h hi).elim
  have hF : (∑ j ∈ poles, f j) = e (δ i) * reducedCapTopGradient B poles root μ := by
    simp only [f, reducedCapTopGradient, Finset.mul_sum, δ]
  rwa [hF, hR] at hsum

/-- At the largest nonempty reduced span, its real affine poles cannot cancel
the cap-ratio gradient. One nonzero multiplicity already certifies this. -/
theorem reduced_cap_top_gradient_ne_zero {ι : Type*} (hB : 0 < B) (poles : Finset ι)
    (root : ι → Low) (μ : ι → ℤ) (hroot : Set.InjOn root ↑poles)
    {i : ι} (hi : i ∈ poles) (hμ : μ i ≠ 0) : reducedCapTopGradient B poles root μ ≠ 0 := by
  intro h
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hB)
  have hr := reduced_cap_top_gradient_residue B hB poles root μ hroot hi
  rw [h, mul_zero] at hr
  have hz := AffineRegularValue.unique he hr (AffineRegularValue.zero e (root i))
  exact hμ (Int.cast_injective (by simpa only [Int.cast_zero] using hz))

end SelectedResidues

section PhysicalActiveOffset

variable {N M p w B : ℕ}

/-- The genuine private path and both original marked drivers force the
largest changing positive private offset to be the active reduced-cap span.
The reduction receipt records which native cap factors remain after cancellation. -/
theorem ordinary_balanced_physical_active_offset {ι : Type*} (hM : 2 ≤ M)
    (D : Bool → NoTailRead N) (A : ℕ → Priv)
    (C₁ : BalancedNativeDriver D (1 * p) w)
    (Cₑ : BalancedNativeDriver D ((M - 1) * p) w)
    (hL : Cₑ.left.cap.coherentDet = C₁.left.cap.coherentDet)
    (hR : Cₑ.right.cap.coherentDet = C₁.right.cap.coherentDet)
    (obs : BalancedPrivateTraces A (fun s q => noTailConnection (D false) (s * p) q 0 -
      noTailConnection (D true) (s * p) q 0) M w)
    (poles : Finset ι) (root : ι → markedCapLowerField B) (μ : ι → ℤ)
    (hroot : Set.InjOn root ↑poles) {i : ι} (hi : i ∈ poles) (hμ : μ i ≠ 0)
    (hB : 0 < B) (hBw : B ≤ w)
    (hTop : biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
      C₁.left.cap.coherentDet C₁.right.cap.coherentDet ⟨B, Nat.lt_succ_of_le hBw⟩ =
      reducedCapTopGradient B poles root μ)
    (hAbove : ∀ q : Fin (w + 1), B < q.val →
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        C₁.left.cap.coherentDet C₁.right.cap.coherentDet q = 0)
    (v : ℕ) (hv : v < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut v (A (j + 1) - A j))
    (hEntry : ∃ j, j + 1 < M ∧ ∃ i k : Fin d,
      k.val = i.val + v ∧ (A (j + 1) - A j) i k ≠ 0) :
    v = B := by
  let grad (q : ℕ) : CohField := if hq : q ≤ w then
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit w))
        C₁.left.cap.coherentDet C₁.right.cap.coherentDet ⟨q, Nat.lt_succ_of_le hq⟩
    else 0
  have hBias := ordinary_balanced_native_two_stride_gradient D C₁ Cₑ hL hR
  have hNZ : grad B ≠ 0 := by
    dsimp only [grad]
    rw [dite_eq_left hBw, hTop]
    exact reduced_cap_top_gradient_ne_zero B hB poles root μ hroot hi hμ
  refine ordinary_balanced_greatest_private_offset hM A _ grad obs hBias hBw hNZ ?_
    v hv hUpper hEntry
  intro q hq
  by_cases hwq : q ≤ w
  · dsimp only [grad]
    rw [dite_eq_left hwq]
    exact hAbove ⟨q, Nat.lt_succ_of_le hwq⟩ hq
  · simp only [grad, dite_eq_right hwq]

end PhysicalActiveOffset

section SignedCount

variable {B M : ℕ}
local notation "Low" => markedCapLowerField B
local notation "e" => noTailTopEval B

/-- Count the distinct physical diagonal positions of a selected span-`B`
prime in each true private board. -/
def privateSelectedCount (has : ℕ → Fin d → Bool) (j : ℕ) : ℕ :=
  ∑ i : Fin d, if has j i then 1 else 0

/-- An actual top inverse contributes residue `−1`, so the residue of the
adjacent shifted difference is the preceding bit minus the following bit. -/
def privateSelectedIncrement (has : ℕ → Fin d → Bool) (j : ℕ) (i : Fin d) : ℤ :=
  (if has j i then 1 else 0) - (if has (j + 1) i then 1 else 0)

private theorem private_selected_increment_sum (has : ℕ → Fin d → Bool) (j : ℕ) :
    (∑ i : Fin d, (privateSelectedIncrement has j i : Low)) =
      (privateSelectedCount has j : Low) - privateSelectedCount has (j + 1) := by
  simp only [privateSelectedIncrement, privateSelectedCount, Int.cast_sub, Finset.sum_sub_distrib,
    Nat.cast_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by cases has j i <;> simp
  · exact Finset.sum_congr rfl fun i _ => by cases has (j + 1) i <;> simp

private theorem affine_regular_clear {x : CohField} {a α : Low}
    (hx : AffineRegularValue e α x a) :
    AffineRegularValue e α (e (X - C α) * x) 0 := by
  obtain ⟨n, d, hd, hn, _⟩ := hx
  refine ⟨(X - C α) * n, d, hd, ?_, by simp⟩
  simp only [map_mul, hn]
  ring

open scoped Classical in
private theorem affine_regular_negative_corner (hB : 0 < B) (α β : Low) :
    AffineRegularValue e α (e (X - C α) * (-(e (X - C β))⁻¹))
      (if β = α then -1 else 0) := by
  classical
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hB)
  have hβ : e (X - C β) ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero _)
  by_cases h : β = α
  · subst β
    rw [ite_eq_left rfl, mul_neg, mul_inv_cancel₀ hβ]
    simpa using (AffineRegularValue.constant e α (-1))
  · rw [ite_eq_right h]
    refine ⟨-(X - C α), X - C β, ?_, ?_, by simp⟩
    · simpa only [eval_sub, eval_X, eval_C] using sub_ne_zero.mpr (Ne.symm h)
    · rw [map_neg]
      field_simp [hβ]

open scoped Classical in
/-- At offset `B`, a varying private top corner contributes exactly its
physical negative reciprocal; other terms may be any functions regular at
the selected root. The shifted adjacent difference therefore has the
preceding occurrence bit minus the following occurrence bit. -/
theorem ordinary_balanced_private_corner_residues (hB : 0 < B) (α : Low)
    (A : ℕ → Priv) (corner : ℕ → Fin d → Option Low)
    (r : ℕ → Fin d → CohField) (a : ℕ → Fin d → Low)
    (hReg : ∀ j i, AffineRegularValue e α (r j i) (a j i))
    (hCorner : ∀ j i, (T B * A j) i i = r j i +
      match corner j i with
      | none => 0
      | some β => -(e (X - C β))⁻¹) :
    let has := fun j i => decide (corner j i = some α)
    ∀ j : Fin (M - 1), ∀ i : Fin d,
      AffineRegularValue e α (e (X - C α) * (T B * (A (j.val + 1) - A j.val)) i i)
        (privateSelectedIncrement has j.val i : Low) := by
  classical
  intro has j i
  have hSingle (j : ℕ) : AffineRegularValue e α (e (X - C α) * (T B * A j) i i)
      (-(if has j i then (1 : Low) else 0)) := by
    rw [hCorner, mul_add]
    have hZero := affine_regular_clear (hReg j i)
    cases hCase : corner j i with
    | none =>
        have hNo : has j i = false := by simp [has, hCase]
        simp only [hNo, Bool.false_eq_true, ite_false, neg_zero, mul_zero, add_zero]
        exact hZero
    | some β =>
        have h := hZero.add (affine_regular_negative_corner hB α β)
        by_cases hEq : β = α
        · simpa [has, hCase, hEq] using h
        · simpa [has, hCase, hEq] using h
  have h := (hSingle (j.val + 1)).sub (hSingle j.val)
  simp only [mul_sub, Matrix.sub_apply]
  convert h using 1
  simp only [privateSelectedIncrement, Int.cast_sub]
  cases has j.val i <;> cases has (j.val + 1) i <;> norm_num

private theorem private_selected_trace_residue (α : Low) (A : ℕ → Priv)
    (has : ℕ → Fin d → Bool)
    (hDiag : ∀ j : Fin (M - 1), ∀ i : Fin d,
      AffineRegularValue e α (e (X - C α) * (T B * (A (j.val + 1) - A j.val)) i i)
        (privateSelectedIncrement has j.val i : Low)) :
    AffineRegularValue e α
      (e (X - C α) * Matrix.trace (T B * (A (M - 1) - A 0)))
      ((privateSelectedCount has 0 : Low) - privateSelectedCount has (M - 1)) := by
  let L₀ := M - 1
  let δ := e (X - C α)
  let r (j : ℕ) : Low := (privateSelectedCount has j : Low)
  have hAdj (j : Fin L₀) : AffineRegularValue e α
      (δ * Matrix.trace (T B * (A (j.val + 1) - A j.val))) (r j.val - r (j.val + 1)) := by
    have h := AffineRegularValue.sum Finset.univ (fun i _ => hDiag j i)
    rw [private_selected_increment_sum has j.val] at h
    simpa only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum] using h
  have hR : (∑ j : Fin L₀, (r j.val - r (j.val + 1))) = r 0 - r L₀ := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r j - r (j + 1))]
    have ht := Finset.sum_range_sub r L₀
    calc
      _ = -(∑ j ∈ Finset.range L₀, (r (j + 1) - r j)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [ht]; ring
  have h := AffineRegularValue.sum Finset.univ (fun j _ => hAdj j)
  rw [hR, ← Finset.mul_sum, balanced_private_sum_trace A B L₀] at h
  exact h

/-- In the actual adjacent physical energy the double residue equals the
cap's signed multiplicity times `firstCount − lastCount`. This uses one
selected affine root throughout and does not identify two distinct caps. -/
theorem ordinary_balanced_adjacent_double_residue {w : ℕ} (hB : 0 < B)
    (α : Low) (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w)
    (hBd : B < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j))
    (μ : ℤ) (hc : AffineRegularValue e α (e (X - C α) * c 1 B) (μ : Low))
    (has : ℕ → Fin d → Bool)
    (hDiag : ∀ j : Fin (M - 1), ∀ i : Fin d,
      AffineRegularValue e α (e (X - C α) * (T B * (A (j.val + 1) - A j.val)) i i)
        (privateSelectedIncrement has j.val i : Low)) :
    (∑ j : Fin (M - 1), ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2) =
      μ * ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) := by
  let δ := e (X - C α)
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hB)
  have hEnergy : (∑ j : Fin (M - 1), ∑ i : Fin d,
      (δ * (T B * (A (j.val + 1) - A j.val)) i i) ^ 2) =
      (δ * c 1 B) * (δ * Matrix.trace (T B * (A (M - 1) - A 0))) := by
    have hCollect : (∑ j : Fin (M - 1), ∑ i : Fin d,
        (δ * (T B * (A (j.val + 1) - A j.val)) i i) ^ 2) =
        δ ^ 2 * (∑ j : Fin (M - 1), ∑ i : Fin d,
          ((T B * (A (j.val + 1) - A j.val)) i i) ^ 2) := by
      simp only [Finset.mul_sum, mul_pow]
    rw [hCollect]
    rw [ordinary_balanced_adjacent_private_energy A c obs B hBd hUpper]
    ring
  have hSq : AffineRegularValue e α (∑ j : Fin (M - 1), ∑ i : Fin d,
      (δ * (T B * (A (j.val + 1) - A j.val)) i i) ^ 2)
      (∑ j : Fin (M - 1), ∑ i : Fin d, (privateSelectedIncrement has j.val i : Low) ^ 2) := by
    apply AffineRegularValue.sum
    intro j _
    apply AffineRegularValue.sum
    intro i _
    simpa only [pow_two] using (hDiag j i).mul (hDiag j i)
  have hEnd := private_selected_trace_residue α A has hDiag
  rw [hEnergy] at hSq
  have h := AffineRegularValue.unique he hSq (hc.mul hEnd)
  apply (Int.cast_injective (α := Low))
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using h

/-- A genuinely changing selected prime has a strictly positive adjacent
square residue. Orient the entire pair of readings by positive cap
multiplicity; then the first minus private board has more selected copies
than the last, hence more than the stationary source count. -/
theorem ordinary_balanced_signed_residue_count {w : ℕ} (hB : 0 < B)
    (α : Low) (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w)
    (hBd : B < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j))
    (μ : ℤ) (hμ : 0 < μ)
    (hc : AffineRegularValue e α (e (X - C α) * c 1 B) (μ : Low))
    (has : ℕ → Fin d → Bool)
    (hDiag : ∀ j : Fin (M - 1), ∀ i : Fin d,
      AffineRegularValue e α (e (X - C α) * (T B * (A (j.val + 1) - A j.val)) i i)
        (privateSelectedIncrement has j.val i : Low))
    (hChange : ∃ (j : Fin (M - 1)) (i : Fin d), has j.val i ≠ has (j.val + 1) i)
    (sourceCount : ℕ)
    (hPairCount : privateSelectedCount has 0 + privateSelectedCount has (M - 1) = 2 * sourceCount) :
    0 < μ * ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) ∧
      privateSelectedCount has (M - 1) < privateSelectedCount has 0 ∧
      sourceCount < privateSelectedCount has 0 := by
  have he := ordinary_balanced_adjacent_double_residue hB α A c obs hBd hUpper μ hc has hDiag
  obtain ⟨j, i, hi⟩ := hChange
  have hne : privateSelectedIncrement has j.val i ≠ 0 := by
    unfold privateSelectedIncrement
    cases h₀ : has j.val i <;> cases h₁ : has (j.val + 1) i <;> simp_all
  have hn : 0 < privateSelectedIncrement has j.val i ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero _ hne))
  have hi' : 0 < ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2 := by
    apply Finset.sum_pos' (fun k _ => sq_nonneg _)
    exact ⟨i, Finset.mem_univ _, hn⟩
  have hj' : 0 < ∑ j : Fin (M - 1), ∑ i : Fin d, privateSelectedIncrement has j.val i ^ 2 := by
    apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    exact ⟨j, Finset.mem_univ _, hi'⟩
  have hSign : 0 < μ *
      ((privateSelectedCount has 0 : ℤ) - (privateSelectedCount has (M - 1) : ℤ)) :=
    he ▸ hj'
  have hCount : privateSelectedCount has (M - 1) < privateSelectedCount has 0 := by
    have hdiff := (mul_pos_iff.mp hSign).resolve_right (fun h => (not_lt_of_ge hμ.le) h.1)
    exact_mod_cast sub_pos.mp hdiff.2
  exact ⟨hSign, hCount, by omega⟩

open scoped Classical in
/-- The signed count at a selected active pole uses the adjacent physical
trace alone. The extreme trace determines the offset, not another copy of
the square residue. The source count is from the reflected endpoint pair. -/
theorem ordinary_balanced_physical_signed_count {w : ℕ} {ι : Type*} (hB : 0 < B)
    (A : ℕ → Priv) (c : ℕ → ℕ → CohField) (obs : BalancedPrivateTraces A c M w)
    (hBd : B < d)
    (hUpper : ∀ j, j + 1 < M → BalancedPrivateUpperCut B (A (j + 1) - A j))
    (poles : Finset ι) (root : ι → Low) (μ : ι → ℤ) (hroot : Set.InjOn root ↑poles)
    {i : ι} (hi : i ∈ poles) (hμ : 0 < μ i)
    (hTop : c 1 B = reducedCapTopGradient B poles root μ)
    (corner : ℕ → Fin d → Option Low) (r : ℕ → Fin d → CohField) (a : ℕ → Fin d → Low)
    (hReg : ∀ j k, AffineRegularValue e (root i) (r j k) (a j k))
    (hCorner : ∀ j k, (T B * A j) k k = r j k +
      match corner j k with
      | none => 0
      | some β => -(e (X - C β))⁻¹) :
    let has := fun j k => decide (corner j k = some (root i))
    (∃ (j : Fin (M - 1)) (k : Fin d), has j.val k ≠ has (j.val + 1) k) →
    ∀ sourceCount : ℕ,
      privateSelectedCount has 0 + privateSelectedCount has (M - 1) = 2 * sourceCount →
      privateSelectedCount has (M - 1) < privateSelectedCount has 0 ∧
        sourceCount < privateSelectedCount has 0 := by
  intro has hChange sourceCount hPair
  have hDiag := ordinary_balanced_private_corner_residues (M := M) hB (root i) A
    corner r a hReg hCorner
  have hc := reduced_cap_top_gradient_residue B hB poles root μ hroot hi
  rw [← hTop] at hc
  exact (ordinary_balanced_signed_residue_count hB (root i) A c obs hBd hUpper
    (μ i) hμ hc has hDiag hChange sourceCount hPair).2

end SignedCount

end SkewRestorationBash
