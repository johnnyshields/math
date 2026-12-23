/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedProjection
import SkewRestorationBash.OrdinaryBalancedSource
import SkewRestorationBash.EmptyRibbonEnergy

/-!
# The two-cap energy for ordinary marked heads

`eq:two-cap-energy-EBE` compares two paths with distinct true endpoint fluxes. The low
fixed-unit term can be recovered from the full inverse contraction and all genuine positive
responses. No independent physical zero-letter derivative is needed.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

section Energy

variable {w M : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField
local notation "Shift" => ordinaryStrideShift CohField (w + 1)
local notation "Hraw" => Shields.toeplitzLower physicalLetters (w + 1)

private theorem balanced_raw_shift_expansion :
    Hraw = ∑ q ∈ Finset.range (w + 1), physicalLetters q • Shift q := by
  apply Matrix.ext
  intro i j
  simp only [Shields.toeplitzLower_apply, Matrix.sum_apply, Matrix.smul_apply,
    ordinaryStrideShift, Matrix.of_apply, smul_eq_mul]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, Finset.sum_eq_single (i.val - j.val)]
    · rw [ite_eq_left (by omega), mul_one]
    · intro q _ hq
      rw [ite_eq_right (by omega), mul_zero]
    · intro hn
      exact (hn (Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt i.isLt))).elim
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun q _ => by rw [ite_eq_right (by omega), mul_zero]

private theorem balanced_fixed_unit_trace_contraction (T X : Mat) (hX : X * Hraw * X = -X) :
    (∑ q ∈ Finset.range (w + 1), physicalLetters q * tracePair T (Shift q) X X) =
      -Matrix.trace (T * X) := by
  have h := congrArg (fun P : Mat => Matrix.trace (T * P)) hX
  rw [balanced_raw_shift_expansion] at h
  simpa only [tracePair, ← mul_assoc, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm,
    smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_neg, Matrix.trace_neg]
    using h

/-- The exact fixed-unit trace is paid by the physical contraction and the full set of
positive low traces. This also applies to the native reference/cap difference. -/
theorem balanced_fixed_unit_trace (T A B C D : Mat)
    (hA : A * Hraw * A = -A) (hB : B * Hraw * B = -B)
    (hC : C * Hraw * C = -C) (hD : D * Hraw * D = -D)
    (hs : A + B = C + D)
    (hp : ∀ q, 0 < q → q ≤ w →
      tracePair T (Shift q) A A + tracePair T (Shift q) B B =
        tracePair T (Shift q) C C + tracePair T (Shift q) D D) :
    tracePair T (Shift 0) A A + tracePair T (Shift 0) B B =
      tracePair T (Shift 0) C C + tracePair T (Shift 0) D D := by
  let f (q : ℕ) := tracePair T (Shift q) A A + tracePair T (Shift q) B B
  let g (q : ℕ) := tracePair T (Shift q) C C + tracePair T (Shift q) D D
  have h := congrArg (fun P : Mat => Matrix.trace (T * P)) hs
  simp only [mul_add, Matrix.trace_add] at h
  have ha := balanced_fixed_unit_trace_contraction T A hA
  have hb := balanced_fixed_unit_trace_contraction T B hB
  have hc := balanced_fixed_unit_trace_contraction T C hC
  have hd := balanced_fixed_unit_trace_contraction T D hD
  have he : (∑ q ∈ Finset.range (w + 1), physicalLetters q * f q) =
      ∑ q ∈ Finset.range (w + 1), physicalLetters q * g q := by
    simp only [f, g, mul_add, Finset.sum_add_distrib, ha, hb, hc, hd]
    linear_combination -h
  have hrest : (∑ q ∈ Finset.range w, physicalLetters (q + 1) * f (q + 1)) =
      ∑ q ∈ Finset.range w, physicalLetters (q + 1) * g (q + 1) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact congrArg (physicalLetters (q + 1) * ·)
      (hp (q + 1) (Nat.zero_lt_succ q) (Finset.mem_range.mp hq))
  rw [Finset.sum_range_succ', Finset.sum_range_succ', hrest,
    show physicalLetters 0 = 1 by rfl, one_mul, one_mul] at he
  exact add_left_cancel he

/-- For a cap defect, the signed self trace of a zero and its cap is a genuine
low observation. At zero shift the physical unit is recovered by contraction. -/
theorem balanced_low_trace_of_physical_sum (T : Mat) (A B C D : Mat)
    (hA : A * Hraw * A = -A) (hB : B * Hraw * B = -B)
    (hC : C * Hraw * C = -C) (hD : D * Hraw * D = -D)
    (hs : A + B = C + D)
    (hpositive : ∀ q, 0 < q → q ≤ w →
      tracePair T (Shift q) A A + tracePair T (Shift q) B B =
        tracePair T (Shift q) C C + tracePair T (Shift q) D D)
    (v : ℕ) (hv : v ≤ w) (ρ : CohField) :
    let S := Shift v - ρ • Shift w
    tracePair T S A A + tracePair T S B B = tracePair T S C C + tracePair T S D D := by
  have hu (q : ℕ) (hq : q ≤ w) :
      tracePair T (Shift q) A A + tracePair T (Shift q) B B =
        tracePair T (Shift q) C C + tracePair T (Shift q) D D := by
    cases q with
    | zero => exact balanced_fixed_unit_trace T A B C D hA hB hC hD hs hpositive
    | succ q => exact hpositive _ (Nat.zero_lt_succ q) hq
  have hl := hu v hv
  have hr := hu w le_rfl
  dsimp only
  simp only [tracePair, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at hl hr ⊢
  linear_combination hl - ρ * hr

/-- The equality of the original paired self and adjacent edge observations gives
exactly the two different endpoint fluxes in `eq:two-cap-energy-EBE`. -/
theorem balanced_two_cap_raw_energy (T Wm Wp Vm Vp : Mat)
    (H₁ H₂ F₁ F₂ : ℕ → Mat)
    (hWm : Commute T Wm) (hWp : Commute T Wp) (hVm : Commute T Vm) (hVp : Commute T Vp)
    (hedge : ∀ j < M, pathEdge T Wm (H₁ j) (H₁ (j + 1)) +
        pathEdge T Wp (H₂ j) (H₂ (j + 1)) =
      pathEdge T Vm (F₁ j) (F₁ (j + 1)) + pathEdge T Vp (F₂ j) (F₂ (j + 1)))
    (hself : ∀ j ≤ M, tracePair T T (H₁ j) (H₁ j) + tracePair T T (H₂ j) (H₂ j) =
      tracePair T T (F₁ j) (F₁ j) + tracePair T T (F₂ j) (F₂ j)) :
    let E (A B : ℕ → Mat) (W V : Mat) :=
      (∑ j ∈ Finset.range M, (tracePair T T (A (j + 1) - A j) (A (j + 1) - A j) +
        tracePair T T (B (j + 1) - B j) (B (j + 1) - B j))) -
      2 * (Matrix.trace (T * (A M - A 0) * W) + Matrix.trace (T * (B M - B 0) * V))
    E H₁ H₂ Wm Wp = E F₁ F₂ Vm Vp := by
  have he : pathEdgeTrace T Wm H₁ M + pathEdgeTrace T Wp H₂ M =
      pathEdgeTrace T Vm F₁ M + pathEdgeTrace T Vp F₂ M := by
    simp only [pathEdgeTrace, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [mul_add, Matrix.trace_add] using congrArg (fun P : Mat => Matrix.trace (T * P))
      (hedge j (Finset.mem_range.mp hj))
  have hs : pathSelfTrace T H₁ M + pathSelfTrace T H₂ M =
      pathSelfTrace T F₁ M + pathSelfTrace T F₂ M := by
    simp only [pathSelfTrace, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_range.mp hj
    linear_combination hself j h.le + hself (j + 1) (Nat.succ_le_of_lt h)
  have hm := path_polarization T Wm H₁ M hWm
  have hp := path_polarization T Wp H₂ M hWp
  have fm := path_polarization T Vm F₁ M hVm
  have fp := path_polarization T Vp F₂ M hVp
  dsimp only
  simp only [Finset.sum_add_distrib]
  linear_combination hm + hp - fm - fp + hs - 2 * he

private theorem balanced_shift_read (q : ℕ) (X : Mat) (i j : Seat) (h : q ≤ i.val) :
    (Shift q * X) i j = X ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ j := by
  classical
  let k : Seat := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    simp [ordinaryStrideShift, hk]
  · intro a _ ha
    have hne : i.val ≠ a.val + q := by
      intro hh
      apply ha
      exact Fin.ext (by change a.val = i.val - q; omega)
    simp [ordinaryStrideShift, hne]
  · simp

private theorem balanced_shift_read_of_lt (q : ℕ) (X : Mat) (i j : Seat) (h : i.val < q) :
    (Shift q * X) i j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ => by
    have hn : i.val ≠ k.val + q := by omega
    simp [ordinaryStrideShift, hn]

private theorem balanced_shift_high_zero {v q : ℕ} (X : Mat) (i j : Seat)
    (hbound : ∀ a b : Seat, a.val + v < b.val → X a b = 0) (hij : i.val + v < j.val + q) :
    (Shift q * X) i j = 0 := by
  by_cases h : q ≤ i.val
  · rw [balanced_shift_read q X i j h]
    exact hbound _ _ (by change i.val - q + v < j.val; omega)
  · exact balanced_shift_read_of_lt q X i j (by omega)

/-- If every maximal defect offset satisfies the exact EBE square identity, the entire
northeast triangle, including its diagonal, returns at all heads. Only the corner is
excluded from the observed tangents; its increment is zero by the actual corner inventory. -/
theorem ordinary_balanced_upper_of_two_cap_squares (X : ℕ → Mat) (ρ : ℕ → CohField)
    (hzero : X 0 = 0)
    (hcorner : ∀ j ≤ M, X j 0 (Fin.last w) = 0)
    (hsquare : ∀ v < w,
      (∀ j < M, ∀ a b : Seat, a.val + v < b.val → (X (j + 1) - X j) a b = 0) →
      let T := Shift v - ρ v • Shift w
      (∑ j ∈ Finset.range M, tracePair T T (X (j + 1) - X j) (X (j + 1) - X j)) = 0) :
    ∀ j ≤ M, ∀ a b : Seat, a ≤ b → X j a b = 0 := by
  classical
  let S := (Finset.range w).filter fun q => ∃ j < M, ∃ a b : Seat,
    b.val = a.val + q ∧ (X (j + 1) - X j) a b ≠ 0
  have hinc (j : ℕ) (hj : j < M) (a b : Seat) (hab : a ≤ b) :
      (X (j + 1) - X j) a b = 0 := by
    change a.val ≤ b.val at hab
    by_contra hn
    have hb := b.isLt
    have hlt : b.val - a.val < w := by
      by_contra! h
      have h₀ : a = 0 := Fin.ext (by change a.val = 0; omega)
      have h₁ : b = Fin.last w := Fin.ext (by change b.val = w; omega)
      exact hn (by simp only [h₀, h₁, Matrix.sub_apply, hcorner _ hj.le,
        hcorner _ (Nat.succ_le_of_lt hj), sub_self])
    have hS : b.val - a.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt, j, hj, a, b, by omega, hn⟩
    let v := S.max' ⟨_, hS⟩
    have hv : v ∈ S := Finset.max'_mem S ⟨_, hS⟩
    obtain ⟨hvlt, j', hj', a', b', hab', hn'⟩ := Finset.mem_filter.mp hv
    have hvw := Finset.mem_range.mp hvlt
    have hbound (k : ℕ) (hk : k < M) (i l : Seat) (h : i.val + v < l.val) :
        (X (k + 1) - X k) i l = 0 := by
      by_contra hne
      have hl := l.isLt
      by_cases hq : l.val - i.val < w
      · have hm : l.val - i.val ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hq, k, hk, i, l, by omega, hne⟩
        have hmax : l.val - i.val ≤ v := Finset.le_max' S _ hm
        omega
      · have h₀ : i = 0 := Fin.ext (by change i.val = 0; omega)
        have h₁ : l = Fin.last w := Fin.ext (by change l.val = w; omega)
        exact hne (by simp only [h₀, h₁, Matrix.sub_apply, hcorner _ hk.le,
          hcorner _ (Nat.succ_le_of_lt hk), sub_self])
    let T := Shift v - ρ v • Shift w
    let Y (k : ℕ) := X (k + 1) - X k
    have hlower (k : ℕ) (hk : k < M) (i l : Seat) (h : i < l) : (T * Y k) i l = 0 := by
      change i.val < l.val at h
      have hv' := balanced_shift_high_zero (Y k) i l (hbound k hk)
        (show i.val + v < l.val + v by omega)
      have hw' := balanced_shift_high_zero (Y k) i l (hbound k hk)
        (show i.val + v < l.val + w by omega)
      simp only [T, sub_mul, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, hv', hw',
        smul_zero, sub_self]
    have hsum : (∑ k : Fin M, ∑ i : Seat, ((T * Y k.val) i i) ^ 2) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ i : Seat, ((T * Y k) i i) ^ 2)]
      refine Eq.trans (Finset.sum_congr rfl fun k hk => ?_) (hsquare v hvw hbound)
      exact (tracePair_self_eq_sum_squares T (Y k) (hlower k (Finset.mem_range.mp hk))).symm
    let y (p : Fin M × Seat) := (T * Y p.1.val) p.2 p.2
    have hs : ∑ p, (y p) ^ 2 = 0 := by rw [Fintype.sum_prod_type]; exact hsum
    have hd := empty_eq_zero_of_sum_squares y hs (⟨j', hj'⟩, b')
    have hw' : (Shift w * Y j') b' b' = 0 :=
      balanced_shift_high_zero (Y j') b' b' (hbound j' hj') (by omega)
    change (T * Y j') b' b' = 0 at hd
    simp only [T, sub_mul, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, hw',
      smul_zero, sub_zero] at hd
    rw [balanced_shift_read v (Y j') b' b' (by omega)] at hd
    have hab'' : (⟨b'.val - v, (Nat.sub_le _ _).trans_lt b'.isLt⟩ : Seat) = a' :=
      Fin.ext (by change b'.val - v = a'.val; omega)
    rw [hab''] at hd
    exact hn' hd
  intro j
  induction j with
  | zero => intro _ a b _; rw [hzero, Matrix.zero_apply]
  | succ j ih =>
      intro hj a b hab
      have he := hinc j (Nat.lt_of_succ_le hj) a b hab
      exact (sub_eq_zero.mp he).trans (ih (Nat.le_of_succ_le hj) a b hab)

private theorem balanced_trace_swap (T X Y : Mat) : tracePair T T X Y = tracePair T T Y X := by
  simpa only [tracePair, mul_assoc] using Matrix.trace_mul_comm (T * X) (T * Y)

private theorem balanced_trace_add_right (T X Y Z : Mat) :
    tracePair T T X (Y + Z) = tracePair T T X Y + tracePair T T X Z := by
  simp only [tracePair, mul_add, Matrix.trace_add]

private theorem balanced_trace_add_left (T X Y Z : Mat) :
    tracePair T T (X + Y) Z = tracePair T T X Z + tracePair T T Y Z := by
  rw [balanced_trace_swap, balanced_trace_add_right, balanced_trace_swap T Z X,
    balanced_trace_swap T Z Y]

private theorem balanced_trace_sub_left (T X Y Z : Mat) :
    tracePair T T (X - Y) Z = tracePair T T X Z - tracePair T T Y Z := by
  simp only [tracePair, mul_sub, sub_mul, Matrix.trace_sub]

private theorem balanced_trace_sub_right (T X Y Z : Mat) :
    tracePair T T X (Y - Z) = tracePair T T X Y - tracePair T T X Z := by
  simp only [tracePair, mul_sub, Matrix.trace_sub]

private theorem balanced_trace_smul_left (T X Y : Mat) (a : CohField) :
    tracePair T T (a • X) Y = a * tracePair T T X Y := by
  simp only [tracePair, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]

private theorem balanced_trace_smul_right (T X Y : Mat) (a : CohField) :
    tracePair T T X (a • Y) = a * tracePair T T X Y := by
  rw [balanced_trace_swap, balanced_trace_smul_left, balanced_trace_swap T Y X]

private theorem balanced_trace_neg_left (T X Y : Mat) :
    tracePair T T (-X) Y = -tracePair T T X Y := by
  simp only [tracePair, mul_neg, neg_mul, Matrix.trace_neg]

private theorem balanced_trace_neg_right (T X Y : Mat) :
    tracePair T T X (-Y) = -tracePair T T X Y := by
  simp only [tracePair, mul_neg, Matrix.trace_neg]

private theorem balanced_sum_at {a : ℕ} (ha : a < M) (f : ℕ → CohField) :
    (∑ j ∈ Finset.range M, if j = a then f j else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    simp only [ite_eq_right hj]
  · exact fun h => (h (Finset.mem_range.mpr ha)).elim

/-- The increments of the two actual marked paths, with the distinct initial and
terminal corrections. Both endpoint head defects and live bits are zero. -/
theorem balanced_native_increment {Z A C U : Mat} (B X : ℕ → Mat) (ε : ℕ → CohField)
    (hM : 0 < M) (h0 : B 0 = Z - A) (hEnd : B M = Z - C)
    (hx0 : X 0 = 0) (hxM : X M = 0) (he0 : ε 0 = 0) (heM : ε M = 0)
    (hB : ∀ j, 0 < j → j < M → B j = Z + X j - ε j • U) :
    ∀ j < M, B (j + 1) - B j =
      X (j + 1) - X j + (if j = 0 then A else 0) -
        (if j = M - 1 then C else 0) - (ε (j + 1) - ε j) • U := by
  have hb (j : ℕ) (hj : j ≤ M) :
      B j = Z + X j - ε j • U - (if j = 0 then A else 0) -
        (if j = M then C else 0) := by
    by_cases h : j = 0
    · subst j
      simp [h0, hx0, he0, Nat.ne_of_lt hM]
    · by_cases h' : j = M
      · subst j
        simp [hEnd, hxM, heM, Nat.ne_of_gt hM]
      · simp [hB j (Nat.pos_of_ne_zero h) (lt_of_le_of_ne hj h'), h, h']
  intro j hj
  rw [hb _ hj.le, hb _ (Nat.succ_le_of_lt hj)]
  have h₁ : (j + 1 = M) ↔ (j = M - 1) := by omega
  simp only [Nat.succ_ne_zero, ite_false, ite_eq_right (Nat.ne_of_lt hj), h₁, sub_smul]
  abel

/-- Expanding the exact EBE sum over the two physical readings leaves two copies of
the genuine defect energy. Its boundary cross term is paired with the moving first
head, and the balanced live increments cancel without pointwise stationarity. -/
theorem balanced_two_cap_quadratic_expansion (hM : 2 ≤ M) (T A C A' C' U : Mat)
    (D : ℕ → Mat) (ε : ℕ → CohField)
    (hUU : tracePair T T U U = 0)
    (hAU : tracePair T T A U = 0) (hA'U : tracePair T T A' U = 0)
    (hCU : tracePair T T C U = 0) (hC'U : tracePair T T C' U = 0) :
    let E (j : ℕ) := D j + (if j = 0 then A else 0) -
      (if j = M - 1 then C else 0) - ε j • U
    let E' (j : ℕ) := -D j + (if j = 0 then A' else 0) -
      (if j = M - 1 then C' else 0) - ε j • U
    (∑ j ∈ Finset.range M, (tracePair T T (E j) (E j) + tracePair T T (E' j) (E' j))) =
      2 * (∑ j ∈ Finset.range M, tracePair T T (D j) (D j)) +
      (tracePair T T A A + tracePair T T A' A' +
        2 * tracePair T T (D 0) (A - A')) +
      (tracePair T T C C + tracePair T T C' C' -
        2 * tracePair T T (D (M - 1)) (C - C')) := by
  intro E E'
  have hLast : M - 1 < M := by omega
  have hLeading : 0 < M := by omega
  have hnot₀ : (0 : ℕ) ≠ M - 1 := by omega
  have hN (j : ℕ) :
      tracePair T T (E j) (E j) + tracePair T T (E' j) (E' j) =
        2 * tracePair T T (D j) (D j) +
        (if j = 0 then tracePair T T A A + tracePair T T A' A' +
          2 * tracePair T T (D j) (A - A') else 0) +
        (if j = M - 1 then tracePair T T C C + tracePair T T C' C' -
          2 * tracePair T T (D j) (C - C') else 0) := by
    have hUA := (balanced_trace_swap T U A).trans hAU
    have hUA' := (balanced_trace_swap T U A').trans hA'U
    have hUC := (balanced_trace_swap T U C).trans hCU
    have hUC' := (balanced_trace_swap T U C').trans hC'U
    have hUD := balanced_trace_swap T U (D j)
    by_cases hj : j = 0
    · subst j
      simp only [E, E', ite_true, ite_eq_right hnot₀, sub_zero, add_zero]
      simp only [
        balanced_trace_add_left, balanced_trace_add_right, balanced_trace_sub_left,
        balanced_trace_sub_right, balanced_trace_smul_left, balanced_trace_smul_right,
        balanced_trace_neg_left, balanced_trace_neg_right, hUU, hAU, hA'U, hUA, hUA',
        hUD, balanced_trace_swap T A (D 0), balanced_trace_swap T A' (D 0)]
      ring
    · by_cases hk : j = M - 1
      · subst j
        simp only [E, E', ite_true, ite_eq_right (Ne.symm hnot₀), add_zero]
        simp only [
          balanced_trace_sub_left, balanced_trace_sub_right, balanced_trace_smul_left,
          balanced_trace_smul_right, balanced_trace_neg_left, balanced_trace_neg_right,
          hUU, hCU, hC'U, hUC, hUC', hUD, balanced_trace_swap T C (D (M - 1)),
          balanced_trace_swap T C' (D (M - 1))]
        ring
      · simp only [E, E', ite_eq_right hj, ite_eq_right hk, sub_zero, add_zero,
          balanced_trace_sub_left,
          balanced_trace_sub_right, balanced_trace_smul_left, balanced_trace_smul_right,
          balanced_trace_neg_left, balanced_trace_neg_right, hUU, hUD]
        ring
  calc
    _ = ∑ j ∈ Finset.range M, (2 * tracePair T T (D j) (D j) +
        (if j = 0 then tracePair T T A A + tracePair T T A' A' +
          2 * tracePair T T (D j) (A - A') else 0) +
        (if j = M - 1 then tracePair T T C C + tracePair T T C' C' -
          2 * tracePair T T (D j) (C - C') else 0)) :=
      Finset.sum_congr rfl fun j _ => hN j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, balanced_sum_at hLeading,
        balanced_sum_at hLast]

/-- The EBC reference baseline uses only the original paired zero sum, the paired
initial cap sum, and the genuine low self observations of those references. -/
theorem balanced_EBE_baseline (T Z Z' I I' F F' J J' : Mat)
    (hz : Z + Z' = F + F') (hi : I + I' = J + J')
    (hqz : tracePair T T Z Z + tracePair T T Z' Z' =
      tracePair T T F F + tracePair T T F' F')
    (hqi : tracePair T T I I + tracePair T T I' I' =
      tracePair T T J J + tracePair T T J' J') :
    let K (Z Z' I I' : Mat) :=
      tracePair T T (Z - I) (Z - I) + tracePair T T (Z' - I') (Z' - I') -
        tracePair T T ((Z - I) - (Z' - I')) (Z - Z')
    K Z Z' I I' = K F F' J J' := by
  intro K
  have hs : (Z - I) + (Z' - I') = (F - J) + (F' - J') := by
    calc
      _ = (Z + Z') - (I + I') := by abel
      _ = _ := by rw [hz, hi]; abel
  have h := congrArg₂ (tracePair T T) hs hz
  have hbase (A B C D : Mat) :
      K A B C D = tracePair T T C C + tracePair T T D D -
        (tracePair T T A A + tracePair T T B B) +
        tracePair T T ((A - C) + (B - D)) (A + B) := by
    simp only [K, balanced_trace_sub_left, balanced_trace_sub_right,
      balanced_trace_add_left, balanced_trace_add_right, balanced_trace_swap T A C,
      balanced_trace_swap T B D]
    ring
  rw [hbase, hbase, hqz, hqi, h]

private theorem balanced_trace_row_tensor (T X : Mat) (a b : Seat → CohField) :
    tracePair T T X (Matrix.vecMulVec a b) =
      b ⬝ᵥ (T *ᵥ (X *ᵥ (T *ᵥ a))) := by
  rw [tracePair, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm]

private theorem balanced_tensor_flux (T W : Mat) (a b : Seat → CohField) (hc : Commute T W) :
    Matrix.trace (T * Matrix.vecMulVec a b * W) = b ⬝ᵥ (T *ᵥ (W *ᵥ a)) := by
  calc
    _ = Matrix.trace (W * (T * Matrix.vecMulVec a b)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((T * W) * Matrix.vecMulVec a b) := by rw [← mul_assoc, hc.eq]
    _ = _ := by rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm]

private theorem balanced_row_dot_mulVec (b a : Seat → CohField) (T : Mat) :
    (b ᵥ* T) ⬝ᵥ a = b ⬝ᵥ (T *ᵥ a) := by
  classical
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- Both own fluxes are evaluated against their own actual first-head motion.
The `Z` part is the baseline and the `X` part is precisely twice the initial
boundary-defect pairing. -/
theorem balanced_moving_head_flux (T : Mat) (Z Z' X : Mat) (ρ b b' r r' : Seat → CohField)
    (L : (Seat → CohField) →+ Mat)
    (hL : ∀ x, L x *ᵥ (Pi.single 0 1 : Seat → CohField) = x)
    (hc : ∀ x, Commute T (L x)) (hcomm : ∀ x y, L x *ᵥ y = L y *ᵥ x)
    (hr : ρ ᵥ* L b = r') (hr' : ρ ᵥ* L b' = r) :
    let e : Seat → CohField := Pi.single 0 1
    let τ := T *ᵥ e
    let A := Matrix.vecMulVec e r
    let A' := Matrix.vecMulVec e r'
    let C := Matrix.vecMulVec b ρ
    let C' := Matrix.vecMulVec b' ρ
    Matrix.trace (T * (A - C) * L ((Z + X) *ᵥ τ)) +
        Matrix.trace (T * (A' - C') * L ((Z' - X) *ᵥ τ)) =
      tracePair T T (A - A') (Z - Z') + 2 * tracePair T T X (A - A') := by
  intro e τ A A' C C'
  have hA (y : Seat → CohField) : Matrix.trace (T * A * L y) = r ⬝ᵥ (T *ᵥ y) := by
    rw [balanced_tensor_flux T (L y) e r (hc y), hL]
  have hA' (y : Seat → CohField) : Matrix.trace (T * A' * L y) = r' ⬝ᵥ (T *ᵥ y) := by
    rw [balanced_tensor_flux T (L y) e r' (hc y), hL]
  have hC (y : Seat → CohField) : Matrix.trace (T * C * L y) = r' ⬝ᵥ (T *ᵥ y) := by
    rw [balanced_tensor_flux T (L y) b ρ (hc y), hcomm, Matrix.mulVec_mulVec,
      (hc b).eq, ← Matrix.mulVec_mulVec, ← balanced_row_dot_mulVec, hr]
  have hC' (y : Seat → CohField) : Matrix.trace (T * C' * L y) = r ⬝ᵥ (T *ᵥ y) := by
    rw [balanced_tensor_flux T (L y) b' ρ (hc y), hcomm, Matrix.mulVec_mulVec,
      (hc b').eq, ← Matrix.mulVec_mulVec, ← balanced_row_dot_mulVec, hr']
  have hPair (Y : Mat) :
      tracePair T T Y (A - A') = r ⬝ᵥ (T *ᵥ (Y *ᵥ τ)) - r' ⬝ᵥ (T *ᵥ (Y *ᵥ τ)) := by
    rw [balanced_trace_sub_right, balanced_trace_row_tensor T Y e r,
      balanced_trace_row_tensor T Y e r']
  have hsub (y z : Seat → CohField) (k : Seat → CohField) :
      k ⬝ᵥ (T *ᵥ (y - z)) = (k ⬝ᵥ (T *ᵥ y)) - (k ⬝ᵥ (T *ᵥ z)) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub]
  have hadd (y z : Seat → CohField) (k : Seat → CohField) :
      k ⬝ᵥ (T *ᵥ (y + z)) = (k ⬝ᵥ (T *ᵥ y)) + (k ⬝ᵥ (T *ᵥ z)) := by
    simp only [Matrix.mulVec_add, dotProduct_add]
  rw [balanced_trace_swap T (A - A') (Z - Z'), hPair, hPair]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, hA, hA', hC, hC', Matrix.add_mulVec,
    Matrix.sub_mulVec, hadd, hsub]
  ring

/-- Vanishing of the live correction terms follows from the physical choice
`ρ · τ = 0`; the own endpoint corrections have their full row/column support. -/
theorem balanced_live_flux_null (T : Mat) (τ ρ r r' b b' : Seat → CohField)
    (χ : CohField) (hτ : T *ᵥ (Pi.single 0 1 : Seat → CohField) = τ)
    (hρ : ρ ⬝ᵥ τ = 0) :
    let e : Seat → CohField := Pi.single 0 1
    let U := χ⁻¹ • Matrix.vecMulVec e ρ
    let A := Matrix.vecMulVec e r
    let A' := Matrix.vecMulVec e r'
    let C := Matrix.vecMulVec b ρ
    let C' := Matrix.vecMulVec b' ρ
    U *ᵥ τ = 0 ∧ tracePair T T U U = 0 ∧ tracePair T T A U = 0 ∧
      tracePair T T A' U = 0 ∧ tracePair T T C U = 0 ∧ tracePair T T C' U = 0 := by
  intro e U A A' C C'
  have read (a b : Seat → CohField) :
      Matrix.vecMulVec a b *ᵥ τ = (b ⬝ᵥ τ) • a := by
    funext i
    change (∑ j, (a i * b j) * τ j) = (∑ j, b j * τ j) * a i
    rw [mul_comm _ (a i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hU : U *ᵥ τ = 0 := by
    rw [show U = χ⁻¹ • Matrix.vecMulVec e ρ from rfl, Matrix.smul_mulVec, read,
      hρ, zero_smul, smul_zero]
  have hC : C *ᵥ τ = 0 := by simp only [C, read, hρ, zero_smul]
  have hC' : C' *ᵥ τ = 0 := by simp only [C', read, hρ, zero_smul]
  have h1 (Y : Mat) (hY : Y *ᵥ τ = 0) : tracePair T T Y U = 0 := by
    rw [show U = χ⁻¹ • Matrix.vecMulVec e ρ from rfl, balanced_trace_smul_right,
      balanced_trace_row_tensor, show T *ᵥ e = τ from hτ, hY, Matrix.mulVec_zero,
      dotProduct_zero, mul_zero]
  have h2 (s : Seat → CohField) : tracePair T T (Matrix.vecMulVec e s) U = 0 := by
    have he : T *ᵥ e = τ := hτ
    rw [show U = χ⁻¹ • Matrix.vecMulVec e ρ from rfl, balanced_trace_smul_right,
      balanced_trace_row_tensor, he, read, Matrix.mulVec_smul, he, dotProduct_smul, hρ,
      smul_zero, mul_zero]
  exact ⟨hU, h1 U hU, h2 r, h2 r', h1 C hC, h1 C' hC'⟩

private theorem balanced_cap_turn_trace (A : Mat) : Matrix.trace (ordinaryCapTurn A) =
    Matrix.trace A := by
  unfold Matrix.trace
  change (∑ i : Seat, A i.rev i.rev) = ∑ i : Seat, A i i
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

private theorem balanced_cap_turn_mul (A B : Mat) :
    ordinaryCapTurn (A * B) = ordinaryCapTurn B * ordinaryCapTurn A := by
  simp only [ordinaryCapTurn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

private theorem balanced_cap_turn_shift (q : ℕ) : ordinaryCapTurn (Shift q) = Shift q := by
  apply Matrix.ext
  intro i j
  change (Shift q) j.rev i.rev = (Shift q) i j
  have hi := i.isLt
  have hj := j.isLt
  have he : j.rev.val = i.rev.val + q ↔ i.val = j.val + q := by
    simp only [Fin.val_rev]
    omega
  simp only [ordinaryStrideShift, Matrix.of_apply, he]

private theorem balanced_power_toeplitz_comm (a b : ℕ → CohField) (k : ℕ) :
    Commute (Shields.toeplitzLower a k) (Shields.toeplitzLower b k) := by
  change Shields.toeplitzLower a k * Shields.toeplitzLower b k =
    Shields.toeplitzLower b k * Shields.toeplitzLower a k
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext i
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun j => b (i - j) * a j) (i + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hk := Finset.mem_range_succ_iff.mp hj
  rw [show i + 1 - 1 - j = i - j by omega, show i - (i - j) = j by omega, mul_comm]

private theorem balanced_shift_toeplitz (q : ℕ) :
    Shift q = Shields.toeplitzLower (fun i => if i = q then 1 else 0) (w + 1) := by
  apply Matrix.ext
  intro i j
  by_cases h : j.val ≤ i.val
  · have he : i.val = j.val + q ↔ i.val - j.val = q := by omega
    simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply, h, ite_true, he]
  · have he : i.val ≠ j.val + q := by omega
    simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply, h, he, ite_false]

/-- The true whole cap-product normalization preserves the EBE quadratic pairing
under reflection. The opposite-read endpoint is not separately renormalized. -/
theorem balanced_reflection_preserves_energy (g h : (PowerSeries CohField)ˣ)
    (X Y : Mat) (v : ℕ) (ρ : CohField) :
    let T := Shift v - ρ • Shift w
    tracePair T T (ordinaryCapFrameTurn g h X) (ordinaryCapFrameTurn g h Y) =
      tracePair T T X Y := by
  let B := capSeriesGauge w (h * g)
  let T := Shift v - ρ • Shift w
  have hT : ordinaryCapTurn T = T := by
    change ordinaryCapTurn (Shift v) - ρ • ordinaryCapTurn (Shift w) = T
    rw [balanced_cap_turn_shift, balanced_cap_turn_shift]
  have hcomm (B : PowerSeries CohField) : Commute T (powerSeriesToeplitz w B) := by
    change Commute (Shift v - ρ • Shift w)
      (Shields.toeplitzLower (fun n => PowerSeries.coeff n B) (w + 1))
    rw [balanced_shift_toeplitz v, balanced_shift_toeplitz w]
    exact (balanced_power_toeplitz_comm _ _ _).sub_left
      ((balanced_power_toeplitz_comm _ _ _).smul_left ρ)
  have hc : Commute T (B : Mat) := hcomm _
  have hci : Commute T (↑B⁻¹ : Mat) := hcomm _
  let U := ordinaryCapTurn X
  let V := ordinaryCapTurn Y
  let B₀ : Mat := B
  let B₁ : Mat := ↑B⁻¹
  have hB : B₀ * B₁ = 1 := B.mul_inv
  have hp : B₀ * T * B₁ = T := by
    rw [← hc.eq, mul_assoc, hB, mul_one]
  have hmul : T * (B₁ * U * B₀) * T * (B₁ * V * B₀) =
      B₁ * (T * U * T * V) * B₀ := by
    calc
      _ = (T * B₁) * U * (B₀ * T * B₁) * V * B₀ := by noncomm_ring
      _ = _ := by rw [hci.eq, hp]; noncomm_ring
  change Matrix.trace (T * (B₁ * U * B₀) * T * (B₁ * V * B₀)) = _
  rw [hmul, Matrix.trace_mul_comm (B₁ * (T * U * T * V)) B₀, ← mul_assoc, hB, one_mul]
  have ht := balanced_cap_turn_trace (T * Y * T * X)
  simp only [balanced_cap_turn_mul, hT] at ht
  unfold tracePair
  calc
    _ = Matrix.trace (U * (T * V * T)) := by
      simpa only [mul_assoc] using Matrix.trace_mul_comm (T : Mat) (U * (T * V))
    _ = Matrix.trace (T * Y * T * X) := by simpa only [U, V, mul_assoc] using ht
    _ = _ := balanced_trace_swap T Y X

/-- A returned trace baseline and the exact two-cap boundary algebra force the sum
of genuine adjacent defect squares. The source is a native path, not a path with
its true caps replaced by interior constants. -/
theorem ordinary_balanced_squares_of_EBE (hM : 2 ≤ M) (T : Mat)
    (H H' F F' X : ℕ → Mat) (ε : ℕ → CohField)
    (Z Z' S S' A A' B B' C C' E E' U : Mat)
    (W W' V V' : Mat)
    (hx0 : X 0 = 0) (hxM : X M = 0) (he0 : ε 0 = 0) (heM : ε M = 0)
    (hFirst : H 0 = Z - A ∧ H' 0 = Z' - A' ∧ F 0 = S - B ∧ F' 0 = S' - B')
    (hLast : H M = Z - C ∧ H' M = Z' - C' ∧ F M = S - E ∧ F' M = S' - E')
    (hNative : ∀ j, 0 < j → j < M →
      H j = Z + X j - ε j • U ∧ H' j = Z' - X j - ε j • U ∧
        F j = S - ε j • U ∧ F' j = S' - ε j • U)
    (hNull : tracePair T T U U = 0 ∧ tracePair T T A U = 0 ∧ tracePair T T A' U = 0 ∧
      tracePair T T B U = 0 ∧ tracePair T T B' U = 0 ∧ tracePair T T C U = 0 ∧
      tracePair T T C' U = 0 ∧ tracePair T T E U = 0 ∧ tracePair T T E' U = 0)
    (hTurn : tracePair T T C C + tracePair T T C' C' =
      tracePair T T A A + tracePair T T A' A')
    (hTurnF : tracePair T T E E + tracePair T T E' E' =
      tracePair T T B B + tracePair T T B' B')
    (hCross : tracePair T T (X (M - 1)) (C - C') = tracePair T T (X 1) (A - A'))
    (hFlux : Matrix.trace (T * (A - C) * W) + Matrix.trace (T * (A' - C') * W') =
        tracePair T T (A - A') (Z - Z') + 2 * tracePair T T (X 1) (A - A'))
    (hFluxF : Matrix.trace (T * (B - E) * V) + Matrix.trace (T * (B' - E') * V') =
        tracePair T T (B - B') (S - S'))
    (hBase : tracePair T T A A + tracePair T T A' A' - tracePair T T (A - A') (Z - Z') =
      tracePair T T B B + tracePair T T B' B' - tracePair T T (B - B') (S - S'))
    (hW : Commute T W) (hW' : Commute T W') (hV : Commute T V) (hV' : Commute T V')
    (hedge : ∀ j < M, pathEdge T W (H j) (H (j + 1)) +
        pathEdge T W' (H' j) (H' (j + 1)) =
      pathEdge T V (F j) (F (j + 1)) + pathEdge T V' (F' j) (F' (j + 1)))
    (hself : ∀ j ≤ M, tracePair T T (H j) (H j) + tracePair T T (H' j) (H' j) =
      tracePair T T (F j) (F j) + tracePair T T (F' j) (F' j)) :
    (∑ j ∈ Finset.range M, tracePair T T (X (j + 1) - X j) (X (j + 1) - X j)) = 0 := by
  let D (j : ℕ) := X (j + 1) - X j
  let δε (j : ℕ) := ε (j + 1) - ε j
  have hM₀ : 0 < M := by omega
  have im := balanced_native_increment H X ε hM₀ hFirst.1 hLast.1 hx0 hxM he0 heM
    (fun j hj h => (hNative j hj h).1)
  have ip := balanced_native_increment H' (fun j => -X j) ε hM₀ hFirst.2.1 hLast.2.1
    (by simp [hx0]) (by simp [hxM]) he0 heM
    (fun j hj h => by simpa only [sub_eq_add_neg] using (hNative j hj h).2.1)
  have fm := balanced_native_increment F (fun _ => 0) ε hM₀ hFirst.2.2.1 hLast.2.2.1
    rfl rfl he0 heM (fun j hj h => by simpa using (hNative j hj h).2.2.1)
  have fp := balanced_native_increment F' (fun _ => 0) ε hM₀ hFirst.2.2.2 hLast.2.2.2
    rfl rfl he0 heM (fun j hj h => by simpa using (hNative j hj h).2.2.2)
  obtain ⟨hUU, hAU, hA'U, hBU, hB'U, hCU, hC'U, hEU, hE'U⟩ := hNull
  have h := balanced_two_cap_raw_energy T W W' V V' H H' F F' hW hW' hV hV' hedge hself
  dsimp only at h
  have hr₁ : H M - H 0 = A - C := by rw [hFirst.1, hLast.1]; abel
  have hr₂ : H' M - H' 0 = A' - C' := by rw [hFirst.2.1, hLast.2.1]; abel
  have hr₃ : F M - F 0 = B - E := by rw [hFirst.2.2.1, hLast.2.2.1]; abel
  have hr₄ : F' M - F' 0 = B' - E' := by rw [hFirst.2.2.2, hLast.2.2.2]; abel
  rw [hr₁, hr₂, hr₃, hr₄, hFlux, hFluxF] at h
  have eh := balanced_two_cap_quadratic_expansion hM T A C A' C' U D δε
    hUU hAU hA'U hCU hC'U
  have ef := balanced_two_cap_quadratic_expansion hM T B E B' E' U (fun _ => 0) δε
    hUU hBU hB'U hEU hE'U
  have hqh :
      (∑ j ∈ Finset.range M, (tracePair T T (H (j + 1) - H j) (H (j + 1) - H j) +
        tracePair T T (H' (j + 1) - H' j) (H' (j + 1) - H' j))) =
        2 * (∑ j ∈ Finset.range M, tracePair T T (D j) (D j)) +
        (tracePair T T A A + tracePair T T A' A' + 2 * tracePair T T (X 1) (A - A')) +
        (tracePair T T A A + tracePair T T A' A' + 2 * tracePair T T (X 1) (A - A')) := by
    dsimp only at eh
    have hz : D (M - 1) = -X (M - 1) := by
      dsimp only [D]
      rw [Nat.sub_add_cancel (by omega), hxM, zero_sub]
    rw [show D 0 = X 1 by simp [D, hx0], hz, balanced_trace_neg_left, hCross, hTurn] at eh
    calc
      _ = ∑ j ∈ Finset.range M,
          (tracePair T T
              (D j + (if j = 0 then A else 0) - (if j = M - 1 then C else 0) - δε j • U)
              (D j + (if j = 0 then A else 0) - (if j = M - 1 then C else 0) - δε j • U) +
            tracePair T T
              (-D j + (if j = 0 then A' else 0) - (if j = M - 1 then C' else 0) - δε j • U)
              (-D j + (if j = 0 then A' else 0) - (if j = M - 1 then C' else 0) - δε j • U)) :=
        Finset.sum_congr rfl fun j hj => by
          rw [im j (Finset.mem_range.mp hj), ip j (Finset.mem_range.mp hj),
            show -X (j + 1) - -X j = -D j by dsimp only [D]; abel]
      _ = _ := by rw [eh]; ring
  have hqf :
      (∑ j ∈ Finset.range M, (tracePair T T (F (j + 1) - F j) (F (j + 1) - F j) +
        tracePair T T (F' (j + 1) - F' j) (F' (j + 1) - F' j))) =
        2 * (tracePair T T B B + tracePair T T B' B') := by
    dsimp only at ef
    have hz (Y : Mat) : tracePair T T 0 Y = 0 := by simp [tracePair]
    simp only [hz, Finset.sum_const_zero, mul_zero, zero_add, add_zero, sub_zero, neg_zero] at ef
    rw [hTurnF] at ef
    let f (j : ℕ) : Mat := (if j = 0 then B else 0) -
      (if j = M - 1 then E else 0) - δε j • U
    let f' (j : ℕ) : Mat := (if j = 0 then B' else 0) -
      (if j = M - 1 then E' else 0) - δε j • U
    calc
      _ = ∑ j ∈ Finset.range M, (tracePair T T (f j) (f j) + tracePair T T (f' j) (f' j)) :=
        Finset.sum_congr rfl fun j hj => by
          rw [fm j (Finset.mem_range.mp hj), fp j (Finset.mem_range.mp hj)]
          simp only [f, f', δε, sub_self, zero_add]
      _ = _ := ef.trans (by ring)
  rw [hqh, hqf] at h
  have hz : 2 * (∑ j ∈ Finset.range M, tracePair T T (D j) (D j)) = 0 := by
    linear_combination h - 2 * hBase
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

noncomputable local instance (priority := 1100) balancedEnergyIntModule
    {K : Type*} [CommRing K] [Algebra ℤ K] : Module ℤ K := Algebra.toModule

/-- The moving multiplier of a genuine finite marked column. -/
noncomputable def balancedMarkedMultiplier : (Seat → CohField) →+ Mat where
  toFun x := Shields.toeplitzLower (columnCoefficients x) (w + 1)
  map_zero' := by
    apply Matrix.ext
    intro i j
    by_cases h : j.val ≤ i.val
    · have hk := (Nat.sub_le i.val j.val).trans_lt i.isLt
      simp [Shields.toeplitzLower_apply, h, columnCoefficients, hk]
    · simp [Shields.toeplitzLower_apply, h]
  map_add' x y := by
    apply Matrix.ext
    intro i j
    by_cases h : j.val ≤ i.val
    · have hk := (Nat.sub_le i.val j.val).trans_lt i.isLt
      simp [Shields.toeplitzLower_apply, h, columnCoefficients, hk]
    · simp [Shields.toeplitzLower_apply, h]

private theorem balanced_multiplier_first (x : Seat → CohField) :
    balancedMarkedMultiplier x *ᵥ Pi.single 0 1 = x := by
  change Shields.toeplitzLower (columnCoefficients x) (w + 1) *ᵥ Pi.single 0 1 = x
  rw [toeplitz_lower_mulVec_first]
  exact funext fun i => dite_eq_left i.isLt

private theorem balanced_multiplier_column_comm (x y : Seat → CohField) :
    balancedMarkedMultiplier x *ᵥ y = balancedMarkedMultiplier y *ᵥ x := by
  have hc : Commute (balancedMarkedMultiplier x) (balancedMarkedMultiplier y) :=
    balanced_power_toeplitz_comm _ _ _
  calc
    _ = balancedMarkedMultiplier x *ᵥ (balancedMarkedMultiplier y *ᵥ Pi.single 0 1) := by
      rw [balanced_multiplier_first]
    _ = balancedMarkedMultiplier y *ᵥ (balancedMarkedMultiplier x *ᵥ Pi.single 0 1) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc.eq]
    _ = _ := by rw [balanced_multiplier_first]

private theorem balanced_tangent_commutes (v : ℕ) (ρ : CohField) (a : ℕ → CohField) :
    Commute (Shift v - ρ • Shift w) (Shields.toeplitzLower a (w + 1)) := by
  rw [balanced_shift_toeplitz v, balanced_shift_toeplitz w]
  exact (balanced_power_toeplitz_comm _ _ _).sub_left
    ((balanced_power_toeplitz_comm _ _ _).smul_left ρ)

private theorem balanced_multiplier_smul (c : CohField) (x : Seat → CohField) :
    balancedMarkedMultiplier (c • x) = c • balancedMarkedMultiplier x := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (columnCoefficients (c • x)) (w + 1) i j =
    c * Shields.toeplitzLower (columnCoefficients x) (w + 1) i j
  by_cases h : j.val ≤ i.val
  · have hk := (Nat.sub_le i.val j.val).trans_lt i.isLt
    simp [Shields.toeplitzLower_apply, h, columnCoefficients, hk, Pi.smul_apply, smul_eq_mul]
  · simp [Shields.toeplitzLower_apply, h]

private theorem balanced_shift_first (q : Seat) :
    Shift q.val *ᵥ Pi.single 0 1 = (Pi.single q 1 : Seat → CohField) := by
  rw [Matrix.mulVec_single_one]
  funext i
  change (if i.val = (0 : Seat).val + q.val then (1 : CohField) else 0) =
    (Pi.single q 1 : Seat → CohField) i
  by_cases h : i = q
  · subst i
    simp
  · have h' : i.val ≠ q.val := fun he => h (Fin.ext he)
    simp [h, h', Pi.single_eq_of_ne]

private theorem balanced_tangent_column (v : Seat) (c : CohField) :
    (Shift v.val - c • Shift w) *ᵥ Pi.single 0 1 =
      Pi.single v 1 - c • (Pi.single (Fin.last w) 1 : Seat → CohField) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, balanced_shift_first]
  exact congrArg (fun x : Seat → CohField => Pi.single v 1 - c • x)
    (balanced_shift_first (Fin.last w))

/-- The genuine two-raw tangent annihilates the common last row of the cap product. -/
theorem balanced_tangent_row_zero (ρ : Seat → CohField) (hρ : ρ (Fin.last w) = 1) (v : Seat) :
    ρ ⬝ᵥ ((Shift v.val - ρ v • Shift w) *ᵥ Pi.single 0 1) = 0 := by
  rw [balanced_tangent_column, dotProduct_sub, dotProduct_smul]
  simp [hρ, smul_eq_mul]

private theorem balanced_multiplier_of_coframe_column (p : PowerSeries CohField) :
    balancedMarkedMultiplier (coframeColumn w p) = powerSeriesToeplitz w p := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (columnCoefficients (coframeColumn w p)) (w + 1) i j =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k p) (w + 1) i j
  by_cases h : j.val ≤ i.val
  · have hlt := (Nat.sub_le i.val j.val).trans_lt i.isLt
    simp [h, columnCoefficients, hlt, coframeColumn]
  · simp [h]

/-- The opposite native zero row is the product-cap row times the own zero column's
multiplier. Only the complete quadratic pinch, not either individual slope, vanishes. -/
theorem balanced_compensated_zero_row (g h : (PowerSeries CohField)ˣ)
    (R d e : PowerSeries CohField) (χ : CohField)
    (hh : (h : PowerSeries CohField) = R + PowerSeries.C χ * e)
    (hq : ∀ n ≤ w, (PowerSeries.coeff n) (d * e) = 0) :
    coframeRow w ((g : PowerSeries CohField) * (h : PowerSeries CohField)) ᵥ*
        balancedMarkedMultiplier (coframeColumn w ((↑g⁻¹ : PowerSeries CohField) * d)) =
      coframeRow w (R * d) := by
  rw [balanced_multiplier_of_coframe_column, ordinary_opposite_row_compensation]
  funext j
  have h := Nat.lt_succ_iff.mp j.rev.isLt
  rw [coframeRow, coframeRow, coframeColumn, coframeColumn, hh, add_mul, mul_assoc,
    map_add, PowerSeries.coeff_C_mul, mul_comm e d, hq _ h, mul_zero, add_zero]

/-- The actual cap-product turn is additive on differences. -/
theorem balanced_frame_turn_sub (g h : (PowerSeries CohField)ˣ) (A B : Mat) :
    ordinaryCapFrameTurn g h (A - B) =
      ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  change
    powerSeriesToeplitz w (↑((h * g)⁻¹) : PowerSeries CohField) *
        (ordinaryCapTurn A - ordinaryCapTurn B) * powerSeriesToeplitz w (↑(h * g)) = _
  simp only [ordinaryCapFrameTurn, mul_sub, sub_mul]

/-- The two physical boundary-defect cross terms agree by the actual cap-product turn. -/
theorem balanced_reflected_boundary_cross (g h : (PowerSeries CohField)ˣ)
    (A A' X : Mat) (v : ℕ) (c : CohField) :
    let T := Shift v - c • Shift w
    let ψ := ordinaryCapFrameTurn g h
    tracePair T T (-ψ X) (ψ A' - ψ A) = tracePair T T X (A - A') := by
  intro T ψ
  rw [← balanced_frame_turn_sub, balanced_trace_neg_left]
  have he := balanced_reflection_preserves_energy g h X (A' - A) v c
  change tracePair T T (ψ X) (ψ (A' - A)) = tracePair T T X (A' - A) at he
  rw [he, balanced_trace_sub_right, balanced_trace_sub_right, neg_sub]

section PhysicalWindows

variable {N a : ℕ}
local notation "Whole" => Matrix (Fin (N + 1)) (Fin (N + 1)) CohField

private theorem balanced_physical_mul_cut (A B : Whole) {L : ℕ}
    (hA : ordinarySeatCut A L) (hB : ordinarySeatCut B L) : ordinarySeatCut (A * B) L := by
  intro i j hi hj
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.val < L
  · rw [hB k j hk hj, mul_zero]
  · rw [hA i k hi (by omega), zero_mul]

private theorem balanced_physical_raw_cut (L : ℕ) :
    ordinarySeatCut (physicalRawMatrix (N + 1)) L := by
  intro i j hi hj
  change Shields.toeplitzLower physicalLetters (N + 1) i j = 0
  rw [Shields.toeplitzLower_apply, ite_eq_right (by omega)]

private theorem balanced_raw_window (h : a + (w + 1) ≤ N + 1) :
    (physicalRawMatrix (N + 1)).submatrix (strideWindow h) (strideWindow h) = Hraw := by
  apply Matrix.ext
  intro i j
  simp only [physicalRawMatrix, Matrix.submatrix_apply, Shields.toeplitzLower_apply]
  change (if a + j.val ≤ a + i.val then physicalLetters (a + i.val - (a + j.val))
    else 0) = _
  have hi : a + j.val ≤ a + i.val ↔ j.val ≤ i.val := by omega
  have hj : a + i.val - (a + j.val) = i.val - j.val := by omega
  simp only [hi, hj]

private theorem balanced_cap_contract (B : PhysicalCoframeCap N) :
    B.normalized * physicalRawMatrix (N + 1) * B.normalized = -B.normalized := by
  have hG : Commute (B.gauge : Whole) (physicalRawMatrix (N + 1)) :=
    balanced_power_toeplitz_comm B.coefficients physicalLetters (N + 1)
  exact normalized_inverse_contract B.gauge B.negativeInverse _ hG
    (embedded_negative_inverse_contract B.rowEmbedding B.colEmbedding _ B.inverse
      B.raw_mul_inverse)

/-- Compress the full physical inverse contraction between the two actual cuts,
including the terminal-inclusive marked band. -/
theorem balanced_window_contract (B : PhysicalCoframeCap N) (h : a + (w + 1) ≤ N + 1)
    (hL : ordinarySeatCut B.normalized a) (hR : ordinarySeatCut B.normalized (a + (w + 1))) :
    let Q := B.normalized.submatrix (strideWindow h) (strideWindow h)
    Q * Hraw * Q = -Q := by
  intro Q
  let R := physicalRawMatrix (N + 1)
  have hc := balanced_physical_mul_cut _ _ hR (balanced_physical_raw_cut _)
  have he := congrArg (fun A : Whole => A.submatrix (strideWindow h) (strideWindow h))
    (balanced_cap_contract B)
  change ((B.normalized * R) * B.normalized).submatrix (strideWindow h) (strideWindow h) =
    -Q at he
  rw [ordinary_window_product (B.normalized * R) B.normalized h hc hL,
    ordinary_window_product B.normalized R h hR (balanced_physical_raw_cut _),
    balanced_raw_window h] at he
  exact he

/-- Exact same-index trace of a physical whole window at a positive low raw.
The connection vanishes in this trace, not in the underlying matrix response. -/
theorem balanced_window_positive_trace (B : PhysicalCoframeCap N)
    (h : a + (w + 1) ≤ N + 1)
    (hL : ordinarySeatCut B.normalized a) (hR : ordinarySeatCut B.normalized (a + (w + 1)))
    (v q : ℕ) (hpos : 0 < q) (hq : q ≤ w) (ρ : CohField) :
    let T := Shift v - ρ • Shift w
    let X := B.normalized.submatrix (strideWindow h) (strideWindow h)
    Matrix.trace (T * (matrixDerivative (rawLetterDerivation q) B.normalized).submatrix
      (strideWindow h) (strideWindow h)) = tracePair T (Shift q) X X := by
  intro T X
  let u : Fin (N + 1) := ⟨q, by omega⟩
  have hm : matrixDerivative (rawLetterDerivation q) B.normalized =
      ordinaryUnitMotion B.normalized u :=
    ordinary_unit_motion_of_embedded_derivative B.rowEmbedding B.colEmbedding B.inverse
      B.colEmbedding_ne_zero u hpos B.raw_mul_inverse B.inverse_mul_raw
  let h' : a + 0 + (w + 1) ≤ N + 1 := by simpa only [add_zero] using h
  have hp := ordinary_stride_project_driver (ell := 0) B.normalized u q h h'
    (Nat.zero_add _).symm
    (fun k i hk => hL k (strideWindow h i) hk (by change a ≤ a + i.val; omega))
    (fun i k hk => hR (strideWindow h' i) k
      (by change a + 0 + i.val < a + (w + 1); omega)
      (by simpa only [add_zero] using hk))
    (fun k hk => (Nat.not_lt_zero k.val hk).elim)
  rw [hm]
  change Matrix.trace (T * (ordinaryUnitMotion B.normalized u).submatrix
    (strideWindow h') (strideWindow h)) = _
  unfold ordinaryUnitMotion
  rw [hp]
  rw [trace_pathEdge T _ _ X X (balanced_tangent_commutes v ρ _)]
  simp

/-- The original same-index comparison at the two-cap tangent, including zero
offset with the original fixed unit. -/
theorem balanced_physical_window_self_trace (A B C D : PhysicalCoframeCap N)
    (hs : A.normalized + B.normalized = C.normalized + D.normalized)
    (h : a + (w + 1) ≤ N + 1)
    (hc : ∀ X ∈ ({A, B, C, D} : Set (PhysicalCoframeCap N)),
      ordinarySeatCut X.normalized a ∧ ordinarySeatCut X.normalized (a + (w + 1)))
    (v : ℕ) (hv : v ≤ w) (ρ : CohField) :
    let T := Shift v - ρ • Shift w
    let win (X : PhysicalCoframeCap N) := X.normalized.submatrix (strideWindow h) (strideWindow h)
    tracePair T T (win A) (win A) + tracePair T T (win B) (win B) =
      tracePair T T (win C) (win C) + tracePair T T (win D) (win D) := by
  intro T win
  have hcut (X : PhysicalCoframeCap N) (hX : X ∈ ({A, B, C, D} : Set (PhysicalCoframeCap N))) :=
    balanced_window_contract X h (hc X hX).1 (hc X hX).2
  apply balanced_low_trace_of_physical_sum T (win A) (win B) (win C) (win D)
    (hcut A (by simp)) (hcut B (by simp)) (hcut C (by simp)) (hcut D (by simp)) _ _ v hv ρ
  · apply Matrix.ext
    intro i j
    exact congrArg (fun X : Whole => X (strideWindow h i) (strideWindow h j)) hs
  · intro q hpos hq
    let read (X : Whole) :=
      (matrixDerivative (rawLetterDerivation q) X).submatrix (strideWindow h) (strideWindow h)
    have he : read A.normalized + read B.normalized = read C.normalized + read D.normalized := by
      apply Matrix.ext
      intro i j
      have hh := congrArg (fun X : Whole =>
        rawLetterDerivation q (X (strideWindow h i) (strideWindow h j))) hs
      simpa only [read, matrixDerivative, Matrix.map_apply, Matrix.submatrix_apply,
        Matrix.add_apply, map_add] using hh
    have ht := congrArg (fun X : Mat => Matrix.trace (T * X)) he
    simp only [mul_add, Matrix.trace_add] at ht
    have hd (X : PhysicalCoframeCap N) (hX : X ∈ ({A, B, C, D} : Set (PhysicalCoframeCap N))) :
        Matrix.trace (T * read X.normalized) = tracePair T (Shift q) (win X) (win X) :=
      balanced_window_positive_trace X h (hc X hX).1 (hc X hX).2 v q hpos hq ρ
    rw [hd A (by simp), hd B (by simp), hd C (by simp), hd D (by simp)] at ht
    exact ht

/-- Identification of the actual whole window's own normalized inverse from its
literal first-cap and local head flag lists. -/
theorem balanced_window_of_literal_flags {m k r : ℕ}
    (rows cols : Fin r ↪ Fin (N + 1)) (P : Matrix (Fin r) (Fin r) CohField)
    (hr0 : 0 ∉ Set.range rows) (hc0 : 0 ∉ Set.range cols)
    (hRP : (physicalRawMatrix (N + 1)).submatrix rows cols * P = 1)
    (hPR : P * (physicalRawMatrix (N + 1)).submatrix rows cols = 1)
    (h0 : 0 + (w + 1) ≤ N + 1) (h : a + (w + 1) ≤ N + 1)
    (c0 : HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) (w + 1))
    (cl : HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) a)
    (cr : HasSquareCutBefore (fun i => (rows i).val) (fun j => (cols j).val) (a + (w + 1)))
    (L : BiasLocalRead w m k)
    (r0 : ∀ i, strideWindow h0 i ∈ Set.range rows ↔ i ∈ Set.range L.cap.rows)
    (c0' : ∀ i, strideWindow h0 i ∈ Set.range cols ↔ i ∈ Set.range L.cap.cols)
    (r1 : ∀ i, strideWindow h i ∈ Set.range rows ↔ i ∈ Set.range L.head.rows)
    (c1 : ∀ i, strideWindow h i ∈ Set.range cols ↔ i ∈ Set.range L.head.cols) :
    let B := physicalCoframeCapOfEmbeddings rows cols P hr0 hc0 hRP hPR
    B.normalized.submatrix (strideWindow h) (strideWindow h) =
      L.normalizedHead ordinaryPhysicalBiasEval := by
  let B := physicalCoframeCapOfEmbeddings rows cols P hr0 hc0 hRP hPR
  let E := embeddedNegativeInverse rows cols P
  let g := creationColumn E (physicalRawMatrix (N + 1)) (Pi.single 0 1)
  have hcols (i : Fin r) : cols i ≠ 0 := fun hi => hc0 ⟨i, hi⟩
  let G := toeplitzGaugeUnit (N + 1) (a := columnCoefficients g)
    (embedded_creation_coefficient_zero rows cols P hcols)
  have hP : B.negativeInverse = E :=
    (physical_coframe_cap_of_embeddings_preserves rows cols P hr0 hc0 hRP hPR).2.2
  have hG : B.gauge = G := by
    apply Units.ext
    change Shields.toeplitzLower B.coefficients (N + 1) =
      Shields.toeplitzLower (columnCoefficients g) (N + 1)
    unfold PhysicalCoframeCap.coefficients
    rw [hP]
  change (normalizedInverse B.gauge B.negativeInverse).submatrix (strideWindow h) (strideWindow h)
    = _
  rw [hP, hG]
  exact ordinary_driver_window_of_whole_flags rows cols P hcols a hRP hPR h0 h c0 cl cr
    L r0 c0' r1 c1

private theorem balanced_connection_of_first_window (Q : Whole) (p : ℕ)
    (h : p + (w + 1) ≤ N + 1) (q : Seat) (u : Fin (N + 1)) (hu : u.val = p + q.val) :
    Shields.toeplitzLower (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (p + k)) (w + 1) =
      balancedMarkedMultiplier
        ((Q.submatrix (strideWindow h) (strideWindow h)) *ᵥ Pi.single q 1) := by
  have hU : strideWindow h q = u := Fin.ext hu.symm
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower _ (w + 1) i j = Shields.toeplitzLower _ (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases hji : j.val ≤ i.val
  · rw [ite_eq_left hji, ite_eq_left hji]
    let k : Seat := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : p + k.val < N + 1 := by have := k.isLt; omega
    rw [columnCoefficients, dite_eq_left hk, columnCoefficients, dite_eq_left k.isLt,
      Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    change Q (strideWindow h k) u = Q (strideWindow h k) (strideWindow h q)
    rw [hU]
  · rw [ite_eq_right hji, ite_eq_right hji]

open SkewGluing in
/-- The actual adjacent comparison with its connection read from the entire first
marked head in each direction. It applies to the last edge into the true padded cap. -/
theorem balanced_chart_edge_with_actual_head {n : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHTop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (j : ℕ) (hj : j < span D) (q : Fin (ω.width + 1))
    (h1 : ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1)
    (ha : j * ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1)
    (hb : j * ω.period.toNat + ω.period.toNat + (ω.width + 1) ≤ n + 1 + 1) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let hf : F.xi 0 = ((n + 1 : ℕ) : ℤ) := hFTop
    let hg : G.xi 0 = ((n + 1 : ℕ) : ℤ) := hHTop
    let first (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) :=
      Q.submatrix (strideWindow h1) (strideWindow h1)
    let edge (Q : Matrix (Fin (n + 1 + 1)) (Fin (n + 1 + 1)) CohField) :=
      pathEdge (ordinaryStrideShift CohField (ω.width + 1) q.val)
        (balancedMarkedMultiplier (first Q *ᵥ Pi.single q 1))
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb))
    edge (paddedWholeCoframeCap G hg).normalized +
      edge (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hg)).normalized =
    edge (paddedWholeCoframeCap F hf).normalized +
      edge (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hf)).normalized := by
  let u : Fin (n + 1 + 1) := ⟨ω.period.toNat + q.val, by have := q.isLt; omega⟩
  have he := padded_balanced_adjacent_of_ordinary_chart hω hp hD hI hH hWhole hFTop hHTop
    j hj u q.val rfl ha hb
  dsimp only at he ⊢
  simpa only [balanced_connection_of_first_window _ ω.period.toNat h1 q u rfl] using he

private theorem balanced_tangent_pathEdge (v : ℕ) (c : CohField) (U V P Q : Mat) :
    pathEdge (Shift v - c • Shift w) (U - c • V) P Q =
      pathEdge (Shift v) U P Q - c • pathEdge (Shift w) V P Q := by
  simp only [pathEdge, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
  abel

/-- Apply both exact positive large-raw observations before multiplying by the
tangent scalar. The two terms of the own moving multiplier are not dropped. -/
theorem balanced_adjacent_tangent {v : ℕ} (c : CohField) {A A' B B' C C' D D' : Mat}
    {U U' V V' X X' Y Y' : Mat}
    (hv : pathEdge (Shift v) U A B + pathEdge (Shift v) U' A' B' =
      pathEdge (Shift v) V C D + pathEdge (Shift v) V' C' D')
    (hw : pathEdge (Shift w) X A B + pathEdge (Shift w) X' A' B' =
      pathEdge (Shift w) Y C D + pathEdge (Shift w) Y' C' D') :
    let T := Shift v - c • Shift w
    pathEdge T (U - c • X) A B + pathEdge T (U' - c • X') A' B' =
      pathEdge T (V - c • Y) C D + pathEdge T (V' - c • Y') C' D' := by
  dsimp only
  simp only [balanced_tangent_pathEdge]
  calc
    _ = (pathEdge (Shift v) U A B + pathEdge (Shift v) U' A' B') -
        c • (pathEdge (Shift w) X A B + pathEdge (Shift w) X' A' B') := by
      rw [smul_add]; abel
    _ = _ := by rw [hv, hw, smul_add]; abel

end PhysicalWindows

section ReferenceBoards

local notation "Series" => PowerSeries CohField

private theorem balanced_reference_contract (A : OrdinaryGapBoard Hraw) (g : Seriesˣ) :
    let Q := normalizedInverse (capSeriesGauge w g) A.physicalInverse
    Q * Hraw * Q = -Q := by
  intro Q
  let r : A.rows ↪ Seat := Function.Embedding.subtype _
  let c : A.cols ↪ Seat := Function.Embedding.subtype _
  have hG : Commute (capSeriesGauge w g : Mat) Hraw :=
    balanced_power_toeplitz_comm (fun n => PowerSeries.coeff n (g : Series))
      physicalLetters (w + 1)
  exact normalized_inverse_contract (capSeriesGauge w g) A.physicalInverse _ hG
    (embedded_negative_inverse_contract r c Hraw A.inverse A.raw_mul_inverse)

set_option maxHeartbeats 400000 in
-- The two independently indexed physical solves expand both gauges in the derivative law.
/-- The exact low positive derivative of the genuine local reference inverse in
its own cap gauge. The derivative also applies when the reference is the cap. -/
theorem balanced_local_reference_positive_trace (A : OrdinaryGapBoard Hraw) (g : Seriesˣ)
    (v q : ℕ) (hq : 0 < q) (ρ : CohField) :
    let Q := normalizedInverse (capSeriesGauge w g) A.physicalInverse
    let T := Shift v - ρ • Shift w
    Matrix.trace (T * matrixDerivative (rawLetterDerivation q) Q) = tracePair T (Shift q) Q Q := by
  intro Q T
  let r : A.rows ↪ Seat := Function.Embedding.subtype _
  let c : A.cols ↪ Seat := Function.Embedding.subtype _
  let G := capSeriesGauge w g
  let d := rawLetterDerivation q
  have hs : physicalShift (w + 1) q = Shift q := by
    apply Matrix.ext
    intro i j
    exact physical_shift_apply q i j
  have hraw : matrixDerivative d Hraw = Shift q := by
    rw [← hs]
    exact matrix_derivative_physical_raw (w + 1) q hq
  have hp : matrixDerivative d A.physicalInverse =
      A.physicalInverse * matrixDerivative d Hraw * A.physicalInverse := by
    rw [hraw, ← hs]
    exact physical_embedded_inverse_derivative hq r c A.inverse A.raw_mul_inverse A.inverse_mul_raw
  have hg : Commute (G : Mat) (matrixDerivative d Hraw) := by
    rw [hraw, balanced_shift_toeplitz q]
    change Commute (Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : Series)) (w + 1))
      (Shields.toeplitzLower (fun n => if n = q then 1 else 0) (w + 1))
    exact balanced_power_toeplitz_comm _ _ _
  have hm := normalized_inverse_derivative_from_raw d G A.physicalInverse Hraw hp hg
  rw [hraw] at hm
  let L := (↑G⁻¹ : Mat) * matrixDerivative d (G : Mat)
  have hL : Commute T L := by
    have hl : Commute T (↑G⁻¹ : Mat) := by
      change Commute (Shift v - ρ • Shift w)
        (Shields.toeplitzLower (fun n => PowerSeries.coeff n (↑g⁻¹ : Series)) (w + 1))
      exact balanced_tangent_commutes v ρ _
    have hr : Commute T (matrixDerivative d (G : Mat)) := by
      change Commute T (matrixDerivative d
        (Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : Series)) (w + 1)))
      rw [matrix_derivative_toeplitz_lower]
      exact balanced_tangent_commutes v ρ _
    exact hl.mul_right hr
  change matrixDerivative d Q = Q * Shift q * Q + (Q * L - L * Q) at hm
  have he : matrixDerivative d Q = pathEdge (Shift q) L Q Q :=
    hm.trans (add_sub_assoc _ _ _).symm
  change Matrix.trace (T * matrixDerivative d Q) = _
  rw [he, trace_pathEdge T (Shift q) L Q Q hL]
  simp

/-- A genuine paired reference sum supplies its self trace for the EBE baseline.
In particular the true zero-offset trace is not postulated for either reference. -/
theorem balanced_local_reference_self_trace (A B C D : OrdinaryGapBoard Hraw)
    (g h f k : Seriesˣ) (v : ℕ) (hv : v ≤ w) (ρ : CohField) :
    let K (g : Seriesˣ) (A : OrdinaryGapBoard Hraw) :=
      normalizedInverse (capSeriesGauge w g) A.physicalInverse
    let T := Shift v - ρ • Shift w
    K g A + K h B = K f C + K k D →
      tracePair T T (K g A) (K g A) + tracePair T T (K h B) (K h B) =
        tracePair T T (K f C) (K f C) + tracePair T T (K k D) (K k D) := by
  intro K T hsum
  apply balanced_low_trace_of_physical_sum T (K g A) (K h B) (K f C) (K k D)
    (balanced_reference_contract A g) (balanced_reference_contract B h)
    (balanced_reference_contract C f) (balanced_reference_contract D k) hsum _ v hv ρ
  intro q hpos _
  let obs (X : Mat) := Matrix.trace (T * matrixDerivative (rawLetterDerivation q) X)
  have ht : obs (K g A) + obs (K h B) = obs (K f C) + obs (K k D) := by
    have hd (X Y : Mat) :
        matrixDerivative (rawLetterDerivation q) (X + Y) =
          matrixDerivative (rawLetterDerivation q) X + matrixDerivative (rawLetterDerivation q) Y :=
      Matrix.ext fun i j => map_add (rawLetterDerivation q) (X i j) (Y i j)
    have he := congrArg obs hsum
    simpa only [obs, hd, mul_add, Matrix.trace_add] using he
  dsimp only [obs, K, T] at ht
  rw [balanced_local_reference_positive_trace A g v q hpos ρ,
    balanced_local_reference_positive_trace B h v q hpos ρ,
    balanced_local_reference_positive_trace C f v q hpos ρ,
    balanced_local_reference_positive_trace D k v q hpos ρ] at ht
  exact ht

/-- At a source double-zero whose two original corners vanish, the unchanged
mate's actual corners vanish separately. The source and mate may have different
cap gauges and the argument does not assume the mate has returned either board. -/
theorem ordinary_balanced_actual_zero_corners {w m n m' n' : ℕ} (hw : 0 < w)
    (A : BiasLocalRead w m n) (B : BiasLocalRead w m' n')
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h : A.normalizedHead ordinaryPhysicalBiasEval + B.normalizedHead ordinaryPhysicalBiasEval =
      X + Y)
    (hX : X 0 (Fin.last w) = 0) (hY : Y 0 (Fin.last w) = 0) :
    A.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = 0 ∧
      B.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = 0 := by
  apply ordinary_positive_corner_sum_eq_zero
    (ordinary_physical_full_width_response hw A) (ordinary_physical_full_width_response hw B)
  have he := congrArg (fun Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    Q 0 (Fin.last w)) h
  simpa only [Matrix.add_apply, hX, hY, add_zero] using he

/-- At a source double-live or spanning double-zero, the observed mate full corner
is that same actual negative monic corner in both directed original windows. -/
theorem ordinary_balanced_actual_doubled_corner {w m n m' n' : ℕ} (hw : 0 < w)
    (A : BiasLocalRead w m n) (B : BiasLocalRead w m' n') (p : OrdinaryAffineMonic w)
    (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (h : A.normalizedHead ordinaryPhysicalBiasEval + B.normalizedHead ordinaryPhysicalBiasEval =
      X + Y)
    (hX : X 0 (Fin.last w) = -(p.value)⁻¹) (hY : Y 0 (Fin.last w) = -(p.value)⁻¹) :
    A.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = -(p.value)⁻¹ ∧
      B.normalizedHead ordinaryPhysicalBiasEval 0 (Fin.last w) = -(p.value)⁻¹ := by
  apply ordinary_doubled_corner_identifies_both p
    (ordinary_physical_full_width_response hw A) (ordinary_physical_full_width_response hw B)
  have he := congrArg (fun Q : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField =>
    Q 0 (Fin.last w)) h.symm
  simpa only [Matrix.add_apply, hX, hY] using he

/-- The full northeast return in one own cap gauge recovers both literal flag lists
and the complete actual head, not merely the connected factors of its determinant. -/
theorem ordinary_balanced_literal_return_of_upper (A B : OrdinaryGapBoard Hraw) (g : Seriesˣ)
    (h : ∀ i j : Seat, i ≤ j →
      normalizedInverse (capSeriesGauge w g) A.physicalInverse i j =
        normalizedInverse (capSeriesGauge w g) B.physicalInverse i j) :
    A.rows = B.rows ∧ A.cols = B.cols ∧ A.physicalInverse = B.physicalInverse := by
  let rA : A.rows ↪ Seat := Function.Embedding.subtype _
  let cA : A.cols ↪ Seat := Function.Embedding.subtype _
  let rB : B.rows ↪ Seat := Function.Embedding.subtype _
  let cB : B.cols ↪ Seat := Function.Embedding.subtype _
  let G := capSeriesGauge w g
  have hl : (Hraw : Mat).IsLowerTriangular := by
    intro i j hij
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hG : (G : Mat).IsLowerTriangular := by
    intro i j hij
    change Shields.toeplitzLower (fun n => PowerSeries.coeff n (g : Series)) (w + 1) i j = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  obtain ⟨hr, hc, hp⟩ := upper_recognition rA cA rB cB Hraw hl A.inverse B.inverse
    A.raw_mul_inverse A.inverse_mul_raw B.raw_mul_inverse B.inverse_mul_raw G G hG hG h
  have hRange (S : Finset Seat) :
      Set.range (Function.Embedding.subtype (· ∈ S)) = (S : Set Seat) := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  change Set.range (Function.Embedding.subtype (· ∈ A.rows)) =
    Set.range (Function.Embedding.subtype (· ∈ B.rows)) at hr
  change Set.range (Function.Embedding.subtype (· ∈ A.cols)) =
    Set.range (Function.Embedding.subtype (· ∈ B.cols)) at hc
  rw [hRange, hRange] at hr hc
  exact ⟨Finset.coe_injective hr, Finset.coe_injective hc, hp⟩

end ReferenceBoards


/-- The nonspanning EBE consumer once the four exact flag reads have been matched.
It derives the trace baseline, the moving first-head term, and all greatest-offset
square identities. The two observations are the actual projected positive adjacent
edges and the full same-index traces, including the padded terminal. -/
theorem ordinary_balanced_nonspanning_upper_of_exact_reads (hM : 2 ≤ M) (χ : CohField)
    (R R' S S' : OrdinaryBalancedReading Hraw χ) (H H' F F' X : ℕ → Mat)
    (ε : ℕ → CohField) (hx0 : X 0 = 0) (hxM : X M = 0) (he0 : ε 0 = 0) (heM : ε M = 0)
    (hcorner : ∀ j ≤ M, X j 0 (Fin.last w) = 0) :
    let e : Seat → CohField := Pi.single 0 1
    let eW : Seat → CohField := Pi.single (Fin.last w) 1
    let ρ := coframeRow w ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField))
    let U := χ⁻¹ • Matrix.vecMulVec e ρ
    let Z (B : OrdinaryBalancedReading Hraw χ) := B.normalized B.zero.physicalInverse
    let I (B : OrdinaryBalancedReading Hraw χ) := B.normalized B.cap.physicalInverse
    let r (B : OrdinaryBalancedReading Hraw χ) := e ᵥ* Z B
    let b (B : OrdinaryBalancedReading Hraw χ) := Z B *ᵥ eW
    let A (B : OrdinaryBalancedReading Hraw χ) := Matrix.vecMulVec e (r B)
    let C (B : OrdinaryBalancedReading Hraw χ) := Matrix.vecMulVec (b B) ρ
    let ψ := ordinaryCapFrameTurn R.gauge R'.gauge
    let φ := ordinaryCapFrameTurn S.gauge S'.gauge
    (Z R + Z R' = Z S + Z S') →
    (I R + I R' = I S + I S') →
    (∀ B ∈ ({R, R', S, S'} : Set (OrdinaryBalancedReading Hraw χ)), I B = Z B - A B) →
    (H 0 = I R ∧ H' 0 = I R' ∧ F 0 = I S ∧ F' 0 = I S') →
    (H M = Z R - C R ∧ H' M = Z R' - C R' ∧ F M = Z S - C S ∧ F' M = Z S' - C S') →
    (C R = ψ (A R') ∧ C R' = ψ (A R) ∧ C S = φ (A S') ∧ C S' = φ (A S)) →
    (X (M - 1) = -ψ (X 1)) →
    (ρ ᵥ* balancedMarkedMultiplier (b R) = r R' ∧
      ρ ᵥ* balancedMarkedMultiplier (b R') = r R ∧
      ρ ᵥ* balancedMarkedMultiplier (b S) = r S' ∧
      ρ ᵥ* balancedMarkedMultiplier (b S') = r S) →
    (∀ j, 0 < j → j < M → H j = Z R + X j - ε j • U ∧
      H' j = Z R' - X j - ε j • U ∧ F j = Z S - ε j • U ∧ F' j = Z S' - ε j • U) →
    (∀ (q : Seat) j, j < M →
      let edge (P : ℕ → Mat) :=
        pathEdge (Shift q.val) (balancedMarkedMultiplier (P 1 *ᵥ Pi.single q 1)) (P j) (P (j + 1))
      edge H + edge H' = edge F + edge F') →
    (∀ (v : Seat) j, j ≤ M →
      let T := Shift v.val - ρ v • Shift w
      tracePair T T (H j) (H j) + tracePair T T (H' j) (H' j) =
        tracePair T T (F j) (F j) + tracePair T T (F' j) (F' j)) →
    ∀ j ≤ M, ∀ x y : Seat, x ≤ y → X j x y = 0 := by
  intro e eW ρ U Z I r b A C ψ φ hz hi hI hfirst hlast hTurn hX hComp
    hNative hEdge hSelf
  let c : ℕ → CohField := columnCoefficients ρ
  have hρ : ρ (Fin.last w) = 1 := by
    change (PowerSeries.coeff (Fin.last w).rev.val)
      ((R.gauge : PowerSeries CohField) * (R'.gauge : PowerSeries CohField)) = 1
    rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, R.unit_gauge, R'.unit_gauge, one_mul]
  apply ordinary_balanced_upper_of_two_cap_squares X c hx0 hcorner
  intro v hv _
  let q : Seat := ⟨v, hv.trans (Nat.lt_succ_self w)⟩
  have hc : c v = ρ q := dite_eq_left q.isLt
  let T := Shift v - ρ q • Shift w
  let τ := T *ᵥ e
  let L := balancedMarkedMultiplier (w := w)
  have hT₀ : ρ ⬝ᵥ τ = 0 := balanced_tangent_row_zero ρ hρ q
  obtain ⟨hU, hUU, hAU, hA'U, hCU, hC'U⟩ :=
    balanced_live_flux_null T τ ρ (r R) (r R') (b R) (b R') χ rfl hT₀
  obtain ⟨_, _, hBU, hB'U, hEU, hE'U⟩ :=
    balanced_live_flux_null T τ ρ (r S) (r S') (b S) (b S') χ rfl hT₀
  have hFirst (B : OrdinaryBalancedReading Hraw χ)
      (hB : B ∈ ({R, R', S, S'} : Set (OrdinaryBalancedReading Hraw χ))) :
      Z B - I B = A B := by
    rw [hI B hB]
    abel
  have hb := balanced_EBE_baseline T (Z R) (Z R') (I R) (I R') (Z S) (Z S') (I S) (I S')
    hz hi
    (balanced_local_reference_self_trace R.zero R'.zero S.zero S'.zero
      R.gauge R'.gauge S.gauge S'.gauge v hv.le (ρ q) hz)
    (balanced_local_reference_self_trace R.cap R'.cap S.cap S'.cap
      R.gauge R'.gauge S.gauge S'.gauge v hv.le (ρ q) hi)
  dsimp only at hb
  rw [hFirst R (by simp), hFirst R' (by simp), hFirst S (by simp), hFirst S' (by simp)] at hb
  have hL (y : Seat → CohField) : Commute T (L y) := balanced_tangent_commutes v (ρ q) _
  have hFlux := balanced_moving_head_flux T (Z R) (Z R') (X 1) ρ (b R) (b R') (r R) (r R') L
    balanced_multiplier_first hL balanced_multiplier_column_comm hComp.1 hComp.2.1
  have hFluxF := balanced_moving_head_flux T (Z S) (Z S') 0 ρ (b S) (b S') (r S) (r S') L
    balanced_multiplier_first hL balanced_multiplier_column_comm hComp.2.2.1 hComp.2.2.2
  dsimp only at hFlux
  change Matrix.trace (T * (A S - C S) * L ((Z S + 0) *ᵥ τ)) +
      Matrix.trace (T * (A S' - C S') * L ((Z S' - 0) *ᵥ τ)) =
        tracePair T T (A S - A S') (Z S - Z S') + 2 * tracePair T T 0 (A S - A S') at hFluxF
  have hNull : tracePair T T 0 (A S - A S') = 0 := by simp [tracePair]
  rw [add_zero, sub_zero, hNull, mul_zero, add_zero] at hFluxF
  have hTurnR : tracePair T T (C R) (C R) + tracePair T T (C R') (C R') =
      tracePair T T (A R) (A R) + tracePair T T (A R') (A R') := by
    rw [hTurn.1, hTurn.2.1]
    have hm := balanced_reflection_preserves_energy R.gauge R'.gauge (A R) (A R) v (ρ q)
    have hp := balanced_reflection_preserves_energy R.gauge R'.gauge (A R') (A R') v (ρ q)
    change tracePair T T (ψ (A R)) (ψ (A R)) = _ at hm
    change tracePair T T (ψ (A R')) (ψ (A R')) = _ at hp
    rw [hm, hp, add_comm]
  have hTurnS : tracePair T T (C S) (C S) + tracePair T T (C S') (C S') =
      tracePair T T (A S) (A S) + tracePair T T (A S') (A S') := by
    rw [hTurn.2.2.1, hTurn.2.2.2]
    have hm := balanced_reflection_preserves_energy S.gauge S'.gauge (A S) (A S) v (ρ q)
    have hp := balanced_reflection_preserves_energy S.gauge S'.gauge (A S') (A S') v (ρ q)
    change tracePair T T (φ (A S)) (φ (A S)) = _ at hm
    change tracePair T T (φ (A S')) (φ (A S')) = _ at hp
    rw [hm, hp, add_comm]
  have hCross : tracePair T T (X (M - 1)) (C R - C R') = tracePair T T (X 1) (A R - A R') := by
    rw [hX, hTurn.1, hTurn.2.1]
    exact balanced_reflected_boundary_cross R.gauge R'.gauge (A R) (A R') (X 1) v (ρ q)
  let move (P : ℕ → Mat) := L (P 1 *ᵥ τ)
  have move_native (P : ℕ → Mat) (P₀ : Mat) (hp : P 1 = P₀ - ε 1 • U) :
      move P = L (P₀ *ᵥ τ) := by
    dsimp only [move]
    rw [hp, Matrix.sub_mulVec, Matrix.smul_mulVec, hU, smul_zero, sub_zero]
  have hn := hNative 1 (by decide) (by omega)
  have hmove (P : ℕ → Mat) :
      move P = L (P 1 *ᵥ Pi.single q 1) - ρ q • L (P 1 *ᵥ Pi.single (Fin.last w) 1) := by
    have ht : τ = Pi.single q 1 - ρ q • (Pi.single (Fin.last w) 1 : Seat → CohField) :=
      balanced_tangent_column q (ρ q)
    dsimp only [move]
    rw [ht, Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, balanced_multiplier_smul]
  have hed (j : ℕ) (hj : j < M) :
      pathEdge T (move H) (H j) (H (j + 1)) + pathEdge T (move H') (H' j) (H' (j + 1)) =
      pathEdge T (move F) (F j) (F (j + 1)) + pathEdge T (move F') (F' j) (F' (j + 1)) := by
    rw [hmove H, hmove H', hmove F, hmove F']
    exact balanced_adjacent_tangent (ρ q) (hEdge q j hj) (hEdge (Fin.last w) j hj)
  dsimp only
  rw [hc]
  apply ordinary_balanced_squares_of_EBE hM T H H' F F' X ε (Z R) (Z R') (Z S) (Z S')
    (A R) (A R') (A S) (A S') (C R) (C R') (C S) (C S') U
    (move H) (move H') (move F) (move F') hx0 hxM he0 heM
  · exact ⟨hfirst.1.trans (hI R (by simp)), hfirst.2.1.trans (hI R' (by simp)),
      hfirst.2.2.1.trans (hI S (by simp)), hfirst.2.2.2.trans (hI S' (by simp))⟩
  · exact hlast
  · exact hNative
  · exact ⟨hUU, hAU, hA'U, hBU, hB'U, hCU, hC'U, hEU, hE'U⟩
  · exact hTurnR
  · exact hTurnS
  · exact hCross
  · rw [move_native H _ hn.1, move_native H' _ hn.2.1]
    exact hFlux
  · rw [move_native F _ hn.2.2.1, move_native F' _ hn.2.2.2]
    exact hFluxF
  · exact hb
  · exact hL _
  · exact hL _
  · exact hL _
  · exact hL _
  · exact hed
  · exact hSelf q

/-- At an actual double-zero site the vanishing northeast defect returns the
literal two contact erasures of the cap-built connected live board. -/
theorem ordinary_balanced_zero_flags_of_EBE_upper {χ : CohField}
    (R : OrdinaryBalancedReading Hraw χ) (actual : OrdinaryGapBoard Hraw) (X : Mat)
    (hactual : R.normalized actual.physicalInverse =
      R.normalized R.zero.physicalInverse + X)
    (hX : ∀ i j : Seat, i ≤ j → X i j = 0) :
    actual.rows = R.live.rows.erase R.s ∧ actual.cols = R.live.cols.erase R.t ∧
      actual.physicalInverse = R.zero.physicalInverse := by
  obtain ⟨hr, hc, hp⟩ := ordinary_balanced_literal_return_of_upper actual R.zero R.gauge
    (fun i j hij => by
      change R.normalized actual.physicalInverse i j = R.normalized R.zero.physicalInverse i j
      rw [hactual, Matrix.add_apply, hX i j hij, add_zero])
  exact ⟨hr.trans R.omissions.zero_rows, hc.trans R.omissions.zero_cols, hp⟩

end Energy

end SkewRestorationBash
