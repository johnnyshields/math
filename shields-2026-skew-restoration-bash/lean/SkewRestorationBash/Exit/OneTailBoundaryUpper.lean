/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailBoundaryStationary
import SkewRestorationBash.OrdinaryNoTails

/-!
# Stationarity above the active span against a boundary-corrected source

The greatest-offset argument of `ordinary_no_tail_stationary_upper` for a source that is not
stationary: the source increments across the compared edges have no upper displacement beyond
a fixed offset \(d_0\).  Every offset above \(d_0\) is then stationary along the paired readings.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Finset
open SkewCoframeRigidity.Coframe (CohField)

section BoundaryUpper

variable {d L : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) CohField

/-- TODO-COPIED from `no_tail_shift_apply_mul` (private there). -/
theorem bnd_shift_apply_mul (q : ℕ) (X : Mat) (i j : Fin d) :
    (ordinaryStrideShift CohField d q * X) i j =
      if _h : q ≤ i.val then X ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : q ≤ i.val
  · rw [dite_eq_left hi]
    let k : Fin d := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    rw [Finset.sum_eq_single k]
    · change (if i.val = k.val + q then (1 : CohField) else 0) * X k j = X k j
      rw [ite_eq_left hk, one_mul]
    · intro l _ hl
      have he : i.val ≠ l.val + q := by
        intro he
        apply hl
        exact Fin.ext (by change l.val = i.val - q; omega)
      simp [ordinaryStrideShift, he]
    · simp
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : i.val ≠ j.val + q := by omega
    simp [ordinaryStrideShift, hn]

/-- The shifted matrix is lower triangular when the matrix has no entry above offset \(q\). -/
theorem bnd_shift_mul_lower (q : ℕ) (X : Mat)
    (h : ∀ i k : Fin d, i.val + q < k.val → X i k = 0) :
    ∀ i j : Fin d, i < j → (ordinaryStrideShift CohField d q * X) i j = 0 := by
  intro i j hij
  rw [bnd_shift_apply_mul]
  split
  · rename_i hi
    exact h _ _ (by change i.val - q + q < j.val; omega)
  · rfl

/-- The shifted matrix is strictly lower triangular when the matrix has no entry at or above
offset \(q\). -/
theorem bnd_shift_mul_strict (q : ℕ) (X : Mat)
    (h : ∀ i k : Fin d, i.val + q ≤ k.val → X i k = 0) :
    ∀ i j : Fin d, i ≤ j → (ordinaryStrideShift CohField d q * X) i j = 0 := by
  intro i j hij
  rw [bnd_shift_apply_mul]
  split
  · rename_i hi
    exact h _ _ (by change i.val - q + q ≤ j.val; have := Fin.le_def.mp hij; omega)
  · rfl

theorem toeplitz_lower_apply_lt (c : ℕ → CohField) (i j : Fin d) (hij : i < j) :
    Shields.toeplitzLower c d i j = 0 := by
  have hn : ¬ j.val ≤ i.val := not_le.mpr (show i.val < j.val from hij)
  simp [Shields.toeplitzLower_apply, hn]

/-- The energy of one compared edge against a boundary-corrected source. -/
theorem boundary_edge_energy (T W₁ W₂ V₁ V₂ A₁ B₁ A₂ B₂ S₁ S₁' S₂ S₂' : Mat)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hl₁ : ∀ i j, i < j → W₁ i j = 0) (hl₂ : ∀ i j, i < j → W₂ i j = 0)
    (hk₁ : ∀ i j, i < j → V₁ i j = 0) (hk₂ : ∀ i j, i < j → V₂ i j = 0)
    (hN₀ : A₁ + A₂ = S₁ + S₂) (hN₁ : B₁ + B₂ = S₁' + S₂')
    (hEdge : pathEdge T W₁ A₁ B₁ + pathEdge T W₂ A₂ B₂ =
      pathEdge T V₁ S₁ S₁' + pathEdge T V₂ S₂ S₂')
    (hS₀ : tracePair T T A₁ A₁ + tracePair T T A₂ A₂ =
      tracePair T T S₁ S₁ + tracePair T T S₂ S₂)
    (hS₁ : tracePair T T B₁ B₁ + tracePair T T B₂ B₂ =
      tracePair T T S₁' S₁' + tracePair T T S₂' S₂')
    (hsrc₁ : ∀ i j, i ≤ j → (T * (S₁' - S₁)) i j = 0)
    (hsrc₂ : ∀ i j, i ≤ j → (T * (S₂' - S₂)) i j = 0)
    (hY : ∀ i j, i < j → (T * ((B₁ - S₁') - (A₁ - S₁))) i j = 0) :
    tracePair T T ((B₁ - S₁') - (A₁ - S₁)) ((B₁ - S₁') - (A₁ - S₁)) =
      Matrix.trace (T * ((B₁ - S₁') - (A₁ - S₁)) * (W₁ - W₂)) := by
  let P (X Y : Mat) : ℕ → Mat := fun i => if i = 0 then X else Y
  have hP0 (X Y : Mat) : P X Y 0 = X := by simp [P]
  have hP1 (X Y : Mat) : P X Y 1 = Y := by simp [P]
  have hE (W X Y : Mat) : pathEdgeTrace T W (P X Y) 1 = Matrix.trace (T * pathEdge T W X Y) := by
    simp [pathEdgeTrace, hP0, hP1]
  have hSf (X Y : Mat) : pathSelfTrace T (P X Y) 1 = tracePair T T X X + tracePair T T Y Y := by
    simp [pathSelfTrace, hP0, hP1]
  have hlow (X : Mat) (hX : ∀ i j, i ≤ j → X i j = 0) : ∀ i j, i < j → X i j = 0 :=
    fun i j h => hX i j h.le
  have h := boundary_paired_path_polarization T W₁ W₂ V₁ V₂ (P A₁ B₁) (P A₂ B₂)
    (P S₁ S₁') (P S₂ S₂') 1 hW₁ hW₂ hV₁ hV₂
    (mul_right_injective₀ (two_ne_zero : (2 : CohField) ≠ 0))
    (fun i hi => by
      interval_cases i
      · simpa only [hP0] using hN₀
      · simpa only [hP1] using hN₁)
    (by
      rw [hE, hE, hE, hE]
      have := congrArg (fun X : Mat => Matrix.trace (T * X)) hEdge
      simpa only [mul_add, Matrix.trace_add] using this)
    (by
      rw [hSf, hSf, hSf, hSf]
      linear_combination hS₀ + hS₁)
    (by
      simp only [Finset.sum_range_one, hP0, hP1]
      have hX : ∀ i j, i ≤ j → (T * ((S₁' - S₁) - (S₂' - S₂))) i j = 0 := by
        intro i j h
        rw [mul_sub, Matrix.sub_apply, hsrc₁ i j h, hsrc₂ i j h, sub_zero]
      have h1 : tracePair T T ((S₁' - S₁) - (S₂' - S₂)) ((B₁ - S₁') - (A₁ - S₁)) = 0 := by
        unfold tracePair
        rw [mul_assoc (T * ((S₁' - S₁) - (S₂' - S₂))) T _,
          trace_mul_lower _ _ (hlow _ hX) hY]
        exact Finset.sum_eq_zero fun i _ => by rw [hX i i le_rfl, zero_mul]
      exact h1)
    (by
      simp only [hP0, hP1]
      have hz (X : Mat) (hX : ∀ i j, i ≤ j → (T * X) i j = 0) (W : Mat)
          (hW : ∀ i j, i < j → W i j = 0) : Matrix.trace (T * X * W) = 0 := by
        rw [trace_mul_lower _ _ (hlow _ hX) hW]
        exact Finset.sum_eq_zero fun i _ => by rw [hX i i le_rfl, zero_mul]
      have hd (W : Mat) (X : Mat) : T * (X) * W = T * X * W := rfl
      rw [hz (S₁' - S₁) hsrc₁ (W₁ - V₁) (fun i j h => by
            simp [hl₁ i j h, hk₁ i j h]),
        hz (S₂' - S₂) hsrc₂ (W₂ - V₂) (fun i j h => by
            simp [hl₂ i j h, hk₂ i j h]), add_zero])
  simpa only [Finset.sum_range_one, hP0, hP1] using h

/-- **The energy of one compared edge, with the source terms kept.**  The same identity as
`boundary_edge_energy`, without the strict-support hypotheses on the source increments: the cross
trace of the source increment with \(\Delta Y\) and the connection traces of the source
increments against \(W_i-V_i\) remain on the right as explicit terms. -/
theorem boundary_edge_energy_val (T W₁ W₂ V₁ V₂ A₁ B₁ A₂ B₂ S₁ S₁' S₂ S₂' : Mat)
    (hW₁ : Commute T W₁) (hW₂ : Commute T W₂) (hV₁ : Commute T V₁) (hV₂ : Commute T V₂)
    (hN₀ : A₁ + A₂ = S₁ + S₂) (hN₁ : B₁ + B₂ = S₁' + S₂')
    (hEdge : pathEdge T W₁ A₁ B₁ + pathEdge T W₂ A₂ B₂ =
      pathEdge T V₁ S₁ S₁' + pathEdge T V₂ S₂ S₂')
    (hS₀ : tracePair T T A₁ A₁ + tracePair T T A₂ A₂ =
      tracePair T T S₁ S₁ + tracePair T T S₂ S₂)
    (hS₁ : tracePair T T B₁ B₁ + tracePair T T B₂ B₂ =
      tracePair T T S₁' S₁' + tracePair T T S₂' S₂') :
    tracePair T T ((B₁ - S₁') - (A₁ - S₁)) ((B₁ - S₁') - (A₁ - S₁)) +
        tracePair T T ((S₁' - S₁) - (S₂' - S₂)) ((B₁ - S₁') - (A₁ - S₁)) =
      Matrix.trace (T * ((B₁ - S₁') - (A₁ - S₁)) * (W₁ - W₂)) +
        (Matrix.trace (T * (S₁' - S₁) * (W₁ - V₁)) + Matrix.trace (T * (S₂' - S₂) * (W₂ - V₂))) := by
  let P (X Y : Mat) : ℕ → Mat := fun i => if i = 0 then X else Y
  have hP0 (X Y : Mat) : P X Y 0 = X := by simp [P]
  have hP1 (X Y : Mat) : P X Y 1 = Y := by simp [P]
  have hE (W X Y : Mat) : pathEdgeTrace T W (P X Y) 1 = Matrix.trace (T * pathEdge T W X Y) := by
    simp [pathEdgeTrace, hP0, hP1]
  have hSf (X Y : Mat) : pathSelfTrace T (P X Y) 1 = tracePair T T X X + tracePair T T Y Y := by
    simp [pathSelfTrace, hP0, hP1]
  have h := boundary_paired_path_polarization_val T W₁ W₂ V₁ V₂ (P A₁ B₁) (P A₂ B₂)
    (P S₁ S₁') (P S₂ S₂') 1
    (tracePair T T ((S₁' - S₁) - (S₂' - S₂)) ((B₁ - S₁') - (A₁ - S₁)))
    (Matrix.trace (T * (S₁' - S₁) * (W₁ - V₁)) + Matrix.trace (T * (S₂' - S₂) * (W₂ - V₂)))
    hW₁ hW₂ hV₁ hV₂
    (mul_right_injective₀ (two_ne_zero : (2 : CohField) ≠ 0))
    (fun i hi => by
      interval_cases i
      · simpa only [hP0] using hN₀
      · simpa only [hP1] using hN₁)
    (by
      rw [hE, hE, hE, hE]
      have := congrArg (fun X : Mat => Matrix.trace (T * X)) hEdge
      simpa only [mul_add, Matrix.trace_add] using this)
    (by
      rw [hSf, hSf, hSf, hSf]
      linear_combination hS₀ + hS₁)
    (by simp only [Finset.sum_range_one, hP0, hP1])
    (by simp only [hP0, hP1])
  simpa only [Finset.sum_range_one, hP0, hP1] using h

/-- **Offsets above \(d_0\) are stationary against a boundary-corrected source.**  The paired
readings `A` and the source `S` have the same node sums, the same self traces at every shift
below the width, and the same edge traces on the adjacent and the extreme strides, with opposite
scalars.  If the source increments on those edges have no upper displacement above \(d_0\), then
every entry of `A false` above offset \(d_0\) is constant along the path. -/
theorem ordinary_boundary_stationary_upper {d0 : ℕ}
    (A S : Bool → ℕ → Mat) (c f : Bool → ℕ → ℕ → ℕ → CohField) (_hL : 0 < L)
    (hNode : ∀ j ≤ L, A false j + A true j = S false j + S true j)
    (hSelf : ∀ j ≤ L, ∀ q < d,
      let T := ordinaryStrideShift CohField d q
      tracePair T T (A false j) (A false j) + tracePair T T (A true j) (A true j) =
        tracePair T T (S false j) (S false j) + tracePair T T (S true j) (S true j))
    (hEdge : ∀ j t q, (t = 1 ∨ t = L) → j + t ≤ L → q < d →
      let T := ordinaryStrideShift CohField d q
      pathEdge T (Shields.toeplitzLower (c false t q) d) (A false j) (A false (j + t)) +
        pathEdge T (Shields.toeplitzLower (c true t q) d) (A true j) (A true (j + t)) =
      pathEdge T (Shields.toeplitzLower (f false t q) d) (S false j) (S false (j + t)) +
        pathEdge T (Shields.toeplitzLower (f true t q) d) (S true j) (S true (j + t)))
    (hEnd : ∀ q < d, d0 < q → c false L q 0 - c true L q 0 = 0 ∨
      c false L q 0 - c true L q 0 = -(c false 1 q 0 - c true 1 q 0))
    (hSrc : ∀ σ j t, (t = 1 ∨ t = L) → j + t ≤ L → ∀ a b : Fin d, a.val + d0 < b.val →
      (S σ (j + t) - S σ j) a b = 0) :
    ∀ j ≤ L, ∀ i k : Fin d, i.val + d0 < k.val → A false j i k = A false 0 i k := by
  classical
  let W := fun q => d0 < q ∧ ∃ j < L, ∃ i k : Fin d, k.val = i.val + q ∧
    (A false (j + 1) - A false j) i k ≠ 0
  let m := (range d).filter W
  have hnone : ¬ m.Nonempty := by
    intro hm
    let v := m.max' hm
    have hvm : v ∈ m := Finset.max'_mem m hm
    obtain ⟨hvd, hv0, j, hj, i, k, hik, hne⟩ := Finset.mem_filter.mp hvm
    have hv : v < d := Finset.mem_range.mp hvd
    have hadj (l : ℕ) (hl : l < L) (a b : Fin d) (hab : a.val + v < b.val) :
        (A false (l + 1) - A false l) a b = 0 := by
      by_contra h
      have hB := b.isLt
      have hs : b.val - a.val ∈ m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, l, hl, a, b, by omega, h⟩
      have hh : b.val - a.val ≤ v := Finset.le_max' m _ hs
      omega
    have hfixed (l : ℕ) (hl : l ≤ L) (a b : Fin d) (hab : a.val + v < b.val) :
        A false l a b = A false 0 a b := by
      induction l with
      | zero => rfl
      | succ l ih =>
        exact (sub_eq_zero.mp (hadj l (by omega) a b hab)).trans (ih (by omega))
    let T := ordinaryStrideShift CohField d v
    let Y (j : ℕ) : Mat := A false j - S false j
    let Z (j t : ℕ) : Mat := T * (Y (j + t) - Y j)
    have hYlow (j t : ℕ) (ht : t = 1 ∨ t = L) (hj : j + t ≤ L) (a b : Fin d)
        (hab : a.val + v < b.val) : (Y (j + t) - Y j) a b = 0 := by
      have h1 : A false (j + t) a b = A false j a b :=
        (hfixed _ hj a b hab).trans (hfixed _ (by omega) a b hab).symm
      have h2 := hSrc false j t ht hj a b (by omega)
      simp only [Y, Matrix.sub_apply] at h2 ⊢
      rw [h1]
      linear_combination -h2
    have hrec (j t : ℕ) (ht : t = 1 ∨ t = L) (hj : j + t ≤ L) :
        (∑ a : Fin d, (Z j t a a) ^ 2) =
          (c false t v 0 - c true t v 0) * Matrix.trace (Z j t) := by
      have hj₀ : j ≤ L := by omega
      have hlow : ∀ a b : Fin d, a < b → (T * (Y (j + t) - Y j)) a b = 0 :=
        bnd_shift_mul_lower v _ (hYlow j t ht hj)
      have h := boundary_edge_energy T (Shields.toeplitzLower (c false t v) d)
        (Shields.toeplitzLower (c true t v) d) (Shields.toeplitzLower (f false t v) d)
        (Shields.toeplitzLower (f true t v) d) (A false j) (A false (j + t)) (A true j)
        (A true (j + t)) (S false j) (S false (j + t)) (S true j) (S true (j + t))
        (no_tail_shift_commute v _) (no_tail_shift_commute v _) (no_tail_shift_commute v _)
        (no_tail_shift_commute v _) (toeplitz_lower_apply_lt _) (toeplitz_lower_apply_lt _)
        (toeplitz_lower_apply_lt _) (toeplitz_lower_apply_lt _) (hNode j hj₀) (hNode _ hj)
        (hEdge j t v ht hj hv) (hSelf j hj₀ v hv) (hSelf _ hj v hv)
        (bnd_shift_mul_strict v _ fun a b hab => hSrc false j t ht hj a b (by omega))
        (bnd_shift_mul_strict v _ fun a b hab => hSrc true j t ht hj a b (by omega))
        hlow
      rw [tracePair_self_eq_sum_squares T _ hlow] at h
      let Wd := Shields.toeplitzLower (c false t v) d - Shields.toeplitzLower (c true t v) d
      have hW : ∀ a b : Fin d, a < b → Wd a b = 0 := fun a b hab => by
        change Shields.toeplitzLower (c false t v) d a b -
          Shields.toeplitzLower (c true t v) d a b = 0
        rw [toeplitz_lower_apply_lt _ a b hab, toeplitz_lower_apply_lt _ a b hab, sub_zero]
      have hWd (a : Fin d) : Wd a a = c false t v 0 - c true t v 0 := by simp [Wd]
      change (∑ a, (Z j t a a) ^ 2) = Matrix.trace (Z j t * Wd) at h
      rw [trace_mul_lower _ _ hlow hW] at h
      simp only [hWd] at h
      rw [Matrix.trace, Finset.mul_sum]
      simpa only [Matrix.diag_apply, mul_comm (c false t v 0 - c true t v 0)] using h
    have ht : (∑ j ∈ Finset.range L, Matrix.trace (Z j 1)) = Matrix.trace (Z 0 L) := by
      simpa only [Z, zero_add, mul_sub, Matrix.trace_sub] using
        Finset.sum_range_sub (fun j => Matrix.trace (T * Y j)) L
    let δ := c false 1 v 0 - c true 1 v 0
    have hAdjSum : (∑ j : Fin L, ∑ a : Fin d, (Z j.val 1 a a) ^ 2) =
        δ * Matrix.trace (Z 0 L) := by
      let g (j : ℕ) : CohField := ∑ a : Fin d, (Z j 1 a a) ^ 2
      change (∑ j : Fin L, g j.val) = _
      rw [Fin.sum_univ_eq_sum_range g, ← ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        hrec j 1 (Or.inl rfl) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hIF : IsFormallyReal CohField := coh_field_isFormallyReal
    have hboth : (∑ j : Fin L, ∑ a : Fin d, (Z j.val 1 a a) ^ 2) +
        (∑ a : Fin d, (Z 0 L a a) ^ 2) = 0 := by
      rcases hEnd v hv hv0 with h0 | h0
      · have h := hrec 0 L (Or.inr rfl) (by omega)
        rw [h0, zero_mul] at h
        have hz0 : ∀ a ∈ (Finset.univ : Finset (Fin d)), Z 0 L a a = 0 :=
          sum_sq_eq_zero _ _ h
        have htr : Matrix.trace (Z 0 L) = 0 := Finset.sum_eq_zero fun a _ => hz0 a (by simp)
        rw [hAdjSum, htr, mul_zero, h, add_zero]
      · have h := hrec 0 L (Or.inr rfl) (by omega)
        rw [h0] at h
        rw [hAdjSum, h, neg_mul, add_neg_cancel]
    let ksum : (Fin L × Fin d) ⊕ Fin d → CohField :=
      Sum.elim (fun z => Z z.1.val 1 z.2 z.2) (fun a => Z 0 L a a)
    have hsq : ∑ x, (ksum x) ^ 2 = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      exact hboth
    have hz : Z j 1 k k = 0 :=
      sum_sq_eq_zero Finset.univ ksum (by simpa using hsq) (Sum.inl (⟨j, hj⟩, k)) (by simp)
    change (ordinaryStrideShift CohField d v * (Y (j + 1) - Y j)) k k = 0 at hz
    rw [bnd_shift_apply_mul, dite_eq_left (show v ≤ k.val by omega)] at hz
    have hk : (⟨k.val - v, (Nat.sub_le _ _).trans_lt k.isLt⟩ : Fin d) = i :=
      Fin.ext (by change k.val - v = i.val; omega)
    rw [hk] at hz
    have h2 := hSrc false j 1 (Or.inl rfl) (by omega) i k (by omega)
    simp only [Y, Matrix.sub_apply] at hz h2
    apply hne
    simp only [Matrix.sub_apply]
    linear_combination hz + h2
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => rfl
  | succ j ih =>
    intro hj i k hik
    have he : (A false (j + 1) - A false j) i k = 0 := by
      by_contra hn
      have hk := k.isLt
      have hm : k.val - i.val ∈ m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega, j, by omega, i, k, by omega, hn⟩
      exact hnone ⟨_, hm⟩
    exact (sub_eq_zero.mp he).trans (ih (by omega) i k hik)

end BoundaryUpper

end SkewRestorationBash
