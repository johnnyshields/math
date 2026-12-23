/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleResidueRun

/-!
# The same-index equation at shift one, without homogenization

The same-index equation at `q = 0` asks for the shift `T = I`, which no derivation of the field
supplies (`h_0 = 1`).  The Euler derivation does it indirectly.  Let `δ` be a derivation with
`δ(h_0) = 0` and `δ(h_r) = h_r` for `1 ≤ r < m` (the total-degree derivation on the low letters).
Its Toeplitz shift on the window is `T_w - I`.  The embedded negative inverse satisfies
`P T P = -P`, so the window block `A` of the normalized inverse satisfies `A T_w A = -A`, and the
adjacent equation of `δ` becomes `-A - A² + [A, W]` for each reading.  The paired sums of the
`-A` terms agree by the paired identity, so the traces of `A²` agree:
`tr(A₁²) + tr(A₂²) = tr(F₁²) + tr(F₂²)`.  This is exactly the same-index trace equation at `T = I`.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Shields

section Window

variable {K : Type*} [CommRing K] {N a m : ℕ}

/-- A sum over `Fin N` supported on a window is the sum over the window. -/
theorem sum_window (ha : a + m ≤ N) (f : Fin N → K)
    (hz : ∀ i : Fin N, i.val < a ∨ a + m ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ j : Fin m, f (strideWindow ha j) := by
  have hinj : Function.Injective (strideWindow ha) := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    change a + i.val = a + j.val at he
    omega
  calc
    _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).image (strideWindow ha), f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hz i ?_
      by_contra hn
      have hx : i.val - a < m := by omega
      apply hi
      refine Finset.mem_image.mpr ⟨⟨i.val - a, hx⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change a + (i.val - a) = i.val
      omega
    _ = _ := Finset.sum_image hinj.injOn

/-- **The window of a triple product.**  If `Q` has no entry from a row before the window into a
window column (`left`) and no entry from a window row to a column after it (`right`), and `H` is
lower triangular, the window block of `Q H Q` is the product of the window blocks. -/
theorem window_triple (ha : a + m ≤ N) (Q H : Matrix (Fin N) (Fin N) K)
    (hH : ∀ k l : Fin N, k.val < l.val → H k l = 0)
    (hleft : ∀ (k : Fin N) (j : Fin m), k.val < a → Q k (strideWindow ha j) = 0)
    (hright : ∀ (i : Fin m) (k : Fin N), a + m ≤ k.val → Q (strideWindow ha i) k = 0) :
    (Q * H * Q).submatrix (strideWindow ha) (strideWindow ha) =
      Q.submatrix (strideWindow ha) (strideWindow ha) *
        H.submatrix (strideWindow ha) (strideWindow ha) *
        Q.submatrix (strideWindow ha) (strideWindow ha) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hmid : ∀ k : Fin N, (k.val < a ∨ a + m ≤ k.val) →
      (∑ l, Q (strideWindow ha i) l * H l k) * Q k (strideWindow ha j) = 0 := by
    intro k hk
    rcases hk with hk | hk
    · rw [hleft k j hk, mul_zero]
    · have : ∑ l, Q (strideWindow ha i) l * H l k = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hlk : l.val < k.val
        · rw [hH l k hlk, mul_zero]
        · rw [hright i l (by omega), zero_mul]
      rw [this, zero_mul]
  rw [sum_window ha _ hmid]
  refine Finset.sum_congr rfl fun k' _ => ?_
  congr 1
  rw [sum_window ha (fun l => Q (strideWindow ha i) l * H l (strideWindow ha k'))]
  intro l hl
  rcases hl with hl | hl
  · rw [hH l (strideWindow ha k') (by change l.val < a + k'.val; omega), mul_zero]
  · rw [hright i l hl, zero_mul]

end Window

section Self

variable {R K : Type*} [CommSemiring R] [CommRing K] [Algebra R K]

/-- The window of a Toeplitz matrix is the Toeplitz matrix of the same series. -/
theorem toeplitzLower_submatrix_window {N a m : ℕ} (ha : a + m ≤ N) (h : ℕ → K) :
    (toeplitzLower h N).submatrix (strideWindow ha) (strideWindow ha) = toeplitzLower h m := by
  ext i j
  simp only [Matrix.submatrix_apply, toeplitzLower_apply, strideWindow]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left (by omega), ite_eq_left hij]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right hij]

/-- For a reading with `P T P = -P`, the normalized inverse satisfies `Q T Q = -Q`. -/
theorem normalized_inverse_triple {N : ℕ} (g : ℕ → K) (g0 : g 0 = 1) (h : ℕ → K)
    (P : Matrix (Fin N) (Fin N) K)
    (hinv : P * toeplitzLower h N * P = -P) :
    normalizedInverse (toeplitzGaugeUnit N g0) P * toeplitzLower h N *
        normalizedInverse (toeplitzGaugeUnit N g0) P =
      -normalizedInverse (toeplitzGaugeUnit N g0) P := by
  have hGH : Commute (↑(toeplitzGaugeUnit N g0) : Matrix (Fin N) (Fin N) K) (toeplitzLower h N) :=
    toeplitzLower_commute _ _ _
  set G := (toeplitzGaugeUnit N g0) with hG
  have e1 : (↑G : Matrix (Fin N) (Fin N) K) * toeplitzLower h N * (↑G⁻¹ : Matrix (Fin N) (Fin N) K) =
      toeplitzLower h N := by
    rw [hGH.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  simp only [normalizedInverse]
  calc (↑G⁻¹ : Matrix (Fin N) (Fin N) K) * P * ↑G * toeplitzLower h N *
        (↑G⁻¹ * P * ↑G)
      = ↑G⁻¹ * P * (↑G * toeplitzLower h N * ↑G⁻¹) * P * ↑G := by
        simp only [Matrix.mul_assoc]
    _ = ↑G⁻¹ * (P * toeplitzLower h N * P) * ↑G := by
        rw [e1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hinv]; simp [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]

/-- The window shift of an Euler-type derivation is the window Toeplitz matrix minus the identity. -/
theorem euler_shift {δ : Derivation R K K} {h : ℕ → K} {m : ℕ} (h0 : h 0 = 1)
    (hδ : ∀ r, 1 ≤ r → r < m → δ (h r) = h r) :
    toeplitzLower (fun r => δ (h (0 + r))) m = toeplitzLower h m - 1 := by
  ext i j
  simp only [toeplitzLower_apply, Matrix.sub_apply, Matrix.one_apply, zero_add]
  by_cases hij : j.val ≤ i.val
  · rw [ite_eq_left hij, ite_eq_left hij]
    by_cases hd : i.val - j.val = 0
    · have : i = j := Fin.ext (by omega)
      subst this
      simp [hd, h0]
    · have : i ≠ j := fun e => hd (by rw [e]; simp)
      rw [if_neg this, sub_zero]
      exact hδ _ (by omega) (by omega)
  · rw [ite_eq_right hij, ite_eq_right hij]
    have : i ≠ j := fun e => hij (by rw [e])
    rw [if_neg this]; simp

/-- **One reading of the same-index equation at shift one.** -/
theorem reading_self_trace {δ : Derivation R K K} {h : ℕ → K} {N a m : ℕ} {ha : a + m ≤ N}
    (D : ReadingData R K δ h N a m 0 ha ha) (h0 : h 0 = 1)
    (hδ : ∀ r, 1 ≤ r → r < m → δ (h r) = h r)
    (hinv : D.P * toeplitzLower h N * D.P = -D.P) :
    Matrix.trace (pathEdge (toeplitzLower (fun r => δ (h (0 + r))) m) D.conn
        (D.Q.submatrix (strideWindow ha) (strideWindow ha))
        (D.Q.submatrix (strideWindow ha) (strideWindow ha))) =
      -Matrix.trace (D.Q.submatrix (strideWindow ha) (strideWindow ha)) -
        Matrix.trace (D.Q.submatrix (strideWindow ha) (strideWindow ha) *
          D.Q.submatrix (strideWindow ha) (strideWindow ha)) := by
  set A := D.Q.submatrix (strideWindow ha) (strideWindow ha) with hA
  have hQ : D.Q * toeplitzLower h N * D.Q = -D.Q := normalized_inverse_triple D.g D.g0 h D.P hinv
  have hH : ∀ k l : Fin N, k.val < l.val → toeplitzLower h N k l = 0 := by
    intro k l hkl
    simp only [toeplitzLower_apply]; rw [ite_eq_right (by omega)]
  have hw := window_triple ha D.Q (toeplitzLower h N) hH
    (fun k j hk => D.left k j hk) (fun i k hk => D.right i k (by simpa using hk))
  rw [hQ] at hw
  have hAT : A * toeplitzLower h m * A = -A := by
    rw [← toeplitzLower_submatrix_window ha h]
    have := hw.symm
    rw [Matrix.submatrix_neg] at this
    exact this
  rw [euler_shift h0 hδ]
  simp only [pathEdge, Matrix.trace_add, Matrix.trace_sub]
  have hc : Matrix.trace (A * D.conn) = Matrix.trace (D.conn * A) := Matrix.trace_mul_comm _ _
  have h1 : Matrix.trace (A * (toeplitzLower h m - 1) * A) =
      -Matrix.trace A - Matrix.trace (A * A) := by
    have : A * (toeplitzLower h m - 1) * A = -A - A * A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAT]
    rw [this, Matrix.trace_sub, Matrix.trace_neg]
  rw [h1, hc]; ring

/-- **The paired same-index equation at shift one.**  For two actual and two reference readings
with equal windows and paired sums agreeing on the window entries, the traces of the squares of the
window blocks agree.

Hypotheses at the use site.  `h 0 = 1` (the physical letter at index zero), and `δ (h r) = h r` for
`1 ≤ r < m`, with the window size `m ≤ p` (a gap window has `m = p - w - 1`).  The derivation is the
total-degree derivation on the low letters, `exists_euler_low_derivation` in `MultipleEulerLetters`,
for `m ≤ top`; it is a different derivation of the residue field from the tested derivations `δ_q`
(driver `p + q`) that give the edge equations, and each is used for its own equation: the edge
equation at shift `T_q` by `δ_q`, the same-index equation at `T = I` by this one (the same-index
equations at `q ≥ 1` use the chart derivative `∂_{h_q}`, with `∂_{h_q} (h_r) = [r = q]`). -/
theorem residue_pair_self_one {δ : Derivation R K K} {h : ℕ → K} {N N' a a' m : ℕ}
    {ha : a + m ≤ N} {ha' : a' + m ≤ N'}
    (D₁ D₂ : ReadingData R K δ h N a m 0 ha ha)
    (E₁ E₂ : ReadingData R K δ h N' a' m 0 ha' ha')
    (h0 : h 0 = 1) (hδ : ∀ r, 1 ≤ r → r < m → δ (h r) = h r)
    (hinv₁ : D₁.P * toeplitzLower h N * D₁.P = -D₁.P)
    (hinv₂ : D₂.P * toeplitzLower h N * D₂.P = -D₂.P)
    (hinv₁' : E₁.P * toeplitzLower h N' * E₁.P = -E₁.P)
    (hinv₂' : E₂.P * toeplitzLower h N' * E₂.P = -E₂.P)
    (hdiag : ∀ i j : Fin m,
      (D₁.Q + D₂.Q) (strideWindow ha i) (strideWindow ha j) =
        (E₁.Q + E₂.Q) (strideWindow ha' i) (strideWindow ha' j)) :
    Matrix.trace (D₁.Q.submatrix (strideWindow ha) (strideWindow ha) *
          D₁.Q.submatrix (strideWindow ha) (strideWindow ha)) +
      Matrix.trace (D₂.Q.submatrix (strideWindow ha) (strideWindow ha) *
          D₂.Q.submatrix (strideWindow ha) (strideWindow ha)) =
    Matrix.trace (E₁.Q.submatrix (strideWindow ha') (strideWindow ha') *
          E₁.Q.submatrix (strideWindow ha') (strideWindow ha')) +
      Matrix.trace (E₂.Q.submatrix (strideWindow ha') (strideWindow ha') *
          E₂.Q.submatrix (strideWindow ha') (strideWindow ha')) := by
  have hedge := residue_pair_edge D₁ D₂ E₁ E₂ (fun r hr => absurd hr (Nat.not_lt_zero r)) hdiag
  have htr := congrArg Matrix.trace hedge
  simp only [Matrix.trace_add] at htr
  rw [reading_self_trace D₁ h0 hδ hinv₁, reading_self_trace D₂ h0 hδ hinv₂,
    reading_self_trace E₁ h0 hδ hinv₁', reading_self_trace E₂ h0 hδ hinv₂'] at htr
  have hsum : Matrix.trace (D₁.Q.submatrix (strideWindow ha) (strideWindow ha)) +
      Matrix.trace (D₂.Q.submatrix (strideWindow ha) (strideWindow ha)) =
      Matrix.trace (E₁.Q.submatrix (strideWindow ha') (strideWindow ha')) +
      Matrix.trace (E₂.Q.submatrix (strideWindow ha') (strideWindow ha')) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simpa using hdiag i i
  linear_combination -htr - hsum

end Self

end SkewRestorationBash
