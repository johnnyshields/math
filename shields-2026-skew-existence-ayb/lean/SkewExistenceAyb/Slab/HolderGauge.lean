/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Closeout.HolderUndo
import SkewExistenceAyb.Boundary.LowerIdentities
import SkewExistenceAyb.Slab.Align

/-!
# The near gauge of a holder

The first assertion of `lem:holder-price` at `K > 0`.  On a matched item `[a, a + H + K]` whose
near gauges agree below `b`, whose far gauges agree below `K` and whose intrinsic kernels agree on
the offsets used, the column of `[X]` at input `a + H` is its extreme times the near gauge.  With
the undo of the substitution on that column the near gauge is `T ^ a` below `b`.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff constantCoeff)

variable {N a H K b : ℕ} {F G D D' : Diagram} {h : Coequal F G N}

/-- **The holder column.**  `[X]_{a+i, a+H} = ν[i] [X]_{a, a+H}` for `i < b ≤ K`. -/
theorem holder_column (M : Matched (D := D) (D' := D') h a (H + K))
    (near : ∀ k < b, coeff k (M.right.nu h.right) = coeff k (M.left.nu h.left))
    (far : ∀ y < K, coeff y (M.right.mu h.right) = coeff y (M.left.mu h.left))
    (box : ∀ p < b, ∀ q ≤ K, ent (cM M.left.connected M.left.span_eq) p q
      = ent (cM M.right.connected M.right.span_eq) p q)
    (hbK : b ≤ K) {i : ℕ} (hi : i < b) :
    ent h.xM (a + i) (N - (a + H))
      = coeff i (M.left.nu h.left) * ent h.xM a (N - (a + H)) := by
  have hlt : a + (H + K) < N := h.span_left ▸ M.left.lt_span
  set ν := M.left.nu h.left with hν
  set Δμ : ℕ → HField := fun y => coeff y (M.right.mu h.right) - coeff y (M.left.mu h.left)
    with hΔμ
  have column : ∀ j < b, ent h.xM (a + j) (N - (a + H))
      = coeff j ν * (-(Δμ K * (chi M.left.connected)⁻¹)) := by
    intro j hj
    have hF := M.left.local_block h.left h.span_left (x := j) (y := K) (by omega) (by omega)
    have hG := M.right.local_block h.right h.span_right (x := j) (y := K) (by omega) (by omega)
    rw [show a + (H + K) - K = a + H by omega] at hF hG
    have hX : ent h.xM (a + j) (N - (a + H))
        = ent (cM h.right h.span_right) (a + j) (N - (a + H))
          - ent (cM h.left h.span_left) (a + j) (N - (a + H)) := by
      rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
        ent_of_lt _ (by omega) (by omega), Coequal.xM, Matrix.sub_apply]
    rw [hX, hF, hG, ← sum_sub_distrib]
    have term : ∀ p ∈ range (j + 1),
        (∑ q ∈ range (K + 1), coeff (j - p) (M.right.nu h.right) * coeff (K - q)
            (M.right.mu h.right) * (ent (cM M.right.connected M.right.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi M.right.connected)⁻¹ else 0))
          - ∑ q ∈ range (K + 1), coeff (j - p) ν * coeff (K - q) (M.left.mu h.left)
            * (ent (cM M.left.connected M.left.span_eq) p q
              - if p = 0 ∧ q = 0 then (chi M.left.connected)⁻¹ else 0)
          = if p = 0 then coeff j ν * (-(Δμ K * (chi M.left.connected)⁻¹)) else 0 := by
      intro p hp
      have hp' := mem_range.1 hp
      rw [← sum_sub_distrib, sum_eq_single 0]
      · rw [near _ (by omega), M.chi_eq, ent_cM_col_zero, ent_cM_col_zero, Nat.sub_zero]
        split_ifs with h0 h1 h1
        · subst h1
          rw [Nat.sub_zero]
          simp only [hΔμ]
          ring
        · exact absurd h0.1 h1
        · exact absurd ⟨h1, rfl⟩ h0
        · ring
      · intro q hq hq0
        have hq' := mem_range.1 hq
        rw [near _ (by omega), far _ (by omega), ← box p (by omega) q (by omega), M.chi_eq,
          ite_eq_right (fun c => hq0 c.2), sub_self]
      · exact fun c => absurd (mem_range.2 (Nat.succ_pos K)) c
    rw [sum_congr rfl term, sum_ite_eq' (range (j + 1)) 0,
      ite_eq_left (mem_range.2 (Nat.succ_pos j))]
  have c0 : coeff 0 ν = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hν, (constantCoeff_nu M.left h.left).1]
  have h0 := column 0 (by omega)
  rw [Nat.add_zero, c0, one_mul] at h0
  rw [column i hi, h0]

/-- **`lem:holder-price`, the near gauge at `K > 0`**: with the price strips at `a` and a nonzero
extreme, the near gauge of the holder is `T ^ a` below `b`, where `[X] = X'(T u, T v)`. -/
theorem holder_gauge (M : Matched (D := D) (D' := D') h a (H + K)) {T : PowerSeries HField}
    {X' : ℕ → ℕ → HField} {m : ℕ} (hm : m = N - H)
    (near : ∀ k < b, coeff k (M.right.nu h.right) = coeff k (M.left.nu h.left))
    (far : ∀ y < K, coeff y (M.right.mu h.right) = coeff y (M.left.mu h.left))
    (box : ∀ p < b, ∀ q ≤ K, ent (cM M.left.connected M.left.span_eq) p q
      = ent (cM M.right.connected M.right.span_eq) p q)
    (hbK : b ≤ K) (hT : constantCoeff T = 1) (below : ∀ p q, p + q < m → X' p q = 0)
    (diag : ∀ i, 0 < i → i < b → X' (a + i) (m - (a + i)) = 0)
    (strip : ∀ i j, j < i → i < b → X' (a + i) (m - a - j) = 0)
    (subs : ∀ i < b, ent h.xM (a + i) (N - (a + H)) = subst T X' (a + i) (m - a))
    (extreme : ent h.xM a (N - (a + H)) ≠ 0) {i : ℕ} (hi : i < b) :
    coeff i (M.left.nu h.left) = coeff i (T ^ a) := by
  have hlt : a + (H + K) < N := h.span_left ▸ M.left.lt_span
  have ham : a ≤ m := by omega
  have undo : ∀ j < b, ent h.xM (a + j) (N - (a + H)) = X' a (m - a) * coeff j (T ^ a) := by
    intro j hj
    rw [subs j hj]
    exact Closeout.undo_column hT below ham diag strip hj
  have c0 : coeff 0 (T ^ a) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hT, one_pow]
  have base := undo 0 (by omega)
  rw [Nat.add_zero, c0, mul_one] at base
  have h1 := holder_column M near far box hbK hi
  rw [undo i hi, base] at h1
  rw [base] at extreme
  exact mul_right_cancel₀ extreme (h1.symm.trans (mul_comm _ _))

/-- The hypotheses of `holder_column` hold, degenerately, on a word compared with itself
(`K = b = 1`, `H = 0`). -/
theorem holder_column_nonvacuous :
    ∃ (F D : Diagram) (h : Coequal F F 7) (M : Matched (D := D) (D' := D) h 2 (0 + 1)),
      (∀ k < 1, coeff k (M.right.nu h.right) = coeff k (M.left.nu h.left)) ∧
      (∀ y < 1, coeff y (M.right.mu h.right) = coeff y (M.left.mu h.left)) := by
  obtain ⟨F, D, h, M, -⟩ := matched_align_nonvacuous
  exact ⟨F, D, h, M, fun _ _ => rfl, fun _ _ => rfl⟩

end SkewExistenceAyb.Slab
