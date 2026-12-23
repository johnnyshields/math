/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeEnergy

/-!
# The energy identity of the cap-to-first-marked edge, with a first-row source increment

`cap_edge_energy` takes the forward source window to be unchanged from the cap window to the first
band.  For the mixed (c) source the forward increment is `e_0 ⊗ r`, supported on the first row,
with no entry at or above the offset `d`.  The identity is unchanged: the diagonal of
`T_d (Zfs - Ifs)` still vanishes.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {w : ℕ}

/-- **The energy identity of the cap-to-first-marked edge, forward source increment on the first
row.** -/
theorem cap_edge_energy_first_row [CharZero K] {d : ℕ} (hd : d ≤ w)
    (Zf If Zt It Zfs Ifs Zts Its : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (cf : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zf - If) i j = 0)
    (ct : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zt - It) i j = 0)
    (cs : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zts - Its) i j = 0)
    (hsF : ∀ i j : Fin (w + 1), i ≠ 0 → (Zfs - Ifs) i j = 0)
    (hsF0 : (Zfs - Ifs) 0 ⟨d, by omega⟩ = 0)
    (hsFa : ∀ j : Fin (w + 1), d < j.val → (Zfs - Ifs) 0 j = 0) (hsT : ∀ i j : Fin (w + 1), i ≠ 0 →
        (Zts - Its) i j = 0)
    (hpair : (Zf - If) + (Zt - It) = (Zfs - Ifs) + (Zts - Its))
    (hIf : If 0 ⟨d, by omega⟩ = 0) (hIt : It 0 ⟨d, by omega⟩ = 0)
    (hIts : Its 0 ⟨d, by omega⟩ = 0)
    (hE : (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zf * ordinaryStrideShift K (w + 1) d *
      If) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zf - If) *
            lowerToeplitz w (colFn Zf ⟨d, by omega⟩))) +
        (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zt * ordinaryStrideShift K (w + 1) d *
          It) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zt - It) *
            lowerToeplitz w (colFn Zt ⟨d, by omega⟩))) =
      (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zfs * ordinaryStrideShift K (w + 1) d *
        Ifs) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zfs - Ifs) *
            lowerToeplitz w (colFn Zfs ⟨d, by omega⟩))) +
        (Matrix.trace (ordinaryStrideShift K (w + 1) d * Zts * ordinaryStrideShift K (w + 1) d *
          Its) +
          Matrix.trace (ordinaryStrideShift K (w + 1) d * (Zts - Its) *
            lowerToeplitz w (colFn Zts ⟨d, by omega⟩))))
    (hS1 : Matrix.trace (ordinaryStrideShift K (w + 1) d * Zf * ordinaryStrideShift K (w + 1) d *
      Zf) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Zt * ordinaryStrideShift K (w + 1) d * Zt) =
      Matrix.trace (ordinaryStrideShift K (w + 1) d * Zfs * ordinaryStrideShift K (w + 1) d * Zfs) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Zts * ordinaryStrideShift K (w + 1) d *
          Zts))
    (hS0 : Matrix.trace (ordinaryStrideShift K (w + 1) d * If * ordinaryStrideShift K (w + 1) d *
      If) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * It * ordinaryStrideShift K (w + 1) d * It) =
      Matrix.trace (ordinaryStrideShift K (w + 1) d * Ifs * ordinaryStrideShift K (w + 1) d * Ifs) +
        Matrix.trace (ordinaryStrideShift K (w + 1) d * Its * ordinaryStrideShift K (w + 1) d *
          Its)) :
    (∑ i, ((ordinaryStrideShift K (w + 1) d * (Zf - If)) i i) ^ 2 =
      (Zf - Zt) 0 ⟨d, by omega⟩ * ∑ i, (ordinaryStrideShift K (w + 1) d * (Zf - If)) i i) ∧
    (∑ i, ((ordinaryStrideShift K (w + 1) d * (Zt - It)) i i) ^ 2 =
      (Zt - Zf) 0 ⟨d, by omega⟩ * ∑ i, (ordinaryStrideShift K (w + 1) d * (Zt - It)) i i) := by
  classical
  set T := ordinaryStrideShift K (w + 1) d with hT
  let dI : Fin (w + 1) := ⟨d, by omega⟩
  have cF0 : ∀ i j : Fin (w + 1), i.val + d < j.val → (Zfs - Ifs) i j = 0 := by
    intro i j h
    by_cases hi : i = 0
    · subst hi; exact hsFa j (by simpa using h)
    · exact hsF i j hi
  -- per-reading identity
  have key : ∀ (Z I : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (u : ℕ → K),
      (∀ i j : Fin (w + 1), i.val + d < j.val → (Z - I) i j = 0) →
      2 * (Matrix.trace (T * Z * T * I) + Matrix.trace (T * (Z - I) * lowerToeplitz w u)) =
        Matrix.trace (T * Z * T * Z) + Matrix.trace (T * I * T * I) -
          ∑ i, ((T * (Z - I)) i i) ^ 2 + 2 * (u 0 * ∑ i, (T * (Z - I)) i i) := by
    intro Z I u hX
    rw [← trace_sq_eq d _ hX, ← trace_toeplitz_eq d _ u hX, trace_diff_sq]
    ring
  have kf := key Zf If (colFn Zf dI) cf
  have kt := key Zt It (colFn Zt dI) ct
  have kfs := key Zfs Ifs (colFn Zfs dI) cF0
  have kts := key Zts Its (colFn Zts dI) cs
  -- the sum identity
  have hsum : -(∑ i, ((T * (Zf - If)) i i) ^ 2) - ∑ i, ((T * (Zt - It)) i i) ^ 2 +
      2 * ((colFn Zf dI 0) * ∑ i, (T * (Zf - If)) i i) +
        2 * ((colFn Zt dI 0) * ∑ i, (T * (Zt - It)) i i) =
      -(∑ i, ((T * (Zfs - Ifs)) i i) ^ 2) - ∑ i, ((T * (Zts - Its)) i i) ^ 2 +
        2 * ((colFn Zfs dI 0) * ∑ i, (T * (Zfs - Ifs)) i i) +
          2 * ((colFn Zts dI 0) * ∑ i, (T * (Zts - Its)) i i) := by
    linear_combination (2 : K) * hE - hS1 - hS0 - kf - kt + kfs + kts
  have u0 : ∀ Z : Matrix (Fin (w + 1)) (Fin (w + 1)) K, colFn Z dI 0 = Z 0 dI := fun Z => by
    simpa using colFn_apply Z dI 0
  have hdI : dI.val = (0 : Fin (w + 1)).val + d := by simp [dI]
  have hdI' : dI.val = (0 : Fin (w + 1)).val + d := by simp [dI]
  have hdiag0 : ∀ i : Fin (w + 1), (T * (Zfs - Ifs)) i i = 0 := by
    intro i
    by_cases hi : i = dI
    · subst hi
      rw [capShift_mul_apply d _ dI 0 dI hdI']
      exact hsF0
    · rcases shift_diag_cases d (Zfs - Ifs) i with ⟨-, hx⟩ | ⟨k, hk, hx⟩
      · exact hx
      · have hk0 : k ≠ 0 := by
          intro h0
          apply hi
          apply Fin.ext
          rw [hk, h0]; simp [dI]
        rw [hx]; exact hsF k i hk0
  simp only [hdiag0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, neg_zero, mul_zero, add_zero, zero_sub, sub_zero] at hsum
  -- the pair identities off the first row
  have hoff : ∀ (k i : Fin (w + 1)), k ≠ 0 → (Zf - If) k i + (Zt - It) k i = 0 := by
    intro k i hk
    have h := congrFun (congrFun hpair k) i
    simp only [Matrix.add_apply] at h
    rw [h, hsF k i hk, zero_add, hsT k i hk]
  have hzz : (Zf - If) 0 dI + (Zt - It) 0 dI = (Zts - Its) 0 dI := by
    have h := congrFun (congrFun hpair 0) dI
    simp only [Matrix.add_apply] at h
    rw [h, hsF0, zero_add]
  have hdiag : ∀ (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)), i ≠ dI →
      (∀ k : Fin (w + 1), k ≠ 0 → X k i + Y k i = 0) → (T * Y) i i = -(T * X) i i := by
    intro X Y i hi hXY
    rcases shift_diag_cases d X i with ⟨hl, hx⟩ | ⟨k, hk, hx⟩
    · rcases shift_diag_cases d Y i with ⟨-, hy⟩ | ⟨k, hk, hy⟩
      · rw [hx, hy]; simp
      · omega
    · rcases shift_diag_cases d Y i with ⟨hl, -⟩ | ⟨k', hk', hy⟩
      · omega
      · have hkk : k' = k := Fin.ext (by omega)
        subst hkk
        have hk0 : k' ≠ 0 := by
          intro h0
          apply hi
          apply Fin.ext
          rw [hk', h0]; simp [dI]
        rw [hx, hy]
        linear_combination hXY k' hk0
  have hzero : ∀ (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i : Fin (w + 1)), i ≠ dI →
      (∀ k : Fin (w + 1), k ≠ 0 → X k i = 0) → (T * X) i i = 0 := by
    intro X i hi hX
    rcases shift_diag_cases d X i with ⟨-, hx⟩ | ⟨k, hk, hx⟩
    · exact hx
    · have hk0 : k ≠ 0 := by
        intro h0
        apply hi
        apply Fin.ext
        rw [hk, h0]; simp [dI]
      rw [hx]; exact hX k hk0
  have hMa : (T * (Zf - If)) dI dI = (Zf - If) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have hMb : (T * (Zt - It)) dI dI = (Zt - It) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have hMc : (T * (Zts - Its)) dI dI = (Zts - Its) 0 dI := capShift_mul_apply d _ dI 0 dI hdI
  have e1 : (Zf - If) 0 dI = Zf 0 dI := by rw [Matrix.sub_apply, hIf, sub_zero]
  have e2 : (Zt - It) 0 dI = Zt 0 dI := by rw [Matrix.sub_apply, hIt, sub_zero]
  have e3 : (Zts - Its) 0 dI = Zts 0 dI := by rw [Matrix.sub_apply, hIts, sub_zero]
  have hmain := energy_algebra (fun i => (T * (Zf - If)) i i) (fun i => (T * (Zt - It)) i i)
    (fun i => (T * (Zts - Its)) i i) dI ((Zf - If) 0 dI) ((Zt - It) 0 dI) ((Zts - Its) 0 dI)
    (fun i hi => hdiag (Zf - If) (Zt - It) i hi (fun k hk => hoff k i hk))
    (fun i hi => hzero (Zts - Its) i hi (fun k hk => hsT k i hk))
    hMa hMb hMc hzz (by
      rw [u0, u0, u0] at hsum
      rw [e1, e2, e3] at *
      linear_combination hsum)
  have e4 : (Zf - Zt) 0 dI = (Zf - If) 0 dI - (Zt - It) 0 dI := by
    rw [Matrix.sub_apply, e1, e2]
  have e5 : (Zt - Zf) 0 dI = (Zt - It) 0 dI - (Zf - If) 0 dI := by
    rw [Matrix.sub_apply, e1, e2]
  rw [e4, e5]
  exact hmain

end SkewRestorationBash
