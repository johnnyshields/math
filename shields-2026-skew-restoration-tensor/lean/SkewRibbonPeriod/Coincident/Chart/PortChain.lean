-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/PortChain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/PortChain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/PortChain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.SeamRecursion

/-!
# The port chain with equal band blocks

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:weighted-seam-ribbon`).

When all the internal band blocks are the same matrix, the port ratios `q_i` are one constant `q`.
`portT q x` is the solution of the unitriangular port recursion `T_0 = 1`,
`T_a = - q ∑_{b < a} x_{a-b} T_b`, and the last port sum `∑_{b < L} x_{L-b} T_b` is the seam sum
(`seamSum_const_eq`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

variable {K : Type*} [CommRing K]

/-- The port recursion `T_0 = 1`, `T_a = - q ∑_{b<a} x_{a-b} T_b`. -/
def portT (q : K) (x : ℕ → K) : ℕ → K
  | a => (if a = 0 then 1 else 0) -
      q * ∑ b ∈ (range a).attach, x (a - b.1) * portT q x b.1
termination_by a => a
decreasing_by exact Finset.mem_range.mp b.2

theorem portT_zero (q : K) (x : ℕ → K) : portT q x 0 = 1 := by
  rw [portT]; simp

/-- The recursion with an ordinary sum over `range`. -/
theorem portT_eq (q : K) (x : ℕ → K) (a : ℕ) :
    portT q x a = (if a = 0 then 1 else 0) - q * ∑ b ∈ range a, x (a - b) * portT q x b := by
  rw [portT]
  congr 2
  exact Finset.sum_attach (range a) (fun b => x (a - b) * portT q x b)

/-- The last port sum. -/
def portSum (q : K) (x : ℕ → K) (L : ℕ) : K := ∑ b ∈ range L, x (L - b) * portT q x b

theorem portT_succ (q : K) (x : ℕ → K) {a : ℕ} (ha : 0 < a) :
    portT q x a = - (q * portSum q x a) := by
  have h0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
  rw [portT_eq, portSum]; simp [h0]

/-- The seam sum with constant port ratio depends only on the length. -/
theorem seamSum_shift (x : ℕ → K) (q : K) (d : ℕ) :
    ∀ p : ℕ, seamSum x (fun _ => q) p (p + d) = seamSum x (fun _ => q) 0 d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [seamSum, runsAux]
    · rw [seamSum_first_cut x (fun _ => q) p (p + d), seamSum_first_cut x (fun _ => q) 0 d]
      simp only [Nat.add_sub_cancel_left, Nat.sub_zero]
      congr 1
      refine Finset.sum_nbij' (fun m => m - p) (fun m => m + p) ?_ ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ioo] at hm ⊢; omega
      · intro m hm; simp only [Finset.mem_Ioo] at hm ⊢; omega
      · intro m hm; simp only [Finset.mem_Ioo] at hm; omega
      · intro m hm; omega
      · intro m hm
        simp only [Finset.mem_Ioo] at hm
        have h1 : p + d - m < d := by omega
        have := ih (p + d - m) h1 m
        have e : m + (p + d - m) = p + d := by omega
        rw [e] at this
        have h2 : d - (m - p) < d := by omega
        have h3 := ih (d - (m - p)) h2 (m - p)
        have e2 : m - p + (d - (m - p)) = d := by omega
        rw [e2] at h3
        have e3 : p + d - m = d - (m - p) := by omega
        rw [this, h3, e3]

/-- The seam sum from `0` is the last port sum. -/
theorem seamSum_const_eq (x : ℕ → K) (q : K) (L : ℕ) (hL : 0 < L) :
    seamSum x (fun _ => q) 0 L = portSum q x L := by
  induction L using Nat.strong_induction_on with
  | _ n ih =>
    rw [seamSum_first_cut x (fun _ => q) 0 n]
    have hsh : ∀ m ∈ Finset.Ioo 0 n,
        seamSum x (fun _ => q) m n = seamSum x (fun _ => q) 0 (n - m) := by
      intro m hm
      simp only [Finset.mem_Ioo] at hm
      have := seamSum_shift x q (n - m) m
      rwa [Nat.add_sub_cancel' hm.2.le] at this
    rw [Finset.sum_congr rfl fun m hm => by rw [hsh m hm]]
    rw [portSum, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hL, portT_zero]
    simp only [Nat.sub_zero, mul_one, Nat.sub_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    have hIco : Finset.Ico 1 n = Finset.Ioo 0 n := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    rw [hIco]
    refine Finset.sum_nbij' (fun m => n - m) (fun m => n - m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Ioo] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_Ioo] at hm ⊢; omega
    · intro m hm; simp only [Finset.mem_Ioo] at hm; omega
    · intro m hm; simp only [Finset.mem_Ioo] at hm; omega
    · intro m hm
      simp only [Finset.mem_Ioo] at hm
      have hb : 0 < n - m := by omega
      have hlt : n - m < n := by omega
      rw [portT_succ q x hb, ← ih (n - m) hlt hb]
      have e : n - (n - m) = m := by omega
      rw [e]; ring

end SkewRibbonPeriod
