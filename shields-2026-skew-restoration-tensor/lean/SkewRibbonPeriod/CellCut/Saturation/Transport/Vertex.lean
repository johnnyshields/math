-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Vertex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Vertex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/Vertex.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.Ribbon
import SkewRibbonPeriod.CellCut.Operators

/-!
# The vertex sum of a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the vertex decomposition behind `eq:vertex-mask`.

The vertex derivation `D = V_L + δ_L` sends `H_q` to `(q - L + 1) H_{q-L}`, one copy of
`H_{q-L}` for each segment position `p ∈ [0, q - L]`.  Hence `D Q_C(N)` is the sum over the
positions `p` of the segment contributions `vertexW C L p N`, defined by the last-cut recursion.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

/-- The vertex derivation `V_L + δ_L`. -/
noncomputable def vertDer (L : ℕ) : Derivation ℚ CompleteRing CompleteRing :=
  weightDer L + hallDer L

theorem vertDer_complete {L : ℕ} (hL : 1 ≤ L) (q : ℤ) :
    vertDer L (complete q) = ((q - L + 1 : ℤ) : ℚ) • complete (q - L) := by
  unfold vertDer
  rw [Derivation.add_apply, weightDer_complete hL, hallDer_complete hL,
    show (((q - L + 1 : ℤ)) : ℚ) = ((q - L : ℤ) : ℚ) + 1 by push_cast; ring, add_smul, one_smul]

/-- The contribution of the segment at position `p` to the vertex sum of `Q_C(N)`: the last cut
`j` lies either after the segment (`p + L ≤ j`, leaving a shorter segment contribution) or before
it (`j ≤ p`, the segment is removed from the last block). -/
noncomputable def vertexW (C : Finset ℕ) (L p : ℕ) : ℕ → CompleteRing
  | N => complete ((N : ℤ) - L) -
      ∑ j ∈ ((Ioo 0 N).filter (fun j => j ∈ C ∧ p + L ≤ j)).attach,
        complete ((N : ℤ) - j.1) * vertexW C L p j.1 -
      ∑ j ∈ (Ioo 0 N).filter (fun j => j ∈ C ∧ j ≤ p),
        complete ((N : ℤ) - L - j) * ribQ C j
  termination_by N => N
  decreasing_by
    have := j.2
    simp only [Finset.mem_filter, Finset.mem_Ioo] at this
    omega

theorem vertexW_eq (C : Finset ℕ) (L p N : ℕ) :
    vertexW C L p N = complete ((N : ℤ) - L) -
      ∑ j ∈ (Ioo 0 N).filter (fun j => j ∈ C ∧ p + L ≤ j),
        complete ((N : ℤ) - j) * vertexW C L p j -
      ∑ j ∈ (Ioo 0 N).filter (fun j => j ∈ C ∧ j ≤ p),
        complete ((N : ℤ) - L - j) * ribQ C j := by
  rw [vertexW, Finset.sum_attach ((Ioo 0 N).filter (fun j => j ∈ C ∧ p + L ≤ j))
    (fun j => complete ((N : ℤ) - j) * vertexW C L p j)]

theorem sum_ite_interval (L N a : ℕ) (x : CompleteRing) (hx : N < a + L → x = 0) :
    ∑ p ∈ range (N + 1), (if a ≤ p ∧ p + L ≤ N then x else 0) =
      (((N : ℤ) - L - a + 1 : ℤ) : ℚ) • x := by
  by_cases h : a + L ≤ N
  · rw [← Finset.sum_filter, Finset.sum_const]
    have hf : (range (N + 1)).filter (fun p => a ≤ p ∧ p + L ≤ N) = Icc a (N - L) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hf, Nat.card_Icc, ← Nat.cast_smul_eq_nsmul ℚ]
    congr 1
    have : ((N - L + 1 - a : ℕ) : ℤ) = (N : ℤ) - L - a + 1 := by omega
    rw [← this]; push_cast; rfl
  · have h0 := hx (by omega)
    rw [h0]; simp

/-- **Vertex sum.**  `(V_L + δ_L) Q_C(N)` is the sum over segment positions `p` of the segment
contributions. -/
theorem vertDer_ribQ {L : ℕ} (hL : 1 ≤ L) (C : Finset ℕ) :
    ∀ N : ℕ, vertDer L (ribQ C N) =
      ∑ p ∈ range (N + 1), if p + L ≤ N then vertexW C L p N else 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ribQ_zero, Derivation.map_one_eq_zero]
    intro h; omega
  · set S := (Ioo 0 N).filter (· ∈ C) with hSdef
    have hmem : ∀ j ∈ S, 0 < j ∧ j < N ∧ j ∈ C := by
      intro j hj
      simp only [hSdef, Finset.mem_filter, Finset.mem_Ioo] at hj
      exact ⟨hj.1.1, hj.1.2, hj.2⟩
    have hS1 : ∀ p, (Ioo 0 N).filter (fun j => j ∈ C ∧ p + L ≤ j) = S.filter (fun j => p + L ≤ j) :=
      fun p => by rw [hSdef, Finset.filter_filter]
    have hS2 : ∀ p, (Ioo 0 N).filter (fun j => j ∈ C ∧ j ≤ p) = S.filter (fun j => j ≤ p) :=
      fun p => by rw [hSdef, Finset.filter_filter]
    have hsub : ∀ p, vertexW C L p N = complete ((N : ℤ) - L) -
        ∑ j ∈ S, (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0) -
        ∑ j ∈ S, (if j ≤ p then complete ((N : ℤ) - L - j) * ribQ C j else 0) := by
      intro p
      rw [vertexW_eq, hS1, hS2, Finset.sum_filter (s := S) (p := fun j => p + L ≤ j),
        Finset.sum_filter (s := S) (p := fun j => j ≤ p)]
    simp only [hsub]
    -- split the right side
    have hr : ∀ p, (if p + L ≤ N then complete ((N : ℤ) - L) -
        ∑ j ∈ S, (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0) -
        ∑ j ∈ S, (if j ≤ p then complete ((N : ℤ) - L - j) * ribQ C j else 0) else 0) =
        (if 0 ≤ p ∧ p + L ≤ N then complete ((N : ℤ) - L) else 0) -
        ∑ j ∈ S, (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0) -
        ∑ j ∈ S, (if p + L ≤ N ∧ j ≤ p then complete ((N : ℤ) - L - j) * ribQ C j else 0) := by
      intro p
      by_cases hp : p + L ≤ N
      · simp only [hp, zero_le, true_and, if_true]
      · have h1 : ∀ j ∈ S, ¬ (p + L ≤ j) := fun j hj => by
          have := (hmem j hj).2.1; omega
        simp only [hp, false_and, if_false, and_false]
        rw [Finset.sum_eq_zero (fun j hj => if_neg (h1 j hj))]
        simp
    simp only [hr, Finset.sum_sub_distrib]
    rw [ribQ_succ C hN, map_sub, map_sum]
    have hLm : ∀ j ∈ S, vertDer L (complete ((N : ℤ) - j) * ribQ C j) =
        complete ((N : ℤ) - j) * vertDer L (ribQ C j) +
          ribQ C j * vertDer L (complete ((N : ℤ) - j)) := by
      intro j _
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Finset.sum_congr rfl hLm, Finset.sum_add_distrib]
    -- term 1
    have t1 : vertDer L (complete (N : ℤ)) =
        ∑ p ∈ range (N + 1), (if 0 ≤ p ∧ p + L ≤ N then complete ((N : ℤ) - L) else 0) := by
      rw [sum_ite_interval L N 0 _ (fun h => complete_of_neg (by omega)), vertDer_complete hL]
      congr 2; push_cast; ring
    -- term 2
    have t2 : ∑ j ∈ S, complete ((N : ℤ) - j) * vertDer L (ribQ C j) =
        ∑ p ∈ range (N + 1), ∑ j ∈ S,
          (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨_, hjN, _⟩ := hmem j hj
      rw [ih j hjN, Finset.mul_sum]
      have : ∑ p ∈ range (N + 1), (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0)
          = ∑ p ∈ range (j + 1), (if p + L ≤ j then complete ((N : ℤ) - j) * vertexW C L p j else 0) := by
        symm
        apply Finset.sum_subset
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x _ hx
          simp only [Finset.mem_range] at hx
          rw [if_neg (by omega)]
      rw [this]
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
    -- term 3
    have t3 : ∑ j ∈ S, ribQ C j * vertDer L (complete ((N : ℤ) - j)) =
        ∑ p ∈ range (N + 1), ∑ j ∈ S,
          (if p + L ≤ N ∧ j ≤ p then complete ((N : ℤ) - L - j) * ribQ C j else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have h := sum_ite_interval L N j (complete ((N : ℤ) - L - j) * ribQ C j)
        (fun h => by rw [complete_of_neg (by omega), zero_mul])
      rw [vertDer_complete hL, mul_smul_comm]
      have e : ∀ p, ((if p + L ≤ N ∧ j ≤ p then complete ((N : ℤ) - L - j) * ribQ C j else 0)) =
          (if j ≤ p ∧ p + L ≤ N then complete ((N : ℤ) - L - j) * ribQ C j else 0) := by
        intro p
        simp only [and_comm]
      simp only [e]
      rw [h, mul_comm (ribQ C j) (complete _)]
      have h1 : (N : ℤ) - j - L = N - L - j := by ring
      rw [h1]
    rw [t1, t2, t3]
    abel

end SkewRibbonPeriod
