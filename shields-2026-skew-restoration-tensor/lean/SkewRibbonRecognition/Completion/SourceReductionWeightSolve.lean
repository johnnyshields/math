-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightSolve.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightSolve.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightSolve.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDegree

/-!
# The successive affine solves for the pivots

The rational coordinate change `z_k = (A f_k - 𝓡_k)/a_k` of `shields-2026-skew-ribbon-recognition.tex`
(proof of `rt:principal-star`, "Moving pivots and their weighted budget"), over an abstract ring `K`
in which every coefficient `a_k` is a unit.  The pivots are the variables `z_k` of
`MvPolynomial (Fin M) K` and the coordinates `f_k` are the variables of a second copy; the weight of
index `k` is `w k`.  If `G_k = a_k z_k + P_k`, where `P_k` involves only `z_j` with `j < k` and has
weight at most `w k`, then there are polynomials `q_k` in the `f`-variables, of weight at most `w k`,
with `G_k (q) = A f_k` for all `k` simultaneously (`exists_solve`).  This is the bound
`deg_f z_k ≤ k` of the paper.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial

section solve

variable {K : Type*} [CommRing K] {M : ℕ}

/-- The polynomial `p` involves only the variables of index below `n`. -/
def VarsLt (n : ℕ) (p : MvPolynomial (Fin M) K) : Prop :=
  ∀ d ∈ p.support, ∀ i : Fin M, n ≤ (i : ℕ) → d i = 0

theorem aeval_congr_vars {n : ℕ} {p : MvPolynomial (Fin M) K} (hp : VarsLt n p)
    (q q' : Fin M → MvPolynomial (Fin M) K) (h : ∀ i : Fin M, (i : ℕ) < n → q i = q' i) :
    MvPolynomial.aeval q p = MvPolynomial.aeval q' p := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : (i : ℕ) < n := by
    by_contra hlt
    push Not at hlt
    exact (Finsupp.mem_support_iff.1 hi) (hp d hd i hlt)
  rw [h i hi']

theorem VarsLt.aeval_update {n : ℕ} {p : MvPolynomial (Fin M) K} (hp : VarsLt n p)
    (q : Fin M → MvPolynomial (Fin M) K) (k : Fin M) (hk : (k : ℕ) = n)
    (x : MvPolynomial (Fin M) K) :
    MvPolynomial.aeval (Function.update q k x) p = MvPolynomial.aeval q p :=
  aeval_congr_vars hp _ _ fun i hi => by
    rw [Function.update_of_ne]; intro h; subst h; omega

theorem VarsLt.affine (c : K) (k : Fin M) {p : MvPolynomial (Fin M) K}
    (hp : VarsLt (k : ℕ) p) :
    VarsLt ((k : ℕ) + 1) (MvPolynomial.C c * MvPolynomial.X k + p) := by
  classical
  intro d hd i hi
  have hs := MvPolynomial.support_add hd
  rcases Finset.mem_union.1 hs with h | h
  · have : d ∈ (MvPolynomial.C c * MvPolynomial.X k : MvPolynomial (Fin M) K).support := h
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.support_monomial] at this
    split_ifs at this with h0
    · simp at this
    · rw [Finset.mem_singleton] at this
      subst this
      have : i ≠ k := fun h => by subst h; omega
      simp [Finsupp.single_apply, this.symm]
  · exact hp d h i (by omega)

/-- **The affine solves.**  Let `a k` be units, `P k` involve only variables of index below `k`,
and have weight at most `w k`.  Then the coordinate change has weight at most `w k` in `f`. -/
theorem exists_solve (w : Fin M → ℕ) (a : Fin M → K) (ha : ∀ k, IsUnit (a k)) (A : K)
    (P : Fin M → MvPolynomial (Fin M) K) (hv : ∀ k : Fin M, VarsLt (k : ℕ) (P k))
    (hw : ∀ k, WDeg w (w k) (P k)) :
    ∃ q : Fin M → MvPolynomial (Fin M) K, (∀ k, WDeg w (w k) (q k)) ∧
      ∀ k, MvPolynomial.aeval q (MvPolynomial.C (a k) * MvPolynomial.X k + P k) =
        MvPolynomial.C A * MvPolynomial.X k := by
  classical
  have main : ∀ n : ℕ, ∃ q : Fin M → MvPolynomial (Fin M) K,
      (∀ k : Fin M, n ≤ (k : ℕ) → q k = 0) ∧ (∀ k : Fin M, WDeg w (w k) (q k)) ∧
      ∀ k : Fin M, (k : ℕ) < n →
        MvPolynomial.aeval q (MvPolynomial.C (a k) * MvPolynomial.X k + P k) =
          MvPolynomial.C A * MvPolynomial.X k := by
    intro n
    induction n with
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, fun k => WDeg.zero _, fun k hk => by omega⟩
    | succ n ih =>
      obtain ⟨q, hq0, hqw, hqe⟩ := ih
      by_cases hn : n < M
      · obtain ⟨k, hkn⟩ : ∃ k : Fin M, (k : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
        obtain ⟨u, hu⟩ := ha k
        set x : MvPolynomial (Fin M) K :=
          MvPolynomial.C (↑u⁻¹ : K) * (MvPolynomial.C A * MvPolynomial.X k -
            MvPolynomial.aeval q (P k)) with hx
        have hxw : WDeg w (w k) x := by
          have h1 : WDeg w (w k) (MvPolynomial.X k : MvPolynomial (Fin M) K) := WDeg.var k
          have h2 := ((h1.C_mul A).sub ((hw k).aeval q hqw)).C_mul (↑u⁻¹ : K)
          exact h2
        refine ⟨Function.update q k x, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; omega
          · rw [Function.update_of_ne hjk]; exact hq0 j (by
              have : (j : ℕ) ≠ n := fun h => hjk (Fin.ext (by omega))
              omega)
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa using hxw
          · rw [Function.update_of_ne hjk]; exact hqw j
        · intro j hj
          have hPj : VarsLt (j : ℕ) (P j) := hv j
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
          · have hjk : j ≠ k := fun h => by subst h; omega
            have hE := hqe j hlt
            have hV : VarsLt ((j : ℕ) + 1) (MvPolynomial.C (a j) * MvPolynomial.X j + P j) :=
              VarsLt.affine (a j) j (hv j)
            rw [aeval_congr_vars hV (Function.update q k x) q fun i hi => by
              rw [Function.update_of_ne]; intro h; subst h; omega]
            exact hE
          · have hjk : j = k := Fin.ext (by omega)
            rw [hjk]
            rw [map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Function.update_self,
              (hv k).aeval_update q k rfl x, hx, MvPolynomial.algebraMap_eq, ← mul_assoc,
              ← MvPolynomial.C_mul, ← hu, Units.mul_inv, map_one, one_mul]
            ring
      · exact ⟨q, fun j hj => hq0 j (by omega), hqw, fun j hj => hqe j (by omega)⟩
  obtain ⟨q, -, hqw, hqe⟩ := main M
  exact ⟨q, hqw, fun k => hqe k k.2⟩

end solve

end SkewRibbonRecognition
