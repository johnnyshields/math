-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPivot.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPivot.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightPivot.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightMap

/-!
# The pivot bound `deg_f z_k ≤ k`

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"), the displayed inductions `G_k = a_k z_k + 𝓡_k` and `deg_f z_k ≤ k`.  At an
ordinary finer with period `r` and width `v`, the pivots are `z_k = h_{r k + v}`, `1 ≤ k ≤ M`
(`pivIdx`), and `coord` sends them to the variables of a polynomial ring over the fraction field of
`Λ`.  In these coordinates:

* `pivotCoeff_noPivot`: the coefficient `a_k` involves no pivot letter;
* `insG_wdeg`: the probe `G_k` has pivot weight at most `k`, with `z_j` of weight `j` (the
  statements carry the doubled weights `2 j`);
* `pivot_coordinates`: the successive affine solves `z_k = (A f_k - 𝓡_k)/a_k` exist, with
  `f_k` of weight `k`, and the solution `z_k` has weighted degree at most `k` in `f`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewGluing Finsupp SkewRibbonRecognition.Comparison Finset

/-- The `k`-th pivot letter `h_{r (k+1) + v}`, indexed from zero. -/
noncomputable def pivIdx (r v : ℤ) (k : ℕ) : ℕ+ := Nat.toPNat' (r * ((k : ℤ) + 1) + v).toNat

theorem pivIdx_coe {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (k : ℕ) :
    ((pivIdx r v k : ℕ+) : ℤ) = r * ((k : ℤ) + 1) + v := by
  have : 0 < r * ((k : ℤ) + 1) + v := by positivity
  have h0 : 0 < (r * ((k : ℤ) + 1) + v).toNat := by omega
  unfold pivIdx
  rw [show (((Nat.toPNat' (r * ((k : ℤ) + 1) + v).toNat : ℕ+) : ℕ) : ℤ) = _ from rfl,
    Nat.toPNat'_coe, if_pos h0]
  omega

theorem pivIdx_injective {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (M : ℕ) :
    Function.Injective (fun k : Fin M => pivIdx r v k) := by
  intro a b h
  have h1 := pivIdx_coe hr hv0 a
  have h2 := pivIdx_coe hr hv0 b
  have : ((pivIdx r v a : ℕ+) : ℤ) = (pivIdx r v b : ℕ+) := by
    simpa using congrArg (fun x : ℕ+ => (x : ℤ)) h
  rw [h1, h2] at this
  have : (a : ℤ) = b := by nlinarith
  exact Fin.ext (by exact_mod_cast this)

theorem weight_mono {σ : Type*} {w w' : σ → ℕ} (h : ∀ n, w n ≤ w' n) (d : σ →₀ ℕ) :
    Finsupp.weight w d ≤ Finsupp.weight w' d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => by simpa using Nat.mul_le_mul_left (d i) (h i)

/-- The doubled weight of the `k`-th pivot. -/
def wPiv {M : ℕ} (k : Fin M) : ℕ := 2 * ((k : ℕ) + 1)

theorem wsig_le_pivW {r v : ℤ} (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r) {M : ℕ} (n : ℕ+) :
    wsig (fun k : Fin M => pivIdx r v k) wPiv n ≤ pivW r v n := by
  by_cases h : ∃ k : Fin M, pivIdx r v k = n
  · obtain ⟨k, rfl⟩ := h
    rw [wsig_pi _ (pivIdx_injective hr hv0 M)]
    unfold pivW wPiv
    have hc := pivIdx_coe hr hv0 k
    have e1 : ((pivIdx r v k : ℕ+) : ℤ) % r = v := by
      rw [hc]
      exact (Int.ediv_emod_unique (a := r * ((k : ℤ) + 1) + v) (b := r) (r := v) (q := (k : ℤ) + 1)
        hr).2 ⟨by ring, hv0, hv⟩ |>.2
    have e2 : ((pivIdx r v k : ℕ+) : ℤ) / r = (k : ℤ) + 1 := by
      rw [hc]
      exact (Int.ediv_emod_unique (a := r * ((k : ℤ) + 1) + v) (b := r) (r := v) (q := (k : ℤ) + 1)
        hr).2 ⟨by ring, hv0, hv⟩ |>.1
    have e3 : v < ((pivIdx r v k : ℕ+) : ℤ) := by rw [hc]; nlinarith
    rw [if_pos ⟨e1, e3⟩, e2]
    simp
  · rw [wsig_other _ (pivIdx_injective hr hv0 M) wPiv (fun k hk => h ⟨k, hk⟩)]
    exact Nat.zero_le _

end SkewRibbonRecognition
