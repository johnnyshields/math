-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskBudget.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskAdj
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels

/-!
# The kernel budget

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Finite triangular inverse paths, equivalently complete Cramer allocations, bound a left
path ending at potential `p` by `x - p`, and a right path beginning at `p'` by `p' - y`.  A restored
entry has available cost `M + p - p'`.  Thus the total kernel budget is `M + q`."

Over a polynomial ring with pivot weights, let the native block `N` have entries of weight at most
`ρ a - γ b` with balanced potentials, let the port rows `P` have weight at most `πr x - γ b`, the
port columns `Q₀` weight at most `ρ a - πc y`, and let `K` have weight at most
`c₀ + ρ' a - γ' b` with `ρ' = (ρ, πr)`, `γ' = (γ, πc)`.  The cleared numerators
`ℓ̃_x = (-P adj N, d e_x)` and `ũ_y = (-adj N Q₀; d e_y)` have weights at most `πr x - ρ' a` and
`γ' b - πc y` (`ellNum_zdeg`, `uNum_zdeg`), and `ℓ̃_x K ũ_y` has weight at most
`c₀ + πr x - πc y` (`kernelNum_zdeg`): the budget `M + q` in doubled units, `c₀ = 2 M`,
`πr x = 2 x`, `πc y = 2 y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix

section budget

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The cleared row `ℓ̃_x = (-P adj N, d e_x)`. -/
noncomputable def ellNum (N : Matrix n n (MvPolynomial σ K)) (P : Matrix m n (MvPolynomial σ K))
    (d : MvPolynomial σ K) (x : m) : n ⊕ m → MvPolynomial σ K :=
  Sum.elim (fun i => -∑ c, P x c * (Matrix.adjugate N) c i) (fun x' => if x' = x then d else 0)

/-- The cleared column `ũ_y = (-adj N Q₀; d e_y)`. -/
noncomputable def uNum (N : Matrix n n (MvPolynomial σ K)) (Q0 : Matrix n m (MvPolynomial σ K))
    (d : MvPolynomial σ K) (y : m) : n ⊕ m → MvPolynomial σ K :=
  Sum.elim (fun j => -∑ i, (Matrix.adjugate N) j i * Q0 i y) (fun y' => if y' = y then d else 0)

/-- The cleared kernel entry `ℓ̃_x K ũ_y`. -/
noncomputable def kernelNum (N : Matrix n n (MvPolynomial σ K)) (Q0 : Matrix n m (MvPolynomial σ K))
    (P : Matrix m n (MvPolynomial σ K)) (d : MvPolynomial σ K)
    (Kr : Matrix (n ⊕ m) (n ⊕ m) (MvPolynomial σ K)) (x y : m) : MvPolynomial σ K :=
  ∑ a, ∑ b, ellNum N P d x a * Kr a b * uNum N Q0 d y b

variable (N : Matrix n n (MvPolynomial σ K)) (Q0 : Matrix n m (MvPolynomial σ K))
  (P : Matrix m n (MvPolynomial σ K)) (d : MvPolynomial σ K) (ρ γ : n → ℤ) (πr πc : m → ℤ)
  (hN : ∀ a b, ZDeg w (ρ a - γ b) (N a b)) (hbal : ∑ a, ρ a = ∑ b, γ b)
  (hP : ∀ x b, ZDeg w (πr x - γ b) (P x b)) (hQ : ∀ a y, ZDeg w (ρ a - πc y) (Q0 a y))
  (hd : ZDeg w 0 d)

include hN hbal hP hd in
theorem ellNum_zdeg (x : m) :
    ∀ a, ZDeg w (πr x - Sum.elim ρ πr a) (ellNum N P d x a) := by
  intro a
  rcases a with i | x'
  · simp only [ellNum, Sum.elim_inl]
    refine ZDeg.neg (ZDeg.sum _ _ fun c _ => ?_)
    have := (hP x c).mul (ZDeg.inv_entry N ρ γ hN hbal c i)
    have e : πr x - γ c + (γ c - ρ i) = πr x - ρ i := by ring
    rw [e] at this
    exact this
  · simp only [ellNum, Sum.elim_inr]
    by_cases h : x' = x
    · subst h; simp only [if_true, sub_self]; exact hd
    · simp only [if_neg h]; exact ZDeg.zero _

include hN hbal hQ hd in
theorem uNum_zdeg (y : m) :
    ∀ b, ZDeg w (Sum.elim γ πc b - πc y) (uNum N Q0 d y b) := by
  intro b
  rcases b with j | y'
  · simp only [uNum, Sum.elim_inl]
    refine ZDeg.neg (ZDeg.sum _ _ fun i _ => ?_)
    have := (ZDeg.inv_entry N ρ γ hN hbal j i).mul (hQ i y)
    have e : γ j - ρ i + (ρ i - πc y) = γ j - πc y := by ring
    rw [e] at this
    exact this
  · simp only [uNum, Sum.elim_inr]
    by_cases h : y' = y
    · subst h; simp only [if_true, sub_self]; exact hd
    · simp only [if_neg h]; exact ZDeg.zero _

variable (Kr : Matrix (n ⊕ m) (n ⊕ m) (MvPolynomial σ K)) (c0 : ℤ)
  (hK : ∀ a b, ZDeg w (c0 + Sum.elim ρ πr a - Sum.elim γ πc b) (Kr a b))

include hN hbal hP hQ hd hK in
/-- **The kernel budget**: `ℓ̃_x K ũ_y` has weight at most `c₀ + πr x - πc y`. -/
theorem kernelNum_zdeg (x y : m) :
    ZDeg w (c0 + πr x - πc y) (kernelNum N Q0 P d Kr x y) := by
  unfold kernelNum
  refine ZDeg.sum _ _ fun a _ => ZDeg.sum _ _ fun b _ => ?_
  have h1 := ((ellNum_zdeg N P d ρ γ πr hN hbal hP hd x a).mul (hK a b)).mul
    (uNum_zdeg N Q0 d ρ γ πc hN hbal hQ hd y b)
  have e : πr x - Sum.elim ρ πr a + (c0 + Sum.elim ρ πr a - Sum.elim γ πc b) +
      (Sum.elim γ πc b - πc y) = c0 + πr x - πc y := by ring
  rw [e] at h1
  exact h1

end budget

end SkewRibbonRecognition
