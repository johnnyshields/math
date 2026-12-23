-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionTagDet

/-!
# Weight jets: a pivot-weight bound together with a derivative loss

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the coarse cofactor factors have a pivot weight at most the coarse weight,
and their compensated derivative `∂_{t_*}` loses at least `L_0 + 1` of it.  `Jet a δ` records both,
`ZDeg a p ∧ ZDeg (a - δ) (∂ p)`; it is closed under sums, products, finite products, determinants
and integer multiples (`Jet.add`, `Jet.mul`, `Jet.prod`, `Jet.det`), so the loss of a minor of the
coarse matrix is read off its entries.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset SkewGluing SkewRibbonRecognition.Comparison

section jet

variable {σ : Type*} {w : σ → ℕ}

/-- A `Λ`-element of weight at most `a` whose derivative has weight at most `a - δ`. -/
def Jet (w : ℕ+ → ℕ) (D : Derivation ℚ Lambda Lambda) (a δ : ℤ) (p : Lambda) : Prop :=
  ZDeg w a p ∧ ZDeg w (a - δ) (D p)

variable {w : ℕ+ → ℕ} {D : Derivation ℚ Lambda Lambda} {a b δ : ℤ} {p q : Lambda}

theorem Jet.zero (a δ : ℤ) : Jet w D a δ 0 := ⟨ZDeg.zero _, by rw [map_zero]; exact ZDeg.zero _⟩

theorem Jet.one (δ : ℤ) : Jet w D 0 δ 1 :=
  ⟨ZDeg.of_wdeg (by rw [← map_one (MvPolynomial.C (σ := ℕ+) (R := ℚ))]; exact WDeg.const 1),
    by rw [Derivation.map_one_eq_zero]; exact ZDeg.zero _⟩

theorem Jet.add (hp : Jet w D a δ p) (hq : Jet w D a δ q) : Jet w D a δ (p + q) :=
  ⟨hp.1.add hq.1, by rw [map_add]; exact hp.2.add hq.2⟩

theorem Jet.neg (hp : Jet w D a δ p) : Jet w D a δ (-p) :=
  ⟨hp.1.neg, by rw [map_neg]; exact hp.2.neg⟩

theorem Jet.mul (hp : Jet w D a δ p) (hq : Jet w D b δ q) : Jet w D (a + b) δ (p * q) := by
  refine ⟨hp.1.mul hq.1, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 := hp.1.mul hq.2
  have h2 := hq.1.mul hp.2
  have e1 : a + (b - δ) = a + b - δ := by ring
  have e2 : b + (a - δ) = a + b - δ := by ring
  rw [e1] at h1
  rw [e2] at h2
  exact h1.add h2

theorem Jet.mono (hp : Jet w D a δ p) {a' : ℤ} (h : a ≤ a') : Jet w D a' δ p :=
  ⟨hp.1.mono h, hp.2.mono (by omega)⟩

theorem Jet.sum {ι : Type*} (s : Finset ι) (f : ι → Lambda)
    (h : ∀ i ∈ s, Jet w D a δ (f i)) : Jet w D a δ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.zero a δ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Jet.prod {ι : Type*} (s : Finset ι) (f : ι → Lambda) (c : ι → ℤ)
    (h : ∀ i ∈ s, Jet w D (c i) δ (f i)) : Jet w D (∑ i ∈ s, c i) δ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Jet.one (w := w) (D := D) δ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Jet.intCast_mul (z : ℤ) (hp : Jet w D a δ p) : Jet w D a δ ((z : Lambda) * p) := by
  refine ⟨ZDeg.smul_int z hp.1, ?_⟩
  rw [Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul]
  exact ZDeg.smul_int z hp.2

/-- **The determinant jet.**  If entry `(a, b)` is a jet of weight `ρ a - γ b` and loss `δ`, the
determinant is a jet of weight `∑ ρ - ∑ γ` and loss `δ`. -/
theorem Jet.det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n Lambda) (ρ γ : n → ℤ)
    (hM : ∀ a b, Jet w D (ρ a - γ b) δ (M a b)) :
    Jet w D (∑ a, ρ a - ∑ b, γ b) δ M.det := by
  rw [Matrix.det_apply]
  refine Jet.sum _ _ fun τ _ => ?_
  have hp := Jet.prod (w := w) (D := D) (δ := δ) Finset.univ (fun i => M (τ i) i)
    (fun i => ρ (τ i) - γ i) fun i _ => hM (τ i) i
  have hs : ∑ i, (ρ (τ i) - γ i) = ∑ a, ρ a - ∑ b, γ b := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ ρ]
  rw [hs] at hp
  have hz : (Equiv.Perm.sign τ) • (∏ i, M (τ i) i) =
      (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : Lambda) * ∏ i, M (τ i) i := by
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hz]
  exact hp.intCast_mul _

end jet

end SkewRibbonRecognition
