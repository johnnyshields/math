-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionKernelTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionKernelTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionKernelTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionEvenW
import SkewRibbonRecognition.Completion.SourceReductionMaskDirect

/-!
# The leading form of the direct derivative of the cleared kernel

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "Only direct restoration of `t_*` can reach weight `q + d`."  For the cleared rows
`ℓ̃_x`, columns `ũ_y` and the raised matrix `K` of a bordered matrix with the potentials of
`GradedKernel`, the derivative `∂_{t_*}` of `ℓ̃_x K ũ_y` has weight at most `c₀ + πr x - πc y - λ`
(`dh_kernelNum_zdeg`).  The derivatives of the rows and columns themselves lose one more unit
(`dh_ellNum_strict`, `dh_uNum_strict`): at an odd vertex by parity, and at an even vertex because
an occurrence of the tag in an inverse is a cost-`λ` placement between two odd vertices, which
cannot join the even endpoints (`dh_adjugate_zdeg_tag`).  Hence the part of weight
`c₀ + πr x - πc y - λ` is the product of the leading forms of the row, of the derivative of `K`, and
of the column (`ztop_dh_kernelNum`): only the direct restoration of the tag in `K` survives.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

section kerneltop

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The hypotheses on a bordered matrix with a single potential `ρ` on the native vertices and
even potentials `πr`, `πc` on the ports. -/
structure GradedKernel (r v : ℤ) (k : ℕ+) (lam c0 : ℤ) (N : Matrix n n Lambda)
    (P : Matrix m n Lambda) (Q0 : Matrix n m Lambda) (Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda)
    (ρ : n → ℤ) (πr πc : m → ℤ) : Prop where
  lam_pos : 0 < lam
  lam_even : lam % 2 = 0
  c0_even : c0 % 2 = 0
  pr_even : ∀ x, πr x % 2 = 0
  pc_even : ∀ y, πc y % 2 = 0
  hN : ∀ a b, ZDeg (pivW r v) (ρ a - ρ b) (N a b)
  hP : ∀ x b, ZDeg (pivW r v) (πr x - ρ b) (P x b)
  hQ : ∀ a y, ZDeg (pivW r v) (ρ a - πc y) (Q0 a y)
  hK : ∀ a b, ZDeg (pivW r v) (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b) (Kr a b)
  eN : ∀ a b, EvenW r v (N a b)
  eP : ∀ x b, EvenW r v (P x b)
  eQ : ∀ a y, EvenW r v (Q0 a y)
  eK : ∀ a b, EvenW r v (Kr a b)
  tagN : ∀ a b, dh k (N a b) ≠ 0 → ZDeg (pivW r v) 0 (dh k (N a b)) ∧
    lam ≤ ρ a - ρ b ∧ (ρ a - ρ b = lam → ρ a % 2 = 1 ∧ ρ b % 2 = 1)
  dP : ∀ x b, ZDeg (pivW r v) (πr x - ρ b - lam) (dh k (P x b))
  dQ : ∀ a y, ZDeg (pivW r v) (ρ a - πc y - lam) (dh k (Q0 a y))
  dP' : ∀ x b, ρ b % 2 = 0 → ZDeg (pivW r v) (πr x - ρ b - lam - 1) (dh k (P x b))
  dQ' : ∀ a y, ρ a % 2 = 0 → ZDeg (pivW r v) (ρ a - πc y - lam - 1) (dh k (Q0 a y))
  dK : ∀ a b, ZDeg (pivW r v)
    (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam) (dh k (Kr a b))

variable {r v : ℤ} {k : ℕ+} {lam c0 : ℤ} {N : Matrix n n Lambda} {P : Matrix m n Lambda}
  {Q0 : Matrix n m Lambda} {Kr : Matrix (n ⊕ m) (n ⊕ m) Lambda} {ρ : n → ℤ} {πr πc : m → ℤ}

namespace GradedKernel

variable (G : GradedKernel r v k lam c0 N P Q0 Kr ρ πr πc)

include G in
theorem hbal : ∑ a, ρ a = ∑ b, ρ b := rfl

include G in
theorem dN : ∀ a b, ZDeg (pivW r v) (ρ a - ρ b - lam) (dh k (N a b)) := by
  intro a b
  by_cases h : dh k (N a b) = 0
  · rw [h]; exact ZDeg.zero _
  · obtain ⟨h0, h1, -⟩ := G.tagN a b h
    exact h0.mono (by omega)

include G in
theorem hodd : ∀ a b, (ρ a - ρ b) % 2 = 1 → ztop (pivW r v) (ρ a - ρ b) (N a b) = 0 := by
  intro a b hab
  exact ztop_eq_zero_of_zdeg_lt ((G.hN a b).of_even_odd (G.eN a b) hab) (by omega)

include G in
/-- The derivative of the determinant of the native block loses `λ + 1`. -/
theorem dh_det_strict : ZDeg (pivW r v) (-lam - 1) (dh k N.det) := by
  have := dh_det_zdeg_tag_gen (pivW r v) k N ρ ρ lam G.lam_pos G.hN G.hodd rfl G.tagN
  simpa using this

include G in
/-- The derivative of a marked adjugate entry loses `λ + 1`. -/
theorem dh_adj_strict {c i : n} (hi : ρ i % 2 = 0) (hc : ρ c % 2 = 0) :
    ZDeg (pivW r v) (ρ c - ρ i - lam - 1) (dh k ((Matrix.adjugate N) c i)) := by
  have := dh_adjugate_zdeg_tag (pivW r v) k N ρ ρ lam G.lam_pos G.hN G.hodd rfl G.tagN i c hi hc
  have e : (∑ a, ρ a - ∑ b, ρ b - ρ i + ρ c - lam - 1) = ρ c - ρ i - lam - 1 := by ring
  rwa [e] at this

include G in
/-- The derivative of every adjugate entry loses `λ`. -/
theorem dh_adj_weak (c i : n) :
    ZDeg (pivW r v) (ρ c - ρ i - lam) (dh k ((Matrix.adjugate N) c i)) := by
  have := dh_adjugate_zdeg_shift (pivW r v) k N ρ ρ lam G.hN G.dN c i
  have e : (∑ a, ρ a - ∑ b, ρ b - ρ i + ρ c - lam) = ρ c - ρ i - lam := by ring
  rwa [e] at this

include G in
theorem hd0 : ZDeg (pivW r v) 0 N.det := by
  simpa using ZDeg.det (w := pivW r v) N ρ ρ G.hN

include G in
theorem hdd : ZDeg (pivW r v) (-lam) (dh k N.det) :=
  G.dh_det_strict.mono (by omega)

include G in
/-- **The derivative of a cleared row loses `λ + 1`.** -/
theorem dh_ellNum_strict (x : m) (a : n ⊕ m) :
    ZDeg (pivW r v) (πr x - Sum.elim ρ πr a - lam - 1) (dh k (ellNum N P N.det x a)) := by
  have weak := dh_ellNum_zdeg (pivW r v) k N P N.det ρ ρ πr lam G.hN rfl G.hP G.hd0 G.dN G.dP
    G.hdd x a
  have hev : EvenW r v (dh k (ellNum N P N.det x a)) := by
    refine EvenW.dh' k ?_
    rcases a with i | x'
    · simp only [ellNum, Sum.elim_inl]
      refine EvenW.neg (EvenW.sum _ _ fun c _ => (G.eP x c).mul ?_)
      exact EvenW.adjugate N G.eN c i
    · simp only [ellNum, Sum.elim_inr]
      split_ifs
      · exact EvenW.det N G.eN
      · exact EvenW.zero
  have hpx := G.pr_even x
  have hl := G.lam_even
  rcases a with i | x'
  · by_cases hi : ρ i % 2 = 0
    · simp only [ellNum, Sum.elim_inl]
      rw [map_neg, map_sum]
      refine ZDeg.neg (ZDeg.sum _ _ fun c _ => ?_)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      refine ZDeg.add ?_ ?_
      · by_cases hc : ρ c % 2 = 0
        · have := (G.hP x c).mul (G.dh_adj_strict hi hc)
          refine this.mono (by omega)
        · have h1 := (G.hP x c).of_even_odd (G.eP x c) (by omega)
          have := h1.mul (G.dh_adj_weak c i)
          refine this.mono (by omega)
      · have hadj := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl c i
        by_cases hc : ρ c % 2 = 0
        · have := hadj.mul (G.dP' x c hc)
          refine this.mono (by omega)
        · have h1 := (G.dP x c).of_even_odd (EvenW.dh' k (G.eP x c)) (by omega)
          have := hadj.mul h1
          refine this.mono (by omega)
    · have := weak.of_even_odd hev (by simp at weak ⊢; omega)
      exact this.mono (by omega)
  · simp only [ellNum, Sum.elim_inr]
    by_cases h : x' = x
    · subst h
      simp only [if_true]
      refine G.dh_det_strict.mono (by omega)
    · simp only [if_neg h, map_zero]; exact ZDeg.zero _

include G in
/-- **The derivative of a cleared column loses `λ + 1`.** -/
theorem dh_uNum_strict (y : m) (b : n ⊕ m) :
    ZDeg (pivW r v) (Sum.elim ρ πc b - πc y - lam - 1) (dh k (uNum N Q0 N.det y b)) := by
  have weak := dh_uNum_zdeg (pivW r v) k N Q0 N.det ρ ρ πc lam G.hN rfl G.hQ G.hd0 G.dN G.dQ
    G.hdd y b
  have hev : EvenW r v (dh k (uNum N Q0 N.det y b)) := by
    refine EvenW.dh' k ?_
    rcases b with j | y'
    · simp only [uNum, Sum.elim_inl]
      refine EvenW.neg (EvenW.sum _ _ fun i _ => ?_)
      exact (EvenW.adjugate N G.eN j i).mul (G.eQ i y)
    · simp only [uNum, Sum.elim_inr]
      split_ifs
      · exact EvenW.det N G.eN
      · exact EvenW.zero
  have hpy := G.pc_even y
  have hl := G.lam_even
  rcases b with j | y'
  · by_cases hj : ρ j % 2 = 0
    · simp only [uNum, Sum.elim_inl]
      rw [map_neg, map_sum]
      refine ZDeg.neg (ZDeg.sum _ _ fun i _ => ?_)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      refine ZDeg.add ?_ ?_
      · have hadj := ZDeg.inv_entry (w := pivW r v) N ρ ρ G.hN rfl j i
        by_cases hi : ρ i % 2 = 0
        · have := hadj.mul (G.dQ' i y hi)
          refine this.mono (by omega)
        · have h1 := (G.dQ i y).of_even_odd (EvenW.dh' k (G.eQ i y)) (by omega)
          have := hadj.mul h1
          refine this.mono (by omega)
      · by_cases hi : ρ i % 2 = 0
        · have := (G.hQ i y).mul (G.dh_adj_strict hi hj)
          refine this.mono (by omega)
        · have h1 := (G.hQ i y).of_even_odd (G.eQ i y) (by omega)
          have := h1.mul (G.dh_adj_weak j i)
          refine this.mono (by omega)
    · have := weak.of_even_odd hev (by simp at weak ⊢; omega)
      exact this.mono (by omega)
  · simp only [uNum, Sum.elim_inr]
    by_cases h : y' = y
    · subst h
      simp only [if_true]
      refine G.dh_det_strict.mono (by omega)
    · simp only [if_neg h, map_zero]; exact ZDeg.zero _

include G in
/-- **Only the direct restoration of the tag survives.**  The part of weight
`c₀ + πr x - πc y - λ` of `∂_{t_*}(ℓ̃_x K ũ_y)` is the sum over the pairs of vertices of the product
of the leading forms of the row, of `∂_{t_*} K`, and of the column. -/
theorem ztop_dh_kernelNum (x y : m) :
    ztop (pivW r v) (c0 + πr x - πc y - lam) (dh k (kernelNum N Q0 P N.det Kr x y)) =
      ∑ a, ∑ b, ztop (pivW r v) (πr x - Sum.elim ρ πr a) (ellNum N P N.det x a) *
        ztop (pivW r v) (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam) (dh k (Kr a b)) *
        ztop (pivW r v) (Sum.elim ρ πc b - πc y) (uNum N Q0 N.det y b) := by
  unfold kernelNum
  rw [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, ztop_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hl := ellNum_zdeg N P N.det ρ ρ πr G.hN rfl G.hP G.hd0 x a
  have hu := uNum_zdeg N Q0 N.det ρ ρ πc G.hN rfl G.hQ G.hd0 y b
  have hdl := G.dh_ellNum_strict x a
  have hdu := G.dh_uNum_strict y b
  have key : dh k (ellNum N P N.det x a * Kr a b * uNum N Q0 N.det y b) =
      ellNum N P N.det x a * Kr a b * dh k (uNum N Q0 N.det y b) +
      ellNum N P N.det x a * dh k (Kr a b) * uNum N Q0 N.det y b +
      dh k (ellNum N P N.det x a) * Kr a b * uNum N Q0 N.det y b := by
    rw [Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [key, ztop_add, ztop_add]
  have z1 : ztop (pivW r v) (c0 + πr x - πc y - lam)
      (ellNum N P N.det x a * Kr a b * dh k (uNum N Q0 N.det y b)) = 0 := by
    refine ztop_eq_zero_of_zdeg_lt ((hl.mul (G.hK a b)).mul hdu) ?_
    omega
  have z3 : ztop (pivW r v) (c0 + πr x - πc y - lam)
      (dh k (ellNum N P N.det x a) * Kr a b * uNum N Q0 N.det y b) = 0 := by
    refine ztop_eq_zero_of_zdeg_lt ((hdl.mul (G.hK a b)).mul hu) ?_
    omega
  rw [z1, z3, zero_add, add_zero]
  have e : c0 + πr x - πc y - lam = (πr x - Sum.elim ρ πr a) +
      (c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam) + (Sum.elim ρ πc b - πc y) := by ring
  rw [e, ztop_mul (hl.mul (G.dK a b)) hu, ztop_mul hl (G.dK a b)]

end GradedKernel

end kerneltop

end SkewRibbonRecognition
