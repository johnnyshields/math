import NewtonBoundary.Symbol
import Shields.Analysis.Complex.PickRigidity

/-!
# The active rank-one switching set

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «M\"obius collapse and the
point-to-band opening» (`sec:mobius-opening`), the last clause of
`lem:mobius-quadratic-packet`: the active rank-one switching set is exactly `[p_-, p_+]`.

The paper proves it from `lem:pick-rigidity`, `lem:circular-rigidity` and `lem:radial-rank`
together with continuity of the ordered zero moduli, and `QuadraticPacket` carries the closing
deduction `eq_Ioo_of_frontier_subset_pair` — a nonempty set open in `(0,1)`, avoiding a
neighborhood of each endpoint and with relative boundary inside `{p_-, p_+}`, is `(p_-, p_+)`.
This module is the step between: it derives the pencil facts the deduction consumes from the
two rigidity statements, which are now available as
`Shields.pick_rigidity` and `Shields.circular_rigidity`.

Proved here, for an arbitrary pair of entire symbols `A`, `C` normalized by `A(0) = C(0) = 1`
and sharing no zero, with the two rigidity statements as hypotheses on the pair:

* `im_eq_zero_of_multiple_root` — **a multiple zero of `H_p` is real.**  At a zero
  `H_p = (1-p)C + pA` has `C·H_p' = p(A'C - AC')`, so a multiple zero makes the Wronskian
  vanish, and the Pick rigidity makes it real.  The rigidity is taken in the restricted form
  the paper states, `A(τ) ≠ 0` included — the form that drops it is false for a general
  numerator with real Taylor coefficients, `(t² + 1)²` having a double zero at `i`.  The
  restriction costs nothing: no level root is `0` (`H_p(0) = 1`), none is a pole (`A` and `C`
  share no zero), and none is a zero of `f` once `p ≠ 1`, which is `numer_ne_zero_of_root`.
* `eq_or_conj_of_norm_eq`, `conj_pair_of_norm_eq` — **two distinct zeros of `H_p` of equal
  modulus are a nonreal conjugate pair.**  Both carry the level value `1 - 1/p`, which is
  neither `0` nor `∞`, so the circular rigidity applies to them; and a real member would force
  the two to coincide.
* `eq_of_common_root` — **a level root determines its parameter.**  Two parameters sharing a
  root satisfy `(p₁ - p₂)(A(τ) - C(τ)) = 0`, and `A(τ) = C(τ)` would force `A(τ) = 0`.
* `MinTie`, `MinDouble` — the two ways the two modulus-smallest zeros can tie: a nonreal
  conjugate pair, or a real double zero.  `conj_pair_of_minTie` and `real_of_minDouble` say
  which is which, the second placing the double zero at a nonzero real critical point of
  `f = A/C`.
* `minTie_eq_Ioo`, `switchingSet_eq_Icc` — **the identification.**  With the conjugate-pair set
  open in `(0,1)`, avoiding a neighborhood of each endpoint, and its relative boundary carrying
  a minimal double zero, that set is `(p_-, p_+)` and the switching set is `[p_-, p_+]`.
* `numerA_denomC_hyp` — the hypotheses on the pair, discharged for the symbol
  `A(t) = e^{-γt}∏(1-α_i t)`, `C(t) = ∏(1+β_j t)` of `eq:fAC` with finitely many parameters:
  `Shields.pick_rigidity` and `Shields.circular_rigidity` supply the two rigidity clauses and
  `Shields.levelFn_ne_zero_of_denomC_eq_zero` the coprimality.  For that symbol the Pick
  rigidity holds without `A(t) ≠ 0`, `A`'s roots `1/αᵢ` being real, so the clause is produced
  by discarding a hypothesis rather than by supplying one.

**Scope.**  Of the four inputs of the paper's argument, `hopen` is **discharged** in
`SwitchingContinuity` — `isOpen_minTie`, and `switchingSet_eq_Icc_of_conj` is this module's
conclusion with that hypothesis removed.  Two remain hypotheses of `switchingSet_eq_Icc`.
`hbd` is the other half of the continuity of the zero moduli of `H_p` in `p`, the one that
runs at a *frontier* parameter where the tying pair collapses onto the real axis: the tracked
zeros are no longer simple there, so `Shields.eventually_existsUnique_zero_of_simple_zero` does
not apply and a genuine two-into-one count is needed.  `hcrit` is `lem:radial-rank` — that a
real double zero lies in the first positive zero gap or the first negative pole gap — combined
with the at-most-one-critical-point-per-gap half of `lem:pick-rigidity`; `real_of_minDouble`
reduces it to a statement about the *critical points* of `f` rather than about parameters, since
`eq_of_common_root` makes the parameter a function of the root.

Sorry-free.
-/

namespace NewtonBoundary

open Set

namespace SwitchingSet

variable {A C : ℂ → ℂ}

/-! ### Level roots -/

/-- No level root sits at the origin: `H_p(0) = 1`. -/
theorem ne_zero_of_root (hA0 : A 0 = 1) (hC0 : C 0 = 1) {p τ : ℂ}
    (hτ : pencilFun A C p τ = 0) : τ ≠ 0 := by
  rintro rfl
  exact one_ne_zero ((pencilFun_zero hA0 hC0 p).symm.trans hτ)

/-- A level root is not a pole: `A` and `C` share no zero. -/
theorem denom_ne_zero_of_root (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0) {p τ : ℂ} (hp : p ≠ 0)
    (hτ : pencilFun A C p τ = 0) : C τ ≠ 0 := by
  intro h
  have h' : (1 - p) * C τ + p * A τ = 0 := hτ
  rw [h, mul_zero, zero_add] at h'
  exact hcop τ h ((mul_eq_zero.mp h').resolve_left hp)

/-- A level root is not a zero of `f`: its level `1 - 1/p` is nonzero for `p ≠ 1`. -/
theorem numer_ne_zero_of_root (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0) {p τ : ℂ} (hp1 : p ≠ 1)
    (hτ : pencilFun A C p τ = 0) : A τ ≠ 0 := by
  intro h
  have h' : (1 - p) * C τ + p * A τ = 0 := hτ
  rw [h, mul_zero, add_zero] at h'
  rcases mul_eq_zero.mp h' with h'' | h''
  · exact hp1 (by linear_combination -h'')
  · exact hcop τ h'' h

/-- Every level root carries the level value `f(τ) = 1 - 1/p`, cross-multiplied so that no
quotient appears. -/
theorem level_eq {p τ : ℂ} (hτ : pencilFun A C p τ = 0) : p * A τ = (p - 1) * C τ := by
  have h : (1 - p) * C τ + p * A τ = 0 := hτ
  linear_combination h

/-- **A level root determines its parameter.**  Two parameters with a common root satisfy
`(p₁ - p₂)(A(τ) - C(τ)) = 0`, and `A(τ) = C(τ)` would force `A(τ) = 0`, which `p ≠ 1`
excludes. -/
theorem eq_of_common_root (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0) {p₁ p₂ τ : ℂ} (hp1 : p₁ ≠ 1)
    (h₁ : pencilFun A C p₁ τ = 0) (h₂ : pencilFun A C p₂ τ = 0) : p₁ = p₂ := by
  have hA : A τ ≠ 0 := numer_ne_zero_of_root hcop hp1 h₁
  have hdiff : (p₁ - p₂) * (A τ - C τ) = 0 := by
    linear_combination level_eq h₁ - level_eq h₂
  rcases mul_eq_zero.mp hdiff with h | h
  · linear_combination h
  · exact absurd (by linear_combination level_eq h₁ - (p₁ - 1) * h : A τ = 0) hA

/-! ### A multiple level root is real -/

theorem deriv_pencilFun (hA : Differentiable ℂ A) (hC : Differentiable ℂ C) (p τ : ℂ) :
    deriv (pencilFun A C p) τ = (1 - p) * deriv C τ + p * deriv A τ :=
  (((hC τ).hasDerivAt.const_mul (1 - p)).add ((hA τ).hasDerivAt.const_mul p)).deriv

/-- At a level root the pencil derivative is `p·f'(τ)·C(τ)`: a multiple root of `H_p` is a
critical point of `f`. -/
theorem C_mul_deriv_pencilFun (hA : Differentiable ℂ A) (hC : Differentiable ℂ C) {p τ : ℂ}
    (hτ : pencilFun A C p τ = 0) :
    C τ * deriv (pencilFun A C p) τ = p * (deriv A τ * C τ - A τ * deriv C τ) := by
  have h : (1 - p) * C τ + p * A τ = 0 := hτ
  rw [deriv_pencilFun hA hC]
  linear_combination (deriv C τ) * h

/-- **A multiple zero of `H_p` is real.**  It makes the Wronskian `A'C - AC'` vanish at a
point that is neither the origin, nor a pole, nor a zero of `f`, which is exactly what the
Pick rigidity asks for. -/
theorem im_eq_zero_of_multiple_root (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    {p : ℂ} (hp : p ≠ 0) (hp1 : p ≠ 1) {τ : ℂ} (hτ : pencilFun A C p τ = 0)
    (hd : deriv (pencilFun A C p) τ = 0) : τ.im = 0 := by
  have hCτ := denom_ne_zero_of_root hcop hp hτ
  have hw : deriv A τ * C τ - A τ * deriv C τ = 0 := by
    have h := C_mul_deriv_pencilFun hA hC hτ
    rw [hd, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hp
  exact hpick τ (ne_zero_of_root hA0 hC0 hτ) hCτ (numer_ne_zero_of_root hcop hp1 hτ) hw

/-! ### Two level roots of equal modulus -/

/-- Two level roots of equal modulus are equal or conjugate.  Both carry the level `1 - 1/p`,
which is neither `0` nor `∞`, so the circular rigidity applies. -/
theorem eq_or_conj_of_norm_eq (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hcirc : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
      ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = (starRingEnd ℂ) t)
    {p : ℂ} (hp : p ≠ 0) (hp1 : p ≠ 1) {τ₁ τ₂ : ℂ}
    (h₁ : pencilFun A C p τ₁ = 0) (h₂ : pencilFun A C p τ₂ = 0) (hnorm : ‖τ₁‖ = ‖τ₂‖) :
    τ₁ = τ₂ ∨ τ₁ = (starRingEnd ℂ) τ₂ := by
  have hC₁ := denom_ne_zero_of_root hcop hp h₁
  have hC₂ := denom_ne_zero_of_root hcop hp h₂
  have hA₁ := numer_ne_zero_of_root hcop hp1 h₁
  have hcross : A τ₁ * C τ₂ = A τ₂ * C τ₁ :=
    mul_left_cancel₀ hp (by linear_combination (C τ₂) * level_eq h₁ - (C τ₁) * level_eq h₂)
  exact hcirc τ₁ τ₂ hnorm hC₁ hC₂ hA₁ (congrArg norm hcross)

/-- **Two distinct level roots of equal modulus are a nonreal conjugate pair.**  A real member
would make the conjugation an equality. -/
theorem conj_pair_of_norm_eq (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hcirc : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
      ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = (starRingEnd ℂ) t)
    {p : ℂ} (hp : p ≠ 0) (hp1 : p ≠ 1) {τ₁ τ₂ : ℂ}
    (h₁ : pencilFun A C p τ₁ = 0) (h₂ : pencilFun A C p τ₂ = 0) (hne : τ₁ ≠ τ₂)
    (hnorm : ‖τ₁‖ = ‖τ₂‖) :
    τ₁ = (starRingEnd ℂ) τ₂ ∧ τ₁.im ≠ 0 ∧ τ₂.im ≠ 0 := by
  have hconj := (eq_or_conj_of_norm_eq hcop hcirc hp hp1 h₁ h₂ hnorm).resolve_left hne
  have h₂im : τ₂.im ≠ 0 := by
    intro h
    exact hne (hconj.trans (Complex.conj_eq_iff_im.mpr h))
  refine ⟨hconj, ?_, h₂im⟩
  rw [hconj, Complex.conj_im]
  exact neg_ne_zero.mpr h₂im

/-! ### The two ways the modulus-smallest pair ties -/

/-- The two modulus-smallest zeros of `H_p` are distinct and tie: a nonreal conjugate pair,
by `conj_pair_of_minTie`. -/
def MinTie (A C : ℂ → ℂ) (p : ℝ) : Prop :=
  ∃ τ₁ τ₂ : ℂ, pencilFun A C (p : ℂ) τ₁ = 0 ∧ pencilFun A C (p : ℂ) τ₂ = 0 ∧ τ₁ ≠ τ₂ ∧
    ‖τ₁‖ = ‖τ₂‖ ∧ ∀ σ : ℂ, pencilFun A C (p : ℂ) σ = 0 → σ ≠ τ₁ → σ ≠ τ₂ → ‖τ₁‖ < ‖σ‖

/-- The modulus-smallest zero of `H_p` is a double zero, the coincident case of a tie. -/
def MinDouble (A C : ℂ → ℂ) (p : ℝ) : Prop :=
  ∃ τ : ℂ, pencilFun A C (p : ℂ) τ = 0 ∧ deriv (pencilFun A C (p : ℂ)) τ = 0 ∧
    ∀ σ : ℂ, pencilFun A C (p : ℂ) σ = 0 → σ ≠ τ → ‖τ‖ < ‖σ‖

/-- At a `MinTie` parameter in `(0,1)` the tying pair is nonreal and conjugate. -/
theorem conj_pair_of_minTie (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hcirc : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
      ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = (starRingEnd ℂ) t)
    {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (h : MinTie A C p) :
    ∃ τ : ℂ, τ.im ≠ 0 ∧ pencilFun A C (p : ℂ) τ = 0 ∧
      pencilFun A C (p : ℂ) ((starRingEnd ℂ) τ) = 0 := by
  obtain ⟨τ₁, τ₂, h₁, h₂, hne, hnorm, -⟩ := h
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hp1C : (p : ℂ) ≠ 1 := fun hc => hp1 (by exact_mod_cast hc)
  obtain ⟨hconj, him, -⟩ := conj_pair_of_norm_eq hcop hcirc hpC hp1C h₁ h₂ hne hnorm
  exact ⟨τ₁, him, h₁, by rw [hconj]; simpa using h₂⟩

/-- **At a `MinDouble` parameter the double zero is a nonzero real critical point of `f`.**
The parameter is then determined by it, `eq_of_common_root`, which is what turns a statement
about the critical points of `f` into one about parameters. -/
theorem real_of_minDouble (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) (h : MinDouble A C p) :
    ∃ τ : ℝ, (τ : ℂ) ≠ 0 ∧ C (τ : ℂ) ≠ 0 ∧
      deriv A (τ : ℂ) * C (τ : ℂ) - A (τ : ℂ) * deriv C (τ : ℂ) = 0 ∧
      pencilFun A C (p : ℂ) (τ : ℂ) = 0 := by
  obtain ⟨τ, hτ, hd, -⟩ := h
  have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hp1C : (p : ℂ) ≠ 1 := fun hc => hp1 (by exact_mod_cast hc)
  have hCτ := denom_ne_zero_of_root hcop hpC hτ
  have hAτ := numer_ne_zero_of_root hcop hp1C hτ
  have hw : deriv A τ * C τ - A τ * deriv C τ = 0 := by
    have h' := C_mul_deriv_pencilFun hA hC hτ
    rw [hd, mul_zero] at h'
    exact (mul_eq_zero.mp h'.symm).resolve_left hpC
  have him : τ.im = 0 := hpick τ (ne_zero_of_root hA0 hC0 hτ) hCτ hAτ hw
  refine ⟨τ.re, ?_, ?_, ?_, ?_⟩ <;>
    rw [show ((τ.re : ℝ) : ℂ) = τ from Complex.ext rfl (by simp [him])]
  · exact ne_zero_of_root hA0 hC0 hτ
  · exact hCτ
  · exact hw
  · exact hτ

/-! ### The identification -/

/-- **The conjugate-pair set is the open interval its endpoints bound.**  With the set open in
`(0,1)`, avoiding a neighborhood of each endpoint of `(0,1)`, and with every relative boundary
point carrying a minimal double zero placed at `p_-` or `p_+`, it is exactly `(p_-, p_+)`. -/
theorem minTie_eq_Ioo {pm pp ε : ℝ} (hpmpp : pm < pp)
    (hopen : IsOpen {p : ℝ | MinTie A C p}) (hsub : {p : ℝ | MinTie A C p} ⊆ Ioo 0 1)
    (hne : {p : ℝ | MinTie A C p}.Nonempty) (hε : 0 < ε)
    (hlow : ∀ y ∈ Ioo (0 : ℝ) ε, ¬ MinTie A C y)
    (hhigh : ∀ y ∈ Ioo (1 - ε) (1 : ℝ), ¬ MinTie A C y)
    (hbd : ∀ y ∈ frontier {p : ℝ | MinTie A C p}, y ∈ Ioo (0 : ℝ) 1 → MinDouble A C y)
    (hcrit : ∀ y ∈ Ioo (0 : ℝ) 1, MinDouble A C y → y = pm ∨ y = pp) :
    {p : ℝ | MinTie A C p} = Ioo pm pp :=
  eq_Ioo_of_frontier_subset_pair hpmpp hopen hsub hne hε hlow hhigh
    fun y hy hy01 => hcrit y hy01 (hbd y hy hy01)

/-- **The active switching set is `[p_-, p_+]`.**  The parameters of `(0,1)` at which the two
modulus-smallest zeros of `H_p` tie — as a nonreal conjugate pair or as a real double zero —
are exactly the closed interval bounded by the two double-zero parameters. -/
theorem switchingSet_eq_Icc {pm pp ε : ℝ} (hpmpp : pm < pp)
    (hopen : IsOpen {p : ℝ | MinTie A C p}) (hsub : {p : ℝ | MinTie A C p} ⊆ Ioo 0 1)
    (hne : {p : ℝ | MinTie A C p}.Nonempty) (hε : 0 < ε)
    (hlow : ∀ y ∈ Ioo (0 : ℝ) ε, ¬ MinTie A C y)
    (hhigh : ∀ y ∈ Ioo (1 - ε) (1 : ℝ), ¬ MinTie A C y)
    (hbd : ∀ y ∈ frontier {p : ℝ | MinTie A C p}, y ∈ Ioo (0 : ℝ) 1 → MinDouble A C y)
    (hcrit : ∀ y ∈ Ioo (0 : ℝ) 1, MinDouble A C y → y = pm ∨ y = pp)
    (hpm : MinDouble A C pm) (hpp : MinDouble A C pp)
    (hpm01 : pm ∈ Ioo (0 : ℝ) 1) (hpp01 : pp ∈ Ioo (0 : ℝ) 1) :
    {p : ℝ | p ∈ Ioo (0 : ℝ) 1 ∧ (MinTie A C p ∨ MinDouble A C p)} = Icc pm pp := by
  have hIoo :=
    minTie_eq_Ioo hpmpp hopen hsub hne hε hlow hhigh hbd hcrit (A := A) (C := C)
  refine Set.Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
  · rcases hy.2 with h | h
    · exact Ioo_subset_Icc_self (hIoo ▸ h)
    · rcases hcrit y hy.1 h with rfl | rfl
      · exact ⟨le_rfl, hpmpp.le⟩
      · exact ⟨hpmpp.le, le_rfl⟩
  · rcases eq_or_lt_of_le hy.1 with rfl | hlt
    · exact ⟨hpm01, Or.inr hpm⟩
    rcases eq_or_lt_of_le hy.2 with rfl | hgt
    · exact ⟨hpp01, Or.inr hpp⟩
    have hmem : y ∈ {p : ℝ | MinTie A C p} := hIoo ▸ ⟨hlt, hgt⟩
    exact ⟨hsub hmem, Or.inl hmem⟩

/-- **The boundary condition, reduced to a statement about the critical points of `f`.**  A
`MinDouble` parameter carries a nonzero real critical point of `f`, and `eq_of_common_root`
makes the parameter a function of that root; so knowing that `f` has no critical points off its
poles beyond `τ_-` and `τ_+` places every `MinDouble` parameter at `p_-` or `p_+`.  This is the
shape in which `lem:radial-rank` and the uniqueness half of `lem:pick-rigidity` enter. -/
theorem eq_or_eq_of_minDouble (hA : Differentiable ℂ A) (hC : Differentiable ℂ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1) (hcop : ∀ z : ℂ, C z = 0 → A z ≠ 0)
    (hpick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
      deriv A t * C t - A t * deriv C t = 0 → t.im = 0)
    {pm pp : ℝ} {τm τp : ℂ} (hτm : pencilFun A C (pm : ℂ) τm = 0)
    (hτp : pencilFun A C (pp : ℂ) τp = 0)
    (htwo : ∀ τ : ℂ, τ ≠ 0 → C τ ≠ 0 →
      deriv A τ * C τ - A τ * deriv C τ = 0 → τ = τm ∨ τ = τp) :
    ∀ y ∈ Ioo (0 : ℝ) 1, MinDouble A C y → y = pm ∨ y = pp := by
  intro y hy hdb
  obtain ⟨τ, hτ0, hCτ, hw, hroot⟩ :=
    real_of_minDouble hA hC hA0 hC0 hcop hpick hy.1.ne' hy.2.ne hdb
  have hy1 : (y : ℂ) ≠ 1 := fun hc => absurd (by exact_mod_cast hc : y = (1 : ℝ)) hy.2.ne
  rcases htwo (τ : ℂ) hτ0 hCτ hw with rfl | rfl
  · exact Or.inl (by exact_mod_cast eq_of_common_root hcop hy1 hroot hτm)
  · exact Or.inr (by exact_mod_cast eq_of_common_root hcop hy1 hroot hτp)

/-! ### The hypotheses, discharged for the finite-parameter symbol -/

/-- **The hypotheses on the pair `(A, C)` hold for the symbol of `eq:fAC`** with finitely many
parameters, `A(t) = e^{-γt}∏_{i<a}(1-α_i t)` and `C(t) = ∏_{j<b}(1+β_j t)`: the normalization,
the coprimality, the Pick rigidity and the circular rigidity.  Nothing here is new — the two
rigidity clauses are `Shields.pick_rigidity` and `Shields.circular_rigidity`, and the
coprimality is `Shields.levelFn_ne_zero_of_denomC_eq_zero` at level `0`. -/
theorem numerA_denomC_hyp {a b : ℕ} {γ : ℝ} {α : Fin a → ℝ} {β : Fin b → ℝ} (hγ : 0 ≤ γ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j) (hnd : 0 < γ ∨ a ≠ 0 ∨ b ≠ 0) :
    Shields.numerA γ α 0 = 1 ∧ Shields.denomC β 0 = 1 ∧
      (∀ z : ℂ, Shields.denomC β z = 0 → Shields.numerA γ α z ≠ 0) ∧
      (∀ t : ℂ, t ≠ 0 → Shields.denomC β t ≠ 0 → Shields.numerA γ α t ≠ 0 →
        deriv (Shields.numerA γ α) t * Shields.denomC β t
          - Shields.numerA γ α t * deriv (Shields.denomC β) t = 0 → t.im = 0) ∧
      (∀ w t : ℂ, ‖w‖ = ‖t‖ → Shields.denomC β w ≠ 0 → Shields.denomC β t ≠ 0 →
        Shields.numerA γ α w ≠ 0 →
        ‖Shields.numerA γ α w * Shields.denomC β t‖
          = ‖Shields.numerA γ α t * Shields.denomC β w‖ →
        w = t ∨ w = (starRingEnd ℂ) t) := by
  refine ⟨by simp [Shields.numerA], by simp [Shields.denomC], fun z hz => ?_,
    fun t ht hCt _ hw => Shields.pick_rigidity hγ hα hβ hnd t ht hCt hw,
    Shields.circular_rigidity hγ hα hβ hnd⟩
  have h := Shields.levelFn_ne_zero_of_denomC_eq_zero (γ := γ) (c := 0) hα hβ hz
  simpa [Shields.levelFn] using h


/-! ### Non-vacuity

`MinDouble` carries a minimality clause quantified over the other level roots, so it is worth
exhibiting a symbol and a parameter that satisfy it.  Take `γ = 0`, `α = (1, 1/4)` and no
denominator parameters, so that `f = A = (1-t)(1-t/4)`; at `p = 16/25` the pencil is
`(4/25)(t - 5/2)²`, whose only zero is the double zero at `5/2`.  The pair `(A, C)` satisfies
every hypothesis of `numerA_denomC_hyp`, the parameters being positive and the family
nonempty. -/

section NonVacuity

/-- The numerator `A(t) = (1-t)(1-t/4)` of the witness. -/
private noncomputable def witA : ℂ → ℂ := Shields.numerA (0 : ℝ) (![1, 1 / 4] : Fin 2 → ℝ)

/-- The denominator `C = 1` of the witness: no denominator parameters. -/
private noncomputable def witC : ℂ → ℂ := Shields.denomC (![] : Fin 0 → ℝ)

private theorem wit_pencil (t : ℂ) :
    pencilFun witA witC ((16 / 25 : ℝ) : ℂ) t = (4 / 25) * (t - 5 / 2) ^ 2 := by
  simp only [pencilFun, witA, witC, Shields.numerA, Shields.denomC, Fin.prod_univ_two,
    Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private theorem wit_root_unique {σ : ℂ} (hσ : pencilFun witA witC ((16 / 25 : ℝ) : ℂ) σ = 0) :
    σ = 5 / 2 := by
  rw [wit_pencil] at hσ
  have h : (σ - 5 / 2) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hσ with h | h
    · exact absurd h (by norm_num)
    · exact h
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
  linear_combination this

/-- The witness: at `p = 16/25` the modulus-smallest zero of the pencil is a double zero. -/
theorem minDouble_witness : MinDouble witA witC (16 / 25) := by
  refine ⟨5 / 2, by rw [wit_pencil]; ring, ?_, fun σ hσ hne => absurd (wit_root_unique hσ) hne⟩
  have hfun : pencilFun witA witC ((16 / 25 : ℝ) : ℂ)
      = fun t => (4 / 25 : ℂ) * (t - 5 / 2) ^ 2 := funext wit_pencil
  have hd : HasDerivAt (fun t : ℂ => (4 / 25 : ℂ) * (t - 5 / 2) ^ 2)
      ((4 / 25 : ℂ) * ((2 : ℕ) * ((5 / 2 : ℂ) - 5 / 2) ^ (2 - 1) * 1)) (5 / 2) :=
    (((hasDerivAt_id ((5 : ℂ) / 2)).sub_const (5 / 2)).pow 2).const_mul _
  rw [hfun, hd.deriv]
  norm_num

end NonVacuity

end SwitchingSet

end NewtonBoundary
