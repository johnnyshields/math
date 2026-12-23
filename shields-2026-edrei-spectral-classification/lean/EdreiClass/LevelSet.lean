/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Confluence
import EdreiClass.JacobiTrudi
import EdreiClass.MobiusInvolution
import EdreiClass.Switching

/-!
# Level sets of the pencil, the chart at infinity, and the exterior leading constant

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`eq:level`), §8 «Exterior inverse-root envelopes and Riesz measures»
(`subsec:riesz-potential`, `eq:ak`), Appendix A «Uniform meromorphic Andréief and residue
estimates» (`eq:app-Hz`, `eq:app-level`, `eq:app-level-infinity`, `lem:app-infinity`) and
Appendix B «Rational endpoint-order combinatorics» (`eq:app-initial-ones`).

The four short items first.

* **`eq:app-initial-ones`.**  `lt_mem_rowSet`: the shift `C + k` misses `{0, …, k-1}`, so
  `ε_0 = ⋯ = ε_{k-1} = 1` for the row set `I_C = [n] \ (C+k)` of `eq:app-IJ`.  This is a
  theorem about the appendix's own row set, not a hypothesis, and
  `toeplitzMinor_compl_pos_iff` and `toeplitzMinor_compl_eq_superSkewSchur` are
  `toeplitzMinor_pos_iff` and `toeplitzMinor_eq_superSkewSchur` with it discharged and the
  column set of `eq:app-IJ-relation` written out as `[n] \ C`.

* **`eq:app-level`.**  `mem_levelRoots_iff_level_mul` is the cross-multiplied level
  relation in *both* directions, with no hypothesis; `mem_levelRoots_iff_defect` and
  `levelRoots_eq_defect_level` are `eq:app-level` itself — for `z ≠ 0` the zeros of `H_z`
  are exactly the finite solutions of `h(t) = 1 - f(t) = 1/z`, where `h = defect S.symbol`
  is the `h` of `subsec:dual-inverse` whose solution sets `bijOn_neg_solutions`
  transports.

* **`eq:app-level-infinity`.**  `mem_levelRoots_inv_iff_defect` is the substitution
  `z = 1/w`: `H_{1/w}(t) = 0` reads `h(t) = w`.  `exists_principal_branch_defect`
  specializes `lem:app-infinity` to that concrete `h`, with `d₁ = h'(0) = C'(0) - A'(0)` —
  the `d_1 = γ + ∑α_i + ∑β_j` of `eq:hchi` — and `eventually_mem_levelRoots_of_branch`
  returns each branch value to the zero set of the pencil.

* **`eq:level`.**  `pencil_eq_mul_level`: for `p ≠ 0` and `q = (1-p)/p`,
  `H_p = p(A + qC)`, so the displayed level equation `A(t) + qC(t) = 0` and the pencil have
  the same zeros (`mem_levelRoots_iff_level_q`), and `f(t) = -q` there
  (`symbol_eq_neg_levelParam_iff`).  `levelParam_ne_zero` supplies the `q ≠ 0` that
  `eq_zero_of_esymm_pos` of `lem:no-escape` is contradicted through, and `levelParam_pos`
  is `q > 0` on `0 < p < 1`.

## `eq:ak`

`a_k = lim_{w→0} 𝔛_k(w)/w ≠ 0` is `tendsto_exteriorProd_div`, stated on `exteriorProd`,
and `exists_branchFamily_ak` is the same limit for the paper's own symbol with the branch
family constructed rather than assumed.  What each part rests on:

* *proved unconditionally* — `exists_branch_at`, the inverse branch of `h` through any
  simple zero `τ` (the implicit function theorem at `(t,w) = (τ,0)`; at `τ = 0` this is
  `exists_principal_branch`); `exteriorProd_eq_mul_exteriorTail`, the split of `𝔛_k` into
  its principal factor and the residual product `Q` of `lem:app-infinity`;
  `analyticAt_exteriorTail` and `exteriorTail_ne_zero`, the analyticity and nonvanishing of
  `Q` at `w = 0` that `rootProduct_linear` takes as inputs;
  `eventually_norm_lt_of_norm_lt` with `eventually_norm_principal_lt`, the persistence of a
  strict modulus inequality off `w = 0` — in particular the principal branch, tending to
  `0`, is strictly modulus-minimal near `w = 0`; and `levelValue_inv` with
  `notMem_sigma_inv_of_odd` and `notMem_switchingSet_inv`, the paper's own reason for the
  strictness — the level at infinity is `c = 1 - w`, so `c = 1 > 0` at `w = 0`, and
  `lem:switching-parity` keeps every odd rank's switching set inside the unit segment, which
  puts the whole chart neighborhood `0 < ‖w‖ < 1` of infinity off it.

* *hypotheses in the type* — `hd`, that `d₁ = h'(0) ≠ 0`; and, for each of the remaining
  `k-1` branches, that `τ_ν` is a *nonzero simple* zero of `h`.  The paper draws the supply
  of nonzero zeros from `lem:no-escape` and their simplicity from `lem:real-switching`; the
  finite-zero half of `lem:no-escape` is not proved here (it is in `NoEscape`, for `γ > 0`; see
  `EdreiClass.Switching`), so the zeros are named rather than produced.

* *not formalized* — that the packet the modulus ordering selects at `w = 0` is exactly
  this family.  `exteriorProd` takes the branch family as data, so the selection *is* the
  choice of `χ`; deciding it needs the full level-root set of `h`, which is what
  `lem:no-escape` and `lem:switching-parity` between them describe.  What is proved of the
  paper's justification is the strictness that follows once the limits are known:
  `eventually_norm_lt_of_norm_lt` turns a strict inequality of moduli at `w = 0` into one
  on a neighborhood, so no switch occurs there.

Sorry-free.
-/

open Filter Topology

namespace EdreiClass

/-! ## `eq:app-initial-ones` -/

/-- **`eq:app-initial-ones`.**  `ε_0 = ⋯ = ε_{k-1} = 1`: since `C + k ⊆ {k, …, n-1}`, every
site below `k` lies in the row set `I_C = [n] \ (C+k)` of `eq:app-IJ`.  Only `k ≤ n` is
used; the containment `C ⊆ {0, …, n-k-1}` is not needed for the initial block. -/
theorem lt_mem_rowSet {n k : ℕ} (C : Finset ℕ) (hkn : k ≤ n) {x : ℕ} (hx : x < k) :
    x ∈ Finset.range n \ C.image (· + k) := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), fun hmem => ?_⟩
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
  omega

/-- **`lem:app-skew-hook` and `lem:app-block-condition` on the appendix's own index sets.**
On the row set `I_C = [n] \ (C+k)` of `eq:app-IJ` the initial-block hypothesis of
`toeplitzMinor_pos_iff` is discharged by `eq:app-initial-ones`, and `eq:app-IJ-relation`
names the column set `[n] \ C`.  So `Δ_C > 0` is the packing rule `eq:app-block-condition`
with no hypothesis on `I_C` beyond the containment `C ⊆ {0, …, n-k-1}` that defines it. -/
theorem toeplitzMinor_compl_pos_iff {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hJT : SkewJacobiTrudi d b a β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b < a) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) {C : Finset ℕ} (hC : C ⊆ Finset.range (n - k)) :
    0 < toeplitzMinor d k (Finset.range n \ C.image (· + k)).card
          (Finset.range n \ C.image (· + k)) (Finset.range n \ C)
      ↔ BlockCondition n k a b (Finset.range n \ C.image (· + k)) := by
  rw [← tailSet_compl C hC]
  exact toeplitzMinor_pos_iff hJT hL hkn hnL hba hka hβ hα Finset.sdiff_subset
    fun x hx => lt_mem_rowSet C hkn hx

/-- **`eq:app-skew-Schur` on the appendix's own index sets**, with `eq:app-initial-ones`
discharged. -/
theorem toeplitzMinor_compl_eq_superSkewSchur {R : Type*} [CommRing R] {d : ℕ → R} {b a : ℕ}
    {β α : ℕ → R} (hJT : SkewJacobiTrudi d b a β α) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) {C : Finset ℕ} (hC : C ⊆ Finset.range (n - k)) :
    toeplitzMinor d k (Finset.range n \ C.image (· + k)).card
        (Finset.range n \ C.image (· + k)) (Finset.range n \ C)
      = superSkewSchur (betaDiagram (Finset.range n \ C.image (· + k)) L)
          (betaDiagram (Finset.range n \ C) Lk) b a β α := by
  rw [← tailSet_compl C hC]
  exact toeplitzMinor_eq_superSkewSchur hJT hL hkn hnL Finset.sdiff_subset
    fun x hx => lt_mem_rowSet C hkn hx

/-! ## The `q` normalization of `eq:level` -/

/-- The `q = (1-p)/p` of `eq:level` is positive on the open unit interval. -/
theorem levelParam_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < (1 - p) / p :=
  div_pos (by linarith) h0

/-- The `q = (1-p)/p` of `eq:level` vanishes only at `p = 1`.  This is the `q ≠ 0` that the
coefficient obstruction of `lem:no-escape` is applied through: in
`eq_zero_of_esymm_pos` the parameter `q` is an unconstrained complex number. -/
theorem levelParam_ne_zero {p : ℂ} (hp : p ≠ 0) (hp1 : p ≠ 1) : (1 - p) / p ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (Ne.symm hp1)) hp

/-- **`lem:no-escape` at the normalization of `eq:level`.**  With `q = (1-p)/p` and
`p ∉ {0,1}` the one-sided branch `eq_zero_of_esymm_pos` cannot hold: it concludes `q = 0`,
which the normalization forbids. -/
theorem not_esymm_pos_of_levelParam {eb : ℕ → ℝ} {p : ℂ} {M : ℕ} (hp : p ≠ 0) (hp1 : p ≠ 1)
    (heb : ∀ m, M ≤ m → 0 < eb m)
    (h : ∀ m, M ≤ m → (1 - p) / p * (eb m : ℂ) = 0) : False :=
  levelParam_ne_zero hp hp1 (eq_zero_of_esymm_pos heb h)

namespace SwitchingData

variable {S : SwitchingData}

/-- The symbol `f = A/C` of `eq:fAC`, as a function.  Its defect `h = 1 - f`
(`EdreiClass.defect`) is the `h` of `eq:app-level`. -/
noncomputable def symbol (S : SwitchingData) : ℂ → ℂ := fun t => S.A t / S.C t

theorem symbol_apply (S : SwitchingData) (t : ℂ) : S.symbol t = S.A t / S.C t := rfl

/-- The level roots are the zeros of `pencilFun`, which is the pencil `H_z` of
`eq:app-Hz`. -/
theorem levelRoots_eq_setOf_pencilFun (S : SwitchingData) (z : ℂ) :
    S.levelRoots z = {t | pencilFun S.A S.C z t = 0} := rfl

/-- **`eq:app-level`, cross-multiplied, in both directions.**  `level_eq` is the forward
half; the converse needs no hypothesis at all, the two sides differing by the defining
relation of the pencil. -/
theorem mem_levelRoots_iff_level_mul {z t : ℂ} :
    t ∈ S.levelRoots z ↔ z * S.A t = (z - 1) * S.C t := by
  rw [mem_levelRoots_iff]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- The defect `h = 1 - f` takes a prescribed value exactly when the numerator relation
holds; away from the poles of `f` no quotient is involved. -/
theorem defect_symbol_eq_iff {t v : ℂ} (hC : S.C t ≠ 0) :
    defect S.symbol t = v ↔ S.C t - S.A t = v * S.C t := by
  simp only [defect, symbol]
  rw [one_sub_div hC, div_eq_iff hC]

/-- A zero of `h = 1 - f` is a point where the numerator and the denominator of `eq:fAC`
agree.  These are the roots the remaining `k-1` branches of `eq:ak` tend to. -/
theorem defect_symbol_eq_zero_iff {t : ℂ} (hC : S.C t ≠ 0) :
    defect S.symbol t = 0 ↔ S.A t = S.C t := by
  rw [defect_symbol_eq_iff hC, zero_mul]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- **`eq:app-level`.**  For `z ≠ 0` a point off the poles of `f` is a zero of `H_z`
exactly when `h(t) = 1 - f(t) = 1/z`. -/
theorem mem_levelRoots_iff_defect {z t : ℂ} (hz : z ≠ 0) (hC : S.C t ≠ 0) :
    t ∈ S.levelRoots z ↔ defect S.symbol t = z⁻¹ := by
  rw [mem_levelRoots_iff_level_mul, defect_symbol_eq_iff hC, eq_inv_mul_iff_mul_eq₀ hz]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- **`eq:app-level` as a set identity.**  For `z ≠ 0` the zero set of the pencil `H_z` is
exactly the `1/z`-level set of `h = 1 - f`, the poles of `f` excluded — and a zero of `H_z`
is never a pole, so nothing is lost.  This links the level sets `{t | defect f t = w}` that
`bijOn_neg_solutions` transports to the zero set of `pencilFun`. -/
theorem levelRoots_eq_defect_level {z : ℂ} (hz : z ≠ 0) :
    S.levelRoots z = {t | S.C t ≠ 0 ∧ defect S.symbol t = z⁻¹} := by
  ext t
  constructor
  · intro ht
    have hC := C_ne_zero_of_mem_levelRoots hz ht
    exact ⟨hC, (mem_levelRoots_iff_defect hz hC).mp ht⟩
  · rintro ⟨hC, h⟩
    exact (mem_levelRoots_iff_defect hz hC).mpr h

/-- **`eq:app-level-infinity`.**  Substituting `z = 1/w` turns `H_z(t) = 0` into
`h(t) = w`. -/
theorem mem_levelRoots_inv_iff_defect {w t : ℂ} (hw : w ≠ 0) (hC : S.C t ≠ 0) :
    t ∈ S.levelRoots w⁻¹ ↔ defect S.symbol t = w := by
  rw [mem_levelRoots_iff_defect (inv_ne_zero hw) hC, inv_inv]

/-- **`eq:app-level-infinity` as a set identity.** -/
theorem levelRoots_inv_eq_defect_level {w : ℂ} (hw : w ≠ 0) :
    S.levelRoots w⁻¹ = {t | S.C t ≠ 0 ∧ defect S.symbol t = w} := by
  rw [levelRoots_eq_defect_level (inv_ne_zero hw), inv_inv]

/-! ### `eq:level` -/

/-- **`eq:level`.**  For `p ≠ 0` and `q = (1-p)/p` the pencil of `eq:app-Hz` is `p` times
the displayed level combination: `H_p = p(A + qC)`.  The rescaling by `p` is the whole of
the difference between the two forms. -/
theorem pencil_eq_mul_level {p : ℂ} (hp : p ≠ 0) (t : ℂ) :
    S.pencil p t = p * (S.A t + (1 - p) / p * S.C t) := by
  have hq : p * ((1 - p) / p) = 1 - p := by field_simp
  rw [pencil_apply, mul_add, ← mul_assoc, hq]
  ring

/-- **`eq:level`, on the zero set.**  Rescaling by `p ≠ 0` does not move zeros, so the
level roots at `p` are the solutions of `A(t) + qC(t) = 0` with `q = (1-p)/p`. -/
theorem mem_levelRoots_iff_level_q {p t : ℂ} (hp : p ≠ 0) :
    t ∈ S.levelRoots p ↔ S.A t + (1 - p) / p * S.C t = 0 := by
  constructor
  · intro h
    have h' : p * (S.A t + (1 - p) / p * S.C t) = 0 := by
      rw [← pencil_eq_mul_level hp]; exact h
    exact (mul_eq_zero.mp h').resolve_left hp
  · intro h
    change S.pencil p t = 0
    rw [pencil_eq_mul_level hp, h, mul_zero]

/-- **`eq:level`, second display.**  At a level root off the poles of `f`, `f(t) = -q`. -/
theorem symbol_eq_neg_levelParam_iff {p t : ℂ} (hp : p ≠ 0) (hC : S.C t ≠ 0) :
    t ∈ S.levelRoots p ↔ S.symbol t = -((1 - p) / p) := by
  rw [mem_levelRoots_iff_level_q hp, symbol_apply, div_eq_iff hC]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-! ### The analytic side of the chart at infinity -/

theorem C_zero_ne_zero (S : SwitchingData) : S.C 0 ≠ 0 := by
  rw [S.C_zero]; exact one_ne_zero

theorem analyticAt_symbol {t : ℂ} (hC : S.C t ≠ 0) : AnalyticAt ℂ S.symbol t :=
  (S.diffA.analyticAt t).div (S.diffC.analyticAt t) hC

theorem analyticAt_defect_symbol {t : ℂ} (hC : S.C t ≠ 0) :
    AnalyticAt ℂ (defect S.symbol) t :=
  analyticAt_const.sub (analyticAt_symbol hC)

/-- `h(0) = 0`: the origin is a zero of `h = 1 - f`, which is the normalization `f(0) = 1`
of `eq:fAC`. -/
@[simp] theorem defect_symbol_zero (S : SwitchingData) : defect S.symbol 0 = 0 := by
  simp [defect, symbol, S.A_zero, S.C_zero]

/-- `d₁ = h'(0) = C'(0) - A'(0)`.  In the parameters of `eq:SE-symbol` this is
`γ + ∑α_i + ∑β_j`, the `d_1` of `eq:hchi`. -/
theorem hasDerivAt_defect_symbol_zero (S : SwitchingData) :
    HasDerivAt (defect S.symbol) (deriv S.C 0 - deriv S.A 0) 0 := by
  have h := ((S.diffA 0).hasDerivAt).div ((S.diffC 0).hasDerivAt) S.C_zero_ne_zero
  have hval : (deriv S.A 0 * S.C 0 - S.A 0 * deriv S.C 0) / S.C 0 ^ 2
      = deriv S.A 0 - deriv S.C 0 := by rw [S.A_zero, S.C_zero]; ring
  rw [hval] at h
  have hsub := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub h
  have hrw : (0 : ℂ) - (deriv S.A 0 - deriv S.C 0) = deriv S.C 0 - deriv S.A 0 := by ring
  rw [hrw] at hsub
  exact hsub

theorem deriv_defect_symbol_zero (S : SwitchingData) :
    deriv (defect S.symbol) 0 = deriv S.C 0 - deriv S.A 0 :=
  (hasDerivAt_defect_symbol_zero S).deriv

/-- **`lem:app-infinity`, first paragraph, for the paper's own defect.**  The abstract `h`
of `exists_principal_branch` is `h = 1 - A/C` here, and its derivative at the origin is the
concrete `d₁ = C'(0) - A'(0)`.  So `eq:hchi` is about the symbol rather than a stand-in. -/
theorem exists_principal_branch_defect (S : SwitchingData)
    (hd : deriv S.C 0 - deriv S.A 0 ≠ 0) :
    ∃ t₁ : ℂ → ℂ, AnalyticAt ℂ t₁ 0 ∧ t₁ 0 = 0 ∧
      deriv t₁ 0 = (deriv S.C 0 - deriv S.A 0)⁻¹ ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), defect S.symbol (t₁ w) = w) ∧
      (fun w => t₁ w - w / (deriv S.C 0 - deriv S.A 0)) =O[𝓝 (0 : ℂ)] fun w => w ^ 2 := by
  have hderiv := deriv_defect_symbol_zero S
  obtain ⟨t₁, h1, h2, h3, h4, h5⟩ :=
    exists_principal_branch (analyticAt_defect_symbol S.C_zero_ne_zero)
      (defect_symbol_zero S) (by rw [hderiv]; exact hd)
  rw [hderiv] at h3 h5
  exact ⟨t₁, h1, h2, h3, h4, h5⟩

/-- A branch of `h` is a family of level roots: if `h(χ(w)) = w` near `0`, then for `w ≠ 0`
near `0` the value `χ(w)` is a zero of the pencil `H_{1/w}`, by `eq:app-level-infinity`. -/
theorem eventually_mem_levelRoots_of_branch (S : SwitchingData) {χ : ℂ → ℂ}
    (hcont : ContinuousAt χ 0) (hC : S.C (χ 0) ≠ 0)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), defect S.symbol (χ w) = w) :
    ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → χ w ∈ S.levelRoots w⁻¹ := by
  have hCne : ∀ᶠ w in 𝓝 (0 : ℂ), S.C (χ w) ≠ 0 :=
    (S.diffC.continuous.continuousAt.comp hcont).eventually_ne hC
  filter_upwards [hCne, heq] with w hw hwe hw0
  exact (mem_levelRoots_inv_iff_defect hw0 hw).mpr hwe

end SwitchingData

/-! ## `eq:ak` -/

/-- **The inverse branch of `h` through a simple zero.**  The implicit function theorem at
`(t,w) = (τ,0)`: if `h` is analytic at `τ` with `h(τ) = 0` and `h'(τ) ≠ 0`, there is an
analytic `χ` with `χ(0) = τ`, `χ'(0) = 1/h'(τ)` and `h(χ(w)) = w` near `0`.

At `τ = 0` this is the principal branch of `exists_principal_branch`; at a nonzero simple
zero it is one of the remaining `k-1` branches of `eq:ak`. -/
theorem exists_branch_at {h : ℂ → ℂ} {τ : ℂ} (hh : AnalyticAt ℂ h τ) (h0 : h τ = 0)
    (hd : deriv h τ ≠ 0) :
    ∃ χ : ℂ → ℂ, AnalyticAt ℂ χ 0 ∧ χ 0 = τ ∧ deriv χ 0 = (deriv h τ)⁻¹ ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), h (χ w) = w := by
  set χ := hh.hasStrictDerivAt.localInverse _ _ _ hd with hχdef
  have ha : AnalyticAt ℂ χ (h τ) := hh.analyticAt_localInverse hd
  have himg : χ (h τ) = τ := HasStrictFDerivAt.localInverse_apply_image ..
  have hright : ∀ᶠ w in 𝓝 (h τ), h (χ w) = w :=
    hh.hasStrictDerivAt.eventually_right_inverse ..
  have hdinv : deriv χ (h τ) = (deriv h τ)⁻¹ :=
    (hh.hasStrictDerivAt.to_localInverse (hf' := hd)).hasDerivAt.deriv
  rw [h0] at ha himg hright hdinv
  exact ⟨χ, ha, himg, hdinv, hright⟩

/-- The residual product `Q` of `lem:app-infinity`: the `k-1` non-principal factors of the
exterior product `𝔛_k`. -/
noncomputable def exteriorTail {K : Type*} [Field K] (χ : ℕ → K → K) (k : ℕ) (w : K) : K :=
  ∏ ν ∈ Finset.Ico 1 k, χ ν w

/-- `𝔛_k = χ_0 · Q`: the exterior product splits off its principal factor.  This is the
factorization `rootProduct_linear` takes as its hypothesis `hR`. -/
theorem exteriorProd_eq_mul_exteriorTail {K : Type*} [Field K] (χ : ℕ → K → K) {k : ℕ}
    (hk : 0 < k) (w : K) : exteriorProd χ k w = χ 0 w * exteriorTail χ k w := by
  simp only [exteriorProd, exteriorTail, Finset.range_eq_Ico]
  rw [Finset.prod_eq_prod_Ico_succ_bot hk]

theorem analyticAt_exteriorTail {χ : ℕ → ℂ → ℂ} {k : ℕ}
    (hχ : ∀ ν ∈ Finset.Ico 1 k, AnalyticAt ℂ (χ ν) 0) :
    AnalyticAt ℂ (exteriorTail χ k) 0 := by
  classical
  have hgen : ∀ s : Finset ℕ, (∀ ν ∈ s, AnalyticAt ℂ (χ ν) 0) →
      AnalyticAt ℂ (fun w => ∏ ν ∈ s, χ ν w) 0 := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simpa using analyticAt_const
    | insert c s hc ih =>
        intro hmem
        simp only [Finset.prod_insert hc]
        exact (hmem c (Finset.mem_insert_self c s)).mul
          (ih fun i hi => hmem i (Finset.mem_insert_of_mem hi))
  exact hgen _ hχ

theorem exteriorTail_ne_zero {K : Type*} [Field K] {χ : ℕ → K → K} {k : ℕ}
    (hχ : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 ≠ 0) : exteriorTail χ k 0 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr hχ

/-- **`eq:app-R-infinity` on `𝔛_k`.**  With the principal branch `χ_0` vanishing at `w = 0`
with derivative `1/d₁`, and the remaining `k-1` branches analytic and nonvanishing there,

  `𝔛_k(w) = a_k w + O(w²)`,   `a_k = Q(0)/d₁ ≠ 0`,

and the removable quotient `𝔛_k(w)/w` extends analytically to `w = 0` with value `a_k`.
This is `rootProduct_linear` with its abstract `R` and `Q` supplied by the paper's own
exterior product. -/
theorem exteriorProd_linear {χ : ℕ → ℂ → ℂ} {k : ℕ} {d₁ : ℂ} (hk : 0 < k) (hd : d₁ ≠ 0)
    (hprin : AnalyticAt ℂ (χ 0) 0) (hprin0 : χ 0 0 = 0) (hprind : deriv (χ 0) 0 = d₁⁻¹)
    (htail : ∀ ν ∈ Finset.Ico 1 k, AnalyticAt ℂ (χ ν) 0)
    (htail0 : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 ≠ 0) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ T 0 = exteriorTail χ k 0 / d₁ ∧ T 0 ≠ 0 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), exteriorProd χ k w = w * T w) ∧
      (fun w => exteriorProd χ k w - exteriorTail χ k 0 / d₁ * w)
        =O[𝓝 (0 : ℂ)] fun w => w ^ 2 :=
  rootProduct_linear hprin hprin0 hprind hd (analyticAt_exteriorTail htail)
    (exteriorTail_ne_zero htail0)
    (Filter.Eventually.of_forall fun w => exteriorProd_eq_mul_exteriorTail χ hk w)

/-- A removable linear factor is a limit: if `R(w) = w·T(w)` near `0` with `T` continuous,
then `R(w)/w → T(0)` as `w → 0` through nonzero values. -/
theorem tendsto_div_of_eventually_mul {R T : ℂ → ℂ} {a : ℂ} (hT : ContinuousAt T 0)
    (hT0 : T 0 = a) (hR : ∀ᶠ w in 𝓝 (0 : ℂ), R w = w * T w) :
    Tendsto (fun w => R w / w) (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  have hT' : Tendsto T (𝓝 (0 : ℂ)) (𝓝 (T 0)) := hT
  have h1 : Tendsto T (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
    rw [← hT0]; exact hT'.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [hR.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
  have hw0' : w ≠ 0 := hw0
  rw [hw, mul_comm w (T w), mul_div_assoc, div_self hw0', mul_one]

/-- **`eq:ak`.**  `a_k = lim_{w→0} 𝔛_k(w)/w` exists and is nonzero:
`a_k = (∏_{1≤ν<k} χ_ν(0))/d₁`.

The principal branch contributes the simple zero at `w = 0` — it vanishes there with
derivative `1/d₁` — and the remaining `k-1` branches contribute their nonzero limits, the
nonzero zeros of `h`. -/
theorem tendsto_exteriorProd_div {χ : ℕ → ℂ → ℂ} {k : ℕ} {d₁ : ℂ} (hk : 0 < k) (hd : d₁ ≠ 0)
    (hprin : AnalyticAt ℂ (χ 0) 0) (hprin0 : χ 0 0 = 0) (hprind : deriv (χ 0) 0 = d₁⁻¹)
    (htail : ∀ ν ∈ Finset.Ico 1 k, AnalyticAt ℂ (χ ν) 0)
    (htail0 : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 ≠ 0) :
    Tendsto (fun w => exteriorProd χ k w / w) (𝓝[≠] (0 : ℂ))
        (𝓝 (exteriorTail χ k 0 / d₁)) ∧ exteriorTail χ k 0 / d₁ ≠ 0 := by
  obtain ⟨T, hT, hT0, hTne, hmul, -⟩ :=
    exteriorProd_linear hk hd hprin hprin0 hprind htail htail0
  exact ⟨tendsto_div_of_eventually_mul hT.continuousAt hT0 hmul, hT0 ▸ hTne⟩

/-- **The strictness of the modulus selection off `w = 0`.**  A strict inequality of moduli
at `w = 0` persists on a neighborhood, so no switch of the selected packet occurs there.
The paper obtains the inequality at `w = 0` itself from `lem:switching-parity`: the level at
infinity is `c = 1 > 0`, which excludes an equimodular pair of odd rank among the zeros of
`h`. -/
theorem eventually_norm_lt_of_norm_lt {χ μ : ℂ → ℂ} (hχ : ContinuousAt χ 0)
    (hμ : ContinuousAt μ 0) (hlt : ‖χ 0‖ < ‖μ 0‖) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ‖χ w‖ < ‖μ w‖ :=
  hχ.norm.eventually_lt hμ.norm hlt

/-- The level `c = 1 - 1/z` of `eq:level` read in the chart `w = 1/z` of
`eq:app-level-infinity`: `c = 1 - w`.  The level at infinity is therefore `c = 1 > 0`. -/
theorem levelValue_inv (w : ℝ) : levelValue w⁻¹ = 1 - w := by
  rw [levelValue, inv_inv]

/-- **The exclusion `eq:ak` appeals to.**  The level at infinity is `c = 1 > 0`, and
`lem:switching-parity` confines an odd rank's switching set to the unit segment
(`eq:Sigma-unit`), so no odd rank switches at a real parameter `z = 1/w` of the chart
neighborhood `0 < |w| < 1` of infinity.  `parity` is `lem:switching-parity` in the form it
is proved: a positive level carries an even rank. -/
theorem notMem_sigma_inv_of_odd {Sigma : ℕ → Set ℝ}
    (parity : ∀ (k : ℕ) (z : ℝ), z ∈ Sigma k → 0 < levelValue z → Even k)
    {k : ℕ} (hk : Odd k) {w : ℝ} (hw : w ≠ 0) (hw1 : |w| < 1) : w⁻¹ ∉ Sigma k := by
  intro hmem
  have hIcc := Set.mem_Icc.mp (sigma_subset_Icc_of_odd parity hk hmem)
  have hinvpos : 0 < w⁻¹ := lt_of_le_of_ne hIcc.1 (Ne.symm (inv_ne_zero hw))
  have hwpos : 0 < w := inv_pos.mp hinvpos
  have hmul : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  rw [abs_of_pos hwpos] at hw1
  nlinarith [hIcc.2, hwpos, hmul]

/-- **The exclusion `eq:ak` appeals to, on the complex switching set.**  A rank whose
switching set sits on the real unit segment carries no collision — no equimodular pair and
no multiple root — at a parameter `z = 1/w` with `0 < ‖w‖ < 1`, which is the chart
neighborhood of infinity that `eq:ak` takes its limit in. -/
theorem notMem_switchingSet_inv (S : SwitchingData) {Sigma : ℕ → Set ℂ} {k : ℕ}
    (hcoll : ∀ z ∈ Sigma k, S.HasEquimodularPair z ∨ S.HasMultipleRoot z)
    (hunit : ∀ z ∈ Sigma k, z.im = 0 → z.re ∈ Set.Icc (0 : ℝ) 1)
    {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ < 1) : w⁻¹ ∉ Sigma k := by
  intro hmem
  obtain ⟨him, hre⟩ := S.switchingSet_subset_Icc_of_odd hcoll hunit hmem
  have hz : w⁻¹ = (((w⁻¹).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hnorm : ‖w⁻¹‖ = |(w⁻¹).re| := by
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [norm_inv] at hnorm
  have hle : ‖w‖⁻¹ ≤ 1 := by
    rw [hnorm, abs_of_nonneg (Set.mem_Icc.mp hre).1]
    exact (Set.mem_Icc.mp hre).2
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hmul : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hwpos.ne'
  nlinarith [hle, hwpos, hmul]

/-- The principal branch is strictly modulus-minimal near `w = 0`: it vanishes at `w = 0`
while every other branch of the packet tends to a nonzero zero of `h`. -/
theorem eventually_norm_principal_lt {χ : ℕ → ℂ → ℂ} {k : ℕ} (hprin : ContinuousAt (χ 0) 0)
    (hprin0 : χ 0 0 = 0) (hcont : ∀ ν ∈ Finset.Ico 1 k, ContinuousAt (χ ν) 0)
    (htail0 : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ ν ∈ Finset.Ico 1 k, ‖χ 0 w‖ < ‖χ ν w‖ := by
  rw [Filter.eventually_all_finset]
  intro ν hν
  refine eventually_norm_lt_of_norm_lt hprin (hcont ν hν) ?_
  rw [hprin0, norm_zero]
  exact norm_pos_iff.mpr (htail0 ν hν)

namespace SwitchingData

/-- **`eq:ak` for the paper's own symbol.**  Take `h = 1 - f = 1 - A/C` of `eq:app-level`,
`d₁ = h'(0) = C'(0) - A'(0) ≠ 0`, and `k-1` nonzero simple zeros `τ_1, …, τ_{k-1}` of `h`
(`hτh` states `A(τ_ν) = C(τ_ν)`, which is `h(τ_ν) = 0` off the poles).  Then there is a
branch family `χ` with

* `χ_ν(w)` a zero of the pencil `H_{1/w}` for every `ν < k` and every small `w ≠ 0`, by
  `eq:app-level-infinity`;
* `χ_0(0) = 0` and `χ_ν(0) = τ_ν`, so the principal branch is strictly modulus-minimal near
  `w = 0`;
* `𝔛_k(w)/w → a_k = (∏_{1≤ν<k} τ_ν)/d₁ ≠ 0`, which is `eq:ak`.

The zeros `τ_ν` are named rather than produced: the paper's supply of them is
`lem:no-escape`, whose finite-zero half is proved in `EdreiClass.NoEscape` for `γ > 0`, and
their simplicity comes from `lem:real-switching`.  That the modulus ordering at `w = 0`
selects exactly this family is likewise not proved here — `exteriorProd` takes the family as
data. -/
theorem exists_branchFamily_ak (S : SwitchingData) {k : ℕ} (hk : 0 < k) {τ : ℕ → ℂ}
    (hd : deriv S.C 0 - deriv S.A 0 ≠ 0)
    (hτC : ∀ ν ∈ Finset.Ico 1 k, S.C (τ ν) ≠ 0)
    (hτ0 : ∀ ν ∈ Finset.Ico 1 k, τ ν ≠ 0)
    (hτh : ∀ ν ∈ Finset.Ico 1 k, S.A (τ ν) = S.C (τ ν))
    (hτd : ∀ ν ∈ Finset.Ico 1 k, deriv (defect S.symbol) (τ ν) ≠ 0) :
    ∃ χ : ℕ → ℂ → ℂ,
      (∀ ν, ν < k → ContinuousAt (χ ν) 0) ∧
      χ 0 0 = 0 ∧ (∀ ν ∈ Finset.Ico 1 k, χ ν 0 = τ ν) ∧
      (∀ ν, ν < k → ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → χ ν w ∈ S.levelRoots w⁻¹) ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), ∀ ν ∈ Finset.Ico 1 k, ‖χ 0 w‖ < ‖χ ν w‖) ∧
      Tendsto (fun w => exteriorProd χ k w / w) (𝓝[≠] (0 : ℂ))
          (𝓝 ((∏ ν ∈ Finset.Ico 1 k, τ ν) / (deriv S.C 0 - deriv S.A 0))) ∧
      (∏ ν ∈ Finset.Ico 1 k, τ ν) / (deriv S.C 0 - deriv S.A 0) ≠ 0 := by
  classical
  have hderiv := deriv_defect_symbol_zero S
  obtain ⟨χ₀, hχ₀a, hχ₀0, hχ₀d, hχ₀eq⟩ :=
    exists_branch_at (analyticAt_defect_symbol S.C_zero_ne_zero) (defect_symbol_zero S)
      (by rw [hderiv]; exact hd)
  rw [hderiv] at hχ₀d
  have hex : ∀ ν : ℕ, ∃ g : ℂ → ℂ, ν ∈ Finset.Ico 1 k →
      (AnalyticAt ℂ g 0 ∧ g 0 = τ ν ∧ ∀ᶠ w in 𝓝 (0 : ℂ), defect S.symbol (g w) = w) := by
    intro ν
    by_cases hν : ν ∈ Finset.Ico 1 k
    · obtain ⟨g, hga, hg0, -, hgeq⟩ :=
        exists_branch_at (analyticAt_defect_symbol (hτC ν hν))
          ((defect_symbol_eq_zero_iff (hτC ν hν)).mpr (hτh ν hν)) (hτd ν hν)
      exact ⟨g, fun _ => ⟨hga, hg0, hgeq⟩⟩
    · exact ⟨fun _ => 0, fun hmem => absurd hmem hν⟩
  choose g hg using hex
  set χ : ℕ → ℂ → ℂ := fun ν => if ν = 0 then χ₀ else g ν with hχdef
  have hχ0 : χ 0 = χ₀ := by simp [hχdef]
  have hχν : ∀ ν ∈ Finset.Ico 1 k, χ ν = g ν := by
    intro ν hν
    have hne : ν ≠ 0 := by simp only [Finset.mem_Ico] at hν; omega
    simp [hχdef, hne]
  have hprina : AnalyticAt ℂ (χ 0) 0 := by rw [hχ0]; exact hχ₀a
  have hprin0 : χ 0 0 = 0 := by rw [hχ0]; exact hχ₀0
  have hprind : deriv (χ 0) 0 = (deriv S.C 0 - deriv S.A 0)⁻¹ := by rw [hχ0]; exact hχ₀d
  have htaila : ∀ ν ∈ Finset.Ico 1 k, AnalyticAt ℂ (χ ν) 0 := by
    intro ν hν; rw [hχν ν hν]; exact (hg ν hν).1
  have htailval : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 = τ ν := by
    intro ν hν; rw [hχν ν hν]; exact (hg ν hν).2.1
  have htail0 : ∀ ν ∈ Finset.Ico 1 k, χ ν 0 ≠ 0 := by
    intro ν hν; rw [htailval ν hν]; exact hτ0 ν hν
  have htailprod : exteriorTail χ k 0 = ∏ ν ∈ Finset.Ico 1 k, τ ν :=
    Finset.prod_congr rfl htailval
  have hcont : ∀ ν, ν < k → ContinuousAt (χ ν) 0 := by
    intro ν hν
    rcases Nat.eq_zero_or_pos ν with h0 | h0
    · subst h0; exact hprina.continuousAt
    · exact (htaila ν (Finset.mem_Ico.mpr ⟨h0, hν⟩)).continuousAt
  have hbranch : ∀ ν, ν < k → ∀ᶠ w in 𝓝 (0 : ℂ), defect S.symbol (χ ν w) = w := by
    intro ν hν
    rcases Nat.eq_zero_or_pos ν with h0 | h0
    · subst h0; rw [hχ0]; exact hχ₀eq
    · have hmem : ν ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨h0, hν⟩
      rw [hχν ν hmem]; exact (hg ν hmem).2.2
  have hCval : ∀ ν, ν < k → S.C (χ ν 0) ≠ 0 := by
    intro ν hν
    rcases Nat.eq_zero_or_pos ν with h0 | h0
    · subst h0; rw [hprin0]; exact S.C_zero_ne_zero
    · have hmem : ν ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨h0, hν⟩
      rw [htailval ν hmem]; exact hτC ν hmem
  obtain ⟨htend, hne⟩ :=
    tendsto_exteriorProd_div (χ := χ) hk hd hprina hprin0 hprind htaila htail0
  rw [htailprod] at htend hne
  refine ⟨χ, hcont, hprin0, htailval, fun ν hν => ?_, ?_, htend, hne⟩
  · exact eventually_mem_levelRoots_of_branch S (hcont ν hν) (hCval ν hν) (hbranch ν hν)
  · exact eventually_norm_principal_lt hprina.continuousAt hprin0
      (fun ν hν => hcont ν (Finset.mem_Ico.mp hν).2) htail0

end SwitchingData

/-! ## Axiom footprint -/

/-- info: 'EdreiClass.lt_mem_rowSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lt_mem_rowSet

/-- info: 'EdreiClass.SwitchingData.mem_levelRoots_iff_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.mem_levelRoots_iff_defect

/-- info: 'EdreiClass.SwitchingData.mem_levelRoots_inv_iff_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.mem_levelRoots_inv_iff_defect

/-- info: 'EdreiClass.SwitchingData.pencil_eq_mul_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.pencil_eq_mul_level

/-- info: 'EdreiClass.exists_branch_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_branch_at

/-- info: 'EdreiClass.tendsto_exteriorProd_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_exteriorProd_div

/-- info: 'EdreiClass.notMem_sigma_inv_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms notMem_sigma_inv_of_odd

/-- info: 'EdreiClass.notMem_switchingSet_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms notMem_switchingSet_inv

/-- info: 'EdreiClass.SwitchingData.exists_branchFamily_ak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SwitchingData.exists_branchFamily_ak

end EdreiClass
