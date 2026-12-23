/-
# Finite Pólya-frequency symbols, and why they are the wrong hypothesis

`../shields-2026-exterior-sinc-hierarchies.tex`, §1 `eq:product-intro` takes the
symbol `f` in the Laguerre–Pólya class with **infinitely many** zeros, and §7
`cor:staircase-critical-positive` asserts `D_{n,k}(p) > 0` only at the hard edge
`p = p_r`.  Weakening either — to a finite product, or to an arbitrary `p > 0` —
breaks the conclusion, and this module proves that it does.

`IsFinitePF` is the finite class: `f(t) = ∏_{ν<N}(1 - t/x_ν)` with every
`x_ν > 0`, read through `f(-t) = ∑_n d_n t^n`, so `d_n` is the `n`-th elementary
symmetric function of the reciprocals.  It is a genuine definition and it has
content (`d_0 = 1`, `d_1 ≥ 0`), but the staircase minors of such a symbol are
**not** positive: `not_staircase_pos_of_isFinitePF` exhibits a counterexample.

The mechanism is visible in the counterexample.  For `f(t) = (1-t)^2` the pencil
denominator `1 - p h(t)` is quadratic with a complex-conjugate root pair once
`p < 1`, so the pencil coefficients `B_n(p)` oscillate in sign — and
`B_4(1/2) = -1/4`.  That is consistent with the paper rather than in tension
with it: `thm:odd-staircase` puts `n - k` zeros of `P_{n,k}` inside `(0,1)`, so
positivity holds only to the right of the largest of them, which is exactly what
`cor:staircase-critical-positive` establishes at `p_r`.

Sorry-free and axiom-clean.  `scripts/check_finite_symbol_staircase_sign.py`
carries the same computation numerically, including the second failure mode: a
symbol with `N` zeros makes every `(N+1) × (N+1)` staircase minor vanish
identically.
-/
import EdreiClass.Base.StaircaseFactor

open scoped BigOperators
open PowerSeries

namespace EdreiClass

/-- **Paper §1 `eq:product-intro`, finite case.**  `d` are the coefficients of a
finite Laguerre–Pólya symbol: `f(t) = ∏_{ν<N}(1 - t/x_ν)` with every `x_ν > 0`.
Since `f(-t) = ∏_{ν<N}(1 + t/x_ν) = ∑_n e_n(x⁻¹) t^n`, the coefficient `d_n` is
the `n`-th elementary symmetric function of the reciprocals `x_ν⁻¹`, and
`d_n = 0` beyond `N`. -/
def IsFinitePF (d : ℕ → ℝ) : Prop :=
  ∃ (N : ℕ) (x : Fin N → ℝ), (∀ ν, 0 < x ν) ∧
    ∀ n, d n = ∑ s ∈ Finset.univ.powersetCard n, ∏ i ∈ s, (x i)⁻¹

/-- The constant coefficient of a finite Pólya-frequency symbol is `1`, i.e.
`f(0) = 1` as `eq:product-intro` requires. -/
theorem IsFinitePF.d_zero {d : ℕ → ℝ} (h : IsFinitePF d) : d 0 = 1 := by
  obtain ⟨N, x, _hx, hd⟩ := h
  simp [hd 0]

/-- A finite Pólya-frequency symbol has `d₁ = ∑_ν x_ν⁻¹ ≥ 0` — the paper's
`d₁ = γ + ∑ x_ν⁻¹` at `γ = 0`, nonnegative because every reciprocal is. -/
theorem IsFinitePF.d_one_nonneg {d : ℕ → ℝ} (h : IsFinitePF d) : 0 ≤ d 1 := by
  obtain ⟨N, x, hx, hd⟩ := h
  rw [hd 1]
  exact Finset.sum_nonneg fun s _ =>
    Finset.prod_nonneg fun i _ => (inv_pos.mpr (hx i)).le

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/FinitePF.lean, verbatim apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.
-/

/-! ### The counterexample: `f(t) = (1-t)²`

Two zeros, both at `x = 1`, so `d = (1, 2, 1, 0, 0, …)` and `h(t) = 2t - t²`.
The pencil denominator `1 - p h(t) = 1 - 2pt + pt²` has roots `1 ± i√(1/p - 1)`,
a conjugate pair for `p < 1`, so the pencil coefficients oscillate. -/

/-- The symbol of `f(t) = (1-t)²`: `d = (1, 2, 1, 0, 0, …)`. -/
def doubleZeroSymbol : ℕ → ℝ :=
  fun j => if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 1 else 0

theorem isFinitePF_doubleZeroSymbol : IsFinitePF doubleZeroSymbol := by
  refine ⟨2, fun _ => 1, fun _ => one_pos, fun n => ?_⟩
  have hsum : (∑ s ∈ (Finset.univ : Finset (Fin 2)).powersetCard n,
      ∏ _i ∈ s, ((1 : ℝ))⁻¹) = ((Nat.choose 2 n : ℕ) : ℝ) := by
    simp only [inv_one, Finset.prod_const_one, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum]
  match n with
  | 0 => norm_num [doubleZeroSymbol]
  | 1 => norm_num [doubleZeroSymbol]
  | 2 => norm_num [doubleZeroSymbol]
  | (m + 3) =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp only [doubleZeroSymbol, ite_eq_right (by omega : ¬ m + 3 = 0),
        ite_eq_right (by omega : ¬ m + 3 = 1), ite_eq_right (by omega : ¬ m + 3 = 2),
        Nat.cast_zero]

/-- The pencil of the double-zero symbol at `p = 1/2`. -/
private noncomputable def Fex : PowerSeries ℝ :=
  pencilInv (1 / 2 : ℝ) doubleZeroSymbol

private theorem Fex_rec (n : ℕ) (hn : 1 ≤ n) :
    coeff n Fex = (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (j + 1) * doubleZeroSymbol j * coeff (n - j) Fex :=
  pencil_recurrence _ _ _ (pencilDenom_mul_pencilInv _ _) n hn

private theorem Fex_zero : coeff 0 Fex = 1 :=
  pencil_coeff_zero _ _ _ (pencilDenom_mul_pencilInv _ _)

private theorem Fex_one : coeff 1 Fex = 1 := by
  rw [Fex_rec 1 le_rfl, show (Finset.Icc 1 1 : Finset ℕ) = {1} from rfl]
  norm_num [doubleZeroSymbol, Fex_zero]

private theorem Fex_two : coeff 2 Fex = 1 / 2 := by
  rw [Fex_rec 2 (by norm_num), show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} from rfl]
  norm_num [doubleZeroSymbol, Fex_zero, Fex_one]

private theorem Fex_three : coeff 3 Fex = 0 := by
  rw [Fex_rec 3 (by norm_num),
    show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} from rfl]
  norm_num [doubleZeroSymbol, Fex_zero, Fex_one, Fex_two]

/-- `B_4(1/2) = -1/4`: the pencil coefficient is negative.  The recurrence
`B_n = p(2B_{n-1} - B_{n-2})` at `p = 1/2` runs `1, 1, 1/2, 0, -1/4`. -/
theorem Fex_four : coeff 4 Fex = -(1 / 4) := by
  rw [Fex_rec 4 (by norm_num),
    show (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} from rfl]
  norm_num [doubleZeroSymbol, Fex_zero, Fex_one, Fex_two, Fex_three]

/-- **The finite Pólya-frequency class does not give positive staircase minors.**
At the symbol of `f(t) = (1-t)²`, rank `k = 1`, size `n = 4` and `p = 1/2`, the
staircase minor is `B_4(1/2) = -1/4 < 0`.

So `SincInputs.Dpr_pos` cannot be weakened to "finite Pólya-frequency symbol and
arbitrary `p > 0`": the paper's hypotheses — infinitely many zeros, and `p` at
the hard edge above every parameter zero — are both load-bearing.  The
reduction that *is* available is `staircaseMinor_pos_of_roots_lt`. -/
theorem not_staircase_pos_of_isFinitePF :
    ¬ ∀ (d : ℕ → ℝ), IsFinitePF d → ∀ p : ℝ, 0 < p → ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      0 < staircaseMinor p d k n := by
  intro h
  have hpos := h doubleZeroSymbol isFinitePF_doubleZeroSymbol (1 / 2) (by norm_num)
    1 4 le_rfl (by norm_num)
  rw [staircaseMinor_one, show pencilInv (1 / 2 : ℝ) doubleZeroSymbol = Fex from rfl,
    Fex_four] at hpos
  norm_num at hpos

end EdreiClass
