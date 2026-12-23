/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.ClusterRatio
import ExtSinc.InfiniteLevels
import ExtSinc.ClusterWiring

/-!
# The cluster machinery at the paper's own symbol

`ClusterSupply` and `ClusterRatio` prove `eq:exterior-determinant-asymptotic` over an abstract
pencil symbol `H`: a zero count for `H - 1/p` on a disk, a zero-free inner disk, distinct nodes,
and a coefficient hypothesis tying `H` to the sequence `d` that `staircaseMinor` is built from.
`LevelCountExact` proves the zero count for the paper's symbol.  This module is the join, and it
is the instantiation the three consumers of §7, §8 and §9 were waiting on.

Three identifications do the work, and none of them is a choice:

* **`H = 1 - f`.**  `eq:GF-intro` writes `F_p = 1/(1-p+pf)`, and `1-p+pf = 1-p(1-f)`, so the
  paper's `h = 1-f` is exactly the `H` for which the resolvent is `(1-pH)^{-1}`.
* **`d` is the coefficient sequence of `f(-t)`**, which is the Pólya-frequency sequence
  `eq:product-intro` names.  `hSeries` carries the alternation `(-1)^{j+1}d_j`, so with
  `d_j = (-1)^j c_j` it reads `-c_j`, and `-c_j` is what `1-f` has at every `j ≥ 1`.  The
  normalization `f(0) = 1` is what makes the two agree at `j = 0` as well, both being zero.
* **The level is `w = 1 - 1/p`**, so `H - 1/p = -(f - w)` and the level count transfers to the
  pencil by a sign on the cofactor.  On the paper's regime `0 < p < 1` this is `w < 0`, and
  conversely a negative level names the parameter `p = (1-w)^{-1}` in `(0,1)`.

The zero-free inner disk is then not an assumption but a consequence: `f(0) = 1` and `w < 0`, so
continuity keeps `f` off the level on a disk about the origin.  What stays a hypothesis is that
the nodes are **distinct** — the paper assumes it too, and `ClusterWiring` shows it is the same
statement as simplicity of the solutions, so it cannot be derived from the count alone.  At rank
one there is nothing to assume: one node is trivially distinct from itself and trivially on a
circle, so `B_n(p)` gets the asymptotic and its decay outright.

## Main results

* `pencilSymbol`, `symbolCoeff` — the paper's `h = 1-f` and the coefficients of `f(-t)`.
* `taylorCoeff_pencilSymbol` — **the coefficient hypothesis, discharged**.
* `Shields.FactoredOn.neg`, `factoredOn_pencilSymbol` — the level count, transferred to the pencil.
* `exists_inner_zeroFree` — the zero-free inner disk, from `f(0) = 1` and a negative level.
* `exists_asymptotic_lpSymbol` — **the asymptotic at the paper's symbol**, over the level count
  and distinctness.
* `exists_geometric_asymptotic_lpSymbol` — with `q < 1` when the cluster is on one circle.
* `exists_geometric_asymptotic_rankOne` — **rank one, with nothing left to assume**: the scalar
  level `B_n(p)` of `eq:staircase-intro`.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Set Topology

namespace ExtSinc

variable {γ : ℝ} {x : ℕ → ℝ}

/-! ### The pencil symbol and its coefficients -/

/-- The paper's `h = 1 - f`, the symbol for which the resolvent of `eq:GF-intro` is
`(1 - p h)^{-1}`. -/
noncomputable def pencilSymbol (γ : ℝ) (x : ℕ → ℝ) : ℂ → ℂ :=
  fun t => 1 - lpSymbol γ x t

/-- The coefficient sequence of `f(-t)`, which `eq:product-intro` names as the Pólya-frequency
sequence and which `staircaseMinor` is built from. -/
noncomputable def symbolCoeff (γ : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℂ :=
  (-1) ^ j * taylorCoeff (lpSymbol γ x) j

/-- **The coefficient hypothesis of `ClusterSupply`, discharged at the paper's symbol.**  The
alternation `hSeries` carries and the alternation between `f` and `f(-t)` cancel, leaving `-c_j`
on both sides; at `j = 0` both vanish, which is where `f(0) = 1` enters. -/
theorem taylorCoeff_pencilSymbol (j : ℕ) :
    taylorCoeff (pencilSymbol γ x) j = PowerSeries.coeff j (hSeries (symbolCoeff γ x)) := by
  have hfun : pencilSymbol γ x = fun z => 1 - 1 * lpSymbol γ x z := by
    funext z; rw [pencilSymbol, one_mul]
  rw [hfun, taylorCoeff_one_sub_const_mul, coeff_hSeries]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, lpSymbol_zero, sub_self]
  · rw [ite_eq_right hj.ne', ite_eq_right hj.ne', symbolCoeff, one_mul, ← mul_assoc,
      show ((-1 : ℂ)) ^ (j + 1) * (-1) ^ j = -1 from by
        rw [← pow_add, show j + 1 + j = 2 * j + 1 from by ring, pow_succ, pow_mul]; norm_num,
      neg_one_mul]

/-! ### The level count, transferred to the pencil -/

/-- A factorization of `F` is one of `-F`, with the sign on the cofactor. -/
theorem _root_.Shields.FactoredOn.neg {F : ℂ → ℂ} {c : ℂ} {R : ℝ} {n : ℕ} {a : ℕ → ℂ} {G : ℂ → ℂ}
    (h : FactoredOn F c R n a G) : FactoredOn (fun z => -F z) c R n a (fun z => -G z) where
  mem_ball := h.mem_ball
  analytic := h.analytic.neg
  ne_zero := fun z hz => neg_ne_zero.mpr (h.ne_zero z hz)
  eq := fun z => by rw [h.eq z]; ring

/-- **The level count is a zero count for the pencil.**  `h - 1/p = -(f - w)` at `w = 1 - 1/p`,
so the two differ by a sign and the nodes are the same points. -/
theorem factoredOn_pencilSymbol {w : ℝ} {r : ℝ} {n : ℕ} {b : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (levelFn γ x w) 0 r n b G) :
    FactoredOn (fun t => pencilSymbol γ x t - (((1 - w : ℝ) : ℂ))) 0 r n b (fun z => -G z) := by
  refine hfac.neg.congr fun z => ?_
  simp only [pencilSymbol, levelFn, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-! ### The zero-free inner disk -/

/-- **The origin is off a negative level, and stays off it on a disk.**  `f(0) = 1`, so
continuity gives a radius below which `f` never reaches `w < 0`. -/
theorem exists_inner_zeroFree (h : IsLPData γ x) {w : ℝ} (hw : w < 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : ℂ, ‖t‖ ≤ ρ → lpSymbol γ x t ≠ ((w : ℝ) : ℂ) := by
  have hne : lpSymbol γ x 0 ≠ ((w : ℝ) : ℂ) := by
    rw [lpSymbol_zero]
    intro hcon
    have : (1 : ℝ) = w := by exact_mod_cast hcon
    linarith
  have hcont : ContinuousAt (lpSymbol γ x) 0 := (differentiable_lpSymbol h).continuous.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), lpSymbol γ x t ≠ ((w : ℝ) : ℂ) :=
    hcont.eventually_ne hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε / 2, by positivity, fun t ht => hball ?_⟩
  rw [Complex.dist_eq, sub_zero]
  exact lt_of_le_of_lt ht (by linarith)

/-! ### The asymptotic at the paper's symbol -/

/-- The parameter `p = (1-w)^{-1}` named by a negative level is nonzero; on `w < 0` it lies in
`(0,1)`, which is `eq:GF-intro`'s regime. -/
theorem param_ne_zero {w : ℝ} (hw : w < 0) : ((((1 - w : ℝ) : ℂ))⁻¹) ≠ 0 := by
  refine inv_ne_zero fun hcon => ?_
  have : (1 : ℝ) - w = 0 := by exact_mod_cast hcon
  linarith

/-- The three inputs `ClusterSupply` takes, assembled at the paper's symbol from the level count
alone: an inner radius below which the pencil misses the level, the transferred factorization, and
the positivity of the outer radius. -/
private theorem pencil_inputs (h : IsLPData γ x) {w : ℝ} (hw : w < 0) {R : ℝ} {k : ℕ}
    (hk : 0 < k) {b : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (levelFn γ x w) 0 R k b G) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
      FactoredOn (fun t => pencilSymbol γ x t - ((((1 - w : ℝ) : ℂ))⁻¹)⁻¹) 0 R k b
        (fun z => -G z) ∧
      ∀ t : ℂ, ‖t‖ ≤ ρ → pencilSymbol γ x t ≠ ((((1 - w : ℝ) : ℂ))⁻¹)⁻¹ := by
  obtain ⟨ρ, hρ, hfree⟩ := exists_inner_zeroFree h hw
  have hpinv : ((((1 - w : ℝ) : ℂ))⁻¹)⁻¹ = ((1 - w : ℝ) : ℂ) := inv_inv _
  have hR : 0 < R := by
    have hb := hfac.mem_ball 0 hk
    simp only [Metric.mem_ball, Complex.dist_eq, sub_zero] at hb
    exact lt_of_le_of_lt (norm_nonneg (b 0)) hb
  refine ⟨min ρ R, lt_min hρ hR, min_le_right _ _,
    by rw [hpinv]; exact factoredOn_pencilSymbol hfac,
    fun t ht hcon => hfree t (le_trans ht (min_le_left _ _)) ?_⟩
  rw [hpinv, pencilSymbol] at hcon
  have hval : ((1 : ℂ)) - lpSymbol γ x t = 1 - ((w : ℝ) : ℂ) := by
    rw [hcon, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination -hval

/-- **`eq:exterior-determinant-asymptotic` at the paper's own symbol.**  Every hypothesis of
`ClusterSupply` is supplied from the level count except distinctness of the nodes, which is what
the paper assumes as well. -/
theorem exists_asymptotic_lpSymbol (h : IsLPData γ x) {w : ℝ} (hw : w < 0) {R : ℝ} {k : ℕ}
    (hk : 0 < k) {b : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (levelFn γ x w) 0 R k b G)
    (hinj : Function.Injective fun i : Fin k => b i) :
    ∃ s₀ s K : ℝ, 0 < s₀ ∧ s₀ ≤ s ∧ s < R ∧ 0 ≤ K ∧
      (∃ i : Fin k, s₀ = ‖b i‖) ∧ (∃ i : Fin k, s = ‖b i‖) ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor (((1 - w : ℝ) : ℂ))⁻¹ (symbolCoeff γ x) k n
            - exteriorAmplitude (((1 - w : ℝ) : ℂ))⁻¹ (fun i : Fin k => b i)
                (fun i : Fin k => -deriv (pencilSymbol γ x) (b i))
                * (∏ i : Fin k, b i) ^ (-(n : ℤ))‖
          ≤ K * ((s / s₀) ^ k * (s₀ / R)) ^ n * ‖(∏ i : Fin k, b i) ^ (-(n : ℤ))‖ := by
  obtain ⟨ρ, hρ, hρR, hfacP, hinner⟩ := pencil_inputs h hw hk hfac
  exact eventually_norm_staircaseMinor_sub_amplitude_le hk hρ hρR (param_ne_zero hw)
    ((differentiable_const 1).sub (differentiable_lpSymbol h)) taylorCoeff_pencilSymbol
    hfacP hinner hinj

/-! ### Geometric decay, and the scalar level -/

/-- **The asymptotic decays, at the paper's symbol.**  A cluster whose nodes share a modulus --
a single solution, or `RankPlacement`'s conjugate pair -- makes `q < 1` automatic, so this is
`eq:exterior-determinant-asymptotic` as a decay statement rather than a bound by a ratio still to
be checked. -/
theorem exists_geometric_asymptotic_lpSymbol (h : IsLPData γ x) {w : ℝ} (hw : w < 0) {R : ℝ}
    {k : ℕ} (hk : 0 < k) {b : ℕ → ℂ} {G : ℂ → ℂ}
    (hfac : FactoredOn (levelFn γ x w) 0 R k b G)
    (hinj : Function.Injective fun i : Fin k => b i)
    (hsame : ∀ i j : Fin k, ‖b i‖ = ‖b j‖) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor (((1 - w : ℝ) : ℂ))⁻¹ (symbolCoeff γ x) k n
            - exteriorAmplitude (((1 - w : ℝ) : ℂ))⁻¹ (fun i : Fin k => b i)
                (fun i : Fin k => -deriv (pencilSymbol γ x) (b i))
                * (∏ i : Fin k, b i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin k, b i) ^ (-(n : ℤ))‖ := by
  obtain ⟨ρ, hρ, hρR, hfacP, hinner⟩ := pencil_inputs h hw hk hfac
  exact eventually_norm_staircaseMinor_sub_amplitude_le_of_equal_moduli hk hρ hρR
    (param_ne_zero hw) ((differentiable_const 1).sub (differentiable_lpSymbol h))
    taylorCoeff_pencilSymbol hfacP hinner hinj hsame

/-- **The scalar level `B_n(p)` of `eq:staircase-intro`, with nothing left to assume.**  At rank
one the cluster is a single node, so distinctness and the shared modulus are both vacuous and the
level count is the whole input: `D_{n,1}(p) = B_n(p)` obeys `eq:exterior-determinant-asymptotic`
with a ratio strictly below `1`. -/
theorem exists_geometric_asymptotic_rankOne (h : IsLPData γ x) {w : ℝ} (hw : w < 0) {R : ℝ}
    {b : ℕ → ℂ} {G : ℂ → ℂ} (hfac : FactoredOn (levelFn γ x w) 0 R 1 b G) :
    ∃ q K : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor (((1 - w : ℝ) : ℂ))⁻¹ (symbolCoeff γ x) 1 n
            - exteriorAmplitude (((1 - w : ℝ) : ℂ))⁻¹ (fun i : Fin 1 => b i)
                (fun i : Fin 1 => -deriv (pencilSymbol γ x) (b i))
                * (∏ i : Fin 1, b i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin 1, b i) ^ (-(n : ℤ))‖ :=
  exists_geometric_asymptotic_lpSymbol h hw one_pos hfac
    (fun i j _ => Subsingleton.elim i j) (fun i j => by rw [Subsingleton.elim i j])

/-- **The whole chain, from the level count to geometric decay of the scalar coefficient.**
`LevelCountExact` delivers `ZeroCountOn` for the paper's symbol; this turns it into
`eq:exterior-determinant-asymptotic` on `B_n(p) = D_{n,1}(p)` with a ratio strictly below `1`,
and names the solution the leading term is built on.  Nothing beyond the count and the paper's
own regime `w < 0` is assumed. -/
theorem exists_geometric_asymptotic_rankOne_of_count (h : IsLPData γ x) {w : ℝ} (hw : w < 0)
    {R : ℝ} (hcount : ZeroCountOn (levelFn γ x w) R 1) :
    ∃ (b : ℕ → ℂ) (q K : ℝ), lpSymbol γ x (b 0) = ((w : ℝ) : ℂ) ∧ ‖b 0‖ < R ∧
      0 ≤ q ∧ q < 1 ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop,
        ‖staircaseMinor (((1 - w : ℝ) : ℂ))⁻¹ (symbolCoeff γ x) 1 n
            - exteriorAmplitude (((1 - w : ℝ) : ℂ))⁻¹ (fun i : Fin 1 => b i)
                (fun i : Fin 1 => -deriv (pencilSymbol γ x) (b i))
                * (∏ i : Fin 1, b i) ^ (-(n : ℤ))‖
          ≤ K * q ^ n * ‖(∏ i : Fin 1, b i) ^ (-(n : ℤ))‖ := by
  obtain ⟨r, b, H, hr, hrR, hfac, -⟩ := hcount
  obtain ⟨q, K, hq0, hq1, hK, hbd⟩ := exists_geometric_asymptotic_rankOne h hw hfac
  have hroot : levelFn γ x w (b 0) = 0 := by
    rw [hfac.eq (b 0), Finset.prod_range_one, sub_self, zero_mul]
  have hin : ‖b 0‖ < r := by
    have := hfac.mem_ball 0 one_pos
    simpa [Complex.dist_eq] using this
  exact ⟨b, q, K, (levelFn_eq_zero_iff w (b 0)).mp hroot, lt_trans hin hrR, hq0, hq1, hK, hbd⟩

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.taylorCoeff_pencilSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms taylorCoeff_pencilSymbol

/--
info: 'ExtSinc.factoredOn_pencilSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms factoredOn_pencilSymbol

/--
info: 'ExtSinc.exists_inner_zeroFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_inner_zeroFree

/--
info: 'ExtSinc.exists_asymptotic_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_asymptotic_lpSymbol

/--
info: 'ExtSinc.exists_geometric_asymptotic_lpSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_geometric_asymptotic_lpSymbol

/--
info: 'ExtSinc.exists_geometric_asymptotic_rankOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_geometric_asymptotic_rankOne

/--
info: 'ExtSinc.exists_geometric_asymptotic_rankOne_of_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exists_geometric_asymptotic_rankOne_of_count

end ExtSinc
