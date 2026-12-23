import EdreiRecon.PolyaFrequency
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Padé reconstruction under a degree bound

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `prop:app-Pade`), and §4.6 (`subsec:scalar-finitecert`).

Three separate statements are proved.

* **Finite determination.**  If two normalized rational functions `P/Q` and
  `P̃/Q̃` obey `deg P + deg Q ≤ N` and `deg P̃ + deg Q̃ ≤ N` and their power-series
  expansions agree in every coefficient of index at most `2N`, then
  `P * Q̃ = P̃ * Q`.  With `P`, `Q` coprime and `P̃`, `Q̃` coprime, and all four
  polynomials normalized to value `1` at the origin, this pins the
  representatives exactly: `P = P̃` and `Q = Q̃`.

* **Root-location test.**  Over `ℝ`, a polynomial `P` with `P(0) = 1` is a
  product `∏ (1 + α_i X)` with every `α_i > 0` if and only if `P` splits over `ℝ`
  with every root negative; dually `Q = ∏ (1 - β_j X)` with every `β_j > 0` if and
  only if `Q` splits over `ℝ` with every root positive.  Splitting over `ℝ` is
  restated as the complex condition "every root is real" over `ℂ`.

* **Rank bound.**  `deg P + deg Q = a + b ≤ 2 max(a, b)`, the total-degree bound
  implied by a bound on the rational rank.

`prop:app-Pade` also asserts that a normalized rational generating function lies
in the Schoenberg--Edrei spectral image *precisely when* it admits the
factorization above.  That equivalence is the Aissen--Schoenberg--Whitney--Edrei
classification, quoted by the paper from `Aissen1952` and `Edrei1953`.  **Half of
it is now proved rather than quoted.**  `coeff_prod_rootFactors` identifies the
coefficients of a factored numerator `∏(1 + α X)` with `EdreiRecon.listSeq` -- the
polynomial product recursion is the convolution recursion -- and
`isTN_toeplitzMat_of_factored_num` then reads off `EdreiRecon.PolyaFrequency` that
its Toeplitz matrix is totally nonnegative.  Total nonnegativity is condition (2)
of `thm:Hausdorff-Toeplitz`, so for a *polynomial* symbol the factored form gives
membership in (2) outright; only `(2) ⟹ (1)`, the Edrei direction, stays outside
the formal development.

The denominator half is bridged too, through `PowerSeries` rather than through index
manipulation: `EdreiRecon.mk_convCoeff` says `PowerSeries.mk` carries the Cauchy convolution
to multiplication, so the convolution algebra is the ring structure of `R⟦X⟧`, and
`EdreiRecon.powerSeries_edreiSeq` states the expansion division-free as `Q · D = P`.
`isTN_toeplitzMat_of_isSEFactored` is the result: a factored `P/Q` has a coefficient sequence
expanding it whose Toeplitz matrix is totally nonnegative.

Sorry-free.
-/

namespace EdreiRecon

open scoped Polynomial PowerSeries

/-! ### Finite determination of a rational function from `2N + 1` coefficients -/

section Pade

variable {K : Type*} [Field K]

/-- `P · Q⁻¹` is the unique power series `D` with `D · Q = P`, so the hypothesis
`D̂_μ = P/Q` of `prop:app-Pade` and the series `P · Q⁻¹` name the same object.
The normalization `Q(0) = 1` is what makes `Q` invertible in `K⟦X⟧`. -/
theorem eq_mul_inv_iff {P Q : K[X]} {D : K⟦X⟧} (hQ0 : Q.eval 0 = 1) :
    D = (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ ↔ D * (Q : K⟦X⟧) = (P : K⟦X⟧) := by
  have hcQ : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hQ0]
    exact one_ne_zero
  constructor
  · rintro rfl
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hcQ, mul_one]
  · intro h
    rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ hcQ, mul_one]

/-- The Taylor coefficients of `P/Q` through degree `2N` determine the rational
function, given a bound `N` on each total degree: the cross products agree.

This is the first sentence of `prop:app-Pade`.  The hypothesis is stated on the
power series `P · Q⁻¹`, which is the paper's `D̂_μ = P/Q` verbatim: `Q(0) = 1`
makes `Q` a unit of `K⟦X⟧`, so `P · Q⁻¹` is the Taylor expansion of the rational
function and `PowerSeries.coeff n` of it is the paper's `d̂_n`.  The
cleared-denominator form `coeff n (P · Q̃) = coeff n (P̃ · Q)` is equivalent here
but is a statement about a different object, so the series form is used.

Normalization of the numerators is not needed for this step and is not assumed. -/
theorem pade_unique {N : ℕ} {P Q Pt Qt : K[X]}
    (hQ0 : Q.eval 0 = 1) (hQt0 : Qt.eval 0 = 1)
    (hdeg : P.natDegree + Q.natDegree ≤ N)
    (hdegt : Pt.natDegree + Qt.natDegree ≤ N)
    (hagree : ∀ n ≤ 2 * N,
        PowerSeries.coeff n ((P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹)
      = PowerSeries.coeff n ((Pt : K⟦X⟧) * (Qt : K⟦X⟧)⁻¹)) :
    P * Qt = Pt * Q := by
  have hcQ : PowerSeries.constantCoeff (Q : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hQ0]
    exact one_ne_zero
  have hcQt : PowerSeries.constantCoeff (Qt : K⟦X⟧) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hQt0]
    exact one_ne_zero
  have h1 : (Q : K⟦X⟧)⁻¹ * (Q : K⟦X⟧) = 1 := PowerSeries.inv_mul_cancel _ hcQ
  have h2 : (Qt : K⟦X⟧)⁻¹ * (Qt : K⟦X⟧) = 1 := PowerSeries.inv_mul_cancel _ hcQt
  set g : K⟦X⟧ := (P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹ - (Pt : K⟦X⟧) * (Qt : K⟦X⟧)⁻¹ with hg_def
  have hgvanish : ∀ m, m < 2 * N + 1 → PowerSeries.coeff m g = 0 := by
    intro m hm
    rw [hg_def, map_sub, hagree m (by omega), sub_self]
  have hdvd : (PowerSeries.X : K⟦X⟧) ^ (2 * N + 1) ∣ g :=
    PowerSeries.X_pow_dvd_iff.mpr hgvanish
  have hclear : g * ((Q : K⟦X⟧) * (Qt : K⟦X⟧))
      = (P : K⟦X⟧) * (Qt : K⟦X⟧) - (Pt : K⟦X⟧) * (Q : K⟦X⟧) := by
    rw [hg_def]
    linear_combination ((P : K⟦X⟧) * (Qt : K⟦X⟧)) * h1 - ((Pt : K⟦X⟧) * (Q : K⟦X⟧)) * h2
  have hdvd2 : (PowerSeries.X : K⟦X⟧) ^ (2 * N + 1) ∣ ((P * Qt - Pt * Q : K[X]) : K⟦X⟧) := by
    push_cast
    rw [← hclear]
    exact hdvd.mul_right _
  have hcoeff : ∀ m, m < 2 * N + 1 → (P * Qt - Pt * Q).coeff m = 0 := by
    intro m hm
    have := PowerSeries.X_pow_dvd_iff.mp hdvd2 m hm
    rwa [Polynomial.coeff_coe] at this
  have hPN : P.natDegree ≤ N := le_trans (Nat.le_add_right _ _) hdeg
  have hQtN : Qt.natDegree ≤ N := le_trans (Nat.le_add_left _ _) hdegt
  have hPtN : Pt.natDegree ≤ N := le_trans (Nat.le_add_right _ _) hdegt
  have hQN : Q.natDegree ≤ N := le_trans (Nat.le_add_left _ _) hdeg
  have hdeg2 : (P * Qt - Pt * Q).natDegree ≤ 2 * N := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans Polynomial.natDegree_mul_le (by omega)
    · exact le_trans Polynomial.natDegree_mul_le (by omega)
  have hzero : P * Qt - Pt * Q = 0 := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_zero]
    rcases lt_or_ge m (2 * N + 1) with h | h
    · exact hcoeff m h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact sub_eq_zero.mp hzero

/-- A polynomial that is a unit and takes the value `1` at the origin is `1`. -/
private theorem eq_one_of_isUnit_of_eval_zero {u : K[X]} (hu : IsUnit u) (h0 : u.eval 0 = 1) :
    u = 1 := by
  have := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
  rw [Polynomial.coeff_zero_eq_eval_zero, h0, map_one] at this
  exact this

/-- Two normalized coprime representations of the same rational function are
equal.  With `pade_unique` this is the uniqueness assertion of `prop:app-Pade`:
`d̂_0, …, d̂_{2N}` determine `P/Q`, and the minimal coprime representation is
determined term by term. -/
theorem pade_eq_of_coprime {P Q Pt Qt : K[X]}
    (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hPt0 : Pt.eval 0 = 1) (hQt0 : Qt.eval 0 = 1)
    (hcop : IsCoprime P Q) (hcopt : IsCoprime Pt Qt)
    (hcross : P * Qt = Pt * Q) :
    P = Pt ∧ Q = Qt := by
  have hPPt : P ∣ Pt := hcop.dvd_of_dvd_mul_right ⟨Qt, hcross.symm⟩
  have hPtP : Pt ∣ P := hcopt.dvd_of_dvd_mul_right ⟨Q, hcross⟩
  have hQQt : Q ∣ Qt := (hcop.symm).dvd_of_dvd_mul_left ⟨Pt, by rw [hcross, mul_comm]⟩
  have hQtQ : Qt ∣ Q := (hcopt.symm).dvd_of_dvd_mul_left ⟨P, by rw [← hcross, mul_comm]⟩
  constructor
  · obtain ⟨u, hu⟩ := associated_of_dvd_dvd hPPt hPtP
    have hval : ((u : K[X])).eval 0 = 1 := by
      have := congrArg (Polynomial.eval 0) hu
      rw [Polynomial.eval_mul, hP0, one_mul, hPt0] at this
      exact this
    rw [eq_one_of_isUnit_of_eval_zero u.isUnit hval, mul_one] at hu
    exact hu
  · obtain ⟨u, hu⟩ := associated_of_dvd_dvd hQQt hQtQ
    have hval : ((u : K[X])).eval 0 = 1 := by
      have := congrArg (Polynomial.eval 0) hu
      rw [Polynomial.eval_mul, hQ0, one_mul, hQt0] at this
      exact this
    rw [eq_one_of_isUnit_of_eval_zero u.isUnit hval, mul_one] at hu
    exact hu

/-- `prop:app-Pade`, first sentence, in full: the coefficients `d̂_0, …, d̂_{2N}`
of a normalized coprime rational function of total degree at most `N` determine
its numerator and denominator. -/
theorem pade_reconstruction {N : ℕ} {P Q Pt Qt : K[X]}
    (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1)
    (hPt0 : Pt.eval 0 = 1) (hQt0 : Qt.eval 0 = 1)
    (hdeg : P.natDegree + Q.natDegree ≤ N)
    (hdegt : Pt.natDegree + Qt.natDegree ≤ N)
    (hcop : IsCoprime P Q) (hcopt : IsCoprime Pt Qt)
    (hagree : ∀ n ≤ 2 * N,
        PowerSeries.coeff n ((P : K⟦X⟧) * (Q : K⟦X⟧)⁻¹)
      = PowerSeries.coeff n ((Pt : K⟦X⟧) * (Qt : K⟦X⟧)⁻¹)) :
    P = Pt ∧ Q = Qt :=
  pade_eq_of_coprime hP0 hQ0 hPt0 hQt0 hcop hcopt
    (pade_unique hQ0 hQt0 hdeg hdegt hagree)

end Pade

/-! ### The root-location test -/

section RootLocation

open Polynomial

/-- `1 + a X = a (X + a⁻¹)`, the linear factor of `prop:app-Pade` written with its
root exposed. -/
private theorem one_add_C_mul_X_eq {a : ℝ} (ha : a ≠ 0) :
    (1 + C a * X : ℝ[X]) = C a * (X - C (-a⁻¹)) := by
  rw [mul_sub, map_neg, mul_neg, ← C_mul, mul_inv_cancel₀ ha, map_one]
  ring

/-- The same factor with the root in front: `X - x = (-x) (1 + (-x⁻¹) X)`. -/
private theorem X_sub_C_eq {a : ℝ} (ha : a ≠ 0) :
    (X - C a : ℝ[X]) = C (-a) * (1 + C (-a⁻¹) * X) := by
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul, show -a * -a⁻¹ = 1 by field_simp, map_one, one_mul,
    map_neg]
  ring

private theorem one_add_C_mul_X_ne_zero (a : ℝ) : (1 + C a * X : ℝ[X]) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℝ)) h
  simp at this

private theorem zero_notMem_map_one_add (α : Multiset ℝ) :
    (0 : ℝ[X]) ∉ α.map fun a => 1 + C a * X := by
  intro hmem
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hmem
  exact one_add_C_mul_X_ne_zero a ha

/-- The roots of `∏ (1 + α_i X)`, with multiplicity, are the `-α_i⁻¹`. -/
theorem roots_prod_one_add {α : Multiset ℝ} (hα : ∀ a ∈ α, a ≠ 0) :
    ((α.map fun a => 1 + C a * X).prod).roots = α.map fun a => -a⁻¹ := by
  rw [Polynomial.roots_multiset_prod _ (zero_notMem_map_one_add α), Multiset.bind_map]
  have hfun : ∀ a ∈ α, ((1 + C a * X : ℝ[X])).roots = ({-a⁻¹} : Multiset ℝ) := by
    intro a ha
    rw [one_add_C_mul_X_eq (hα a ha), Polynomial.roots_C_mul _ (hα a ha),
      Polynomial.roots_X_sub_C]
  rw [Multiset.bind_congr hfun, Multiset.bind_singleton]

/-- The degree of `∏ (1 + α_i X)` is the number of factors. -/
theorem natDegree_prod_one_add {α : Multiset ℝ} (hα : ∀ a ∈ α, a ≠ 0) :
    ((α.map fun a => 1 + C a * X).prod).natDegree = Multiset.card α := by
  rw [Polynomial.natDegree_multiset_prod _ (zero_notMem_map_one_add α), Multiset.map_map]
  have hfun : ∀ a ∈ α, (Polynomial.natDegree ∘ fun a : ℝ => 1 + C a * X) a = 1 := by
    intro a ha
    simp only [Function.comp_apply]
    rw [one_add_C_mul_X_eq (hα a ha), Polynomial.natDegree_C_mul (hα a ha),
      Polynomial.natDegree_X_sub_C]
  rw [Multiset.map_congr rfl hfun]
  simp

/-- A normalized real polynomial that splits over `ℝ` is the product of the
factors `1 + α X` indexed by its roots, with `α = -x⁻¹`. -/
theorem eq_prod_one_add_of_splits {P : ℝ[X]} (hP0 : P.eval 0 = 1)
    (hsplit : Multiset.card P.roots = P.natDegree) :
    P = ((P.roots.map fun x => -x⁻¹).map fun a => 1 + C a * X).prod := by
  have hP : P ≠ 0 := fun h => by simp [h] at hP0
  have hroot0 : ∀ x ∈ P.roots, x ≠ 0 := by
    intro x hx hx0
    subst hx0
    have h := (Polynomial.mem_roots hP).mp hx
    rw [Polynomial.IsRoot.def, hP0] at h
    exact one_ne_zero h
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit
  rw [Multiset.map_map]
  have hcomp : ((fun a : ℝ => 1 + C a * X) ∘ fun x : ℝ => -x⁻¹)
      = fun a : ℝ => 1 + C (-a⁻¹) * X := rfl
  rw [hcomp]
  have hGeval : ((P.roots.map fun a => 1 + C (-a⁻¹) * X).prod).eval 0 = 1 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hy
    simp
  have hsplit2 : (P.roots.map fun a => X - C a).prod
      = (P.roots.map fun a => C (-a)).prod
        * (P.roots.map fun a => 1 + C (-a⁻¹) * X).prod := by
    rw [← Multiset.prod_map_mul]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ha => X_sub_C_eq (hroot0 a ha))
  have hC : (P.roots.map fun a => C (-a)).prod = C ((P.roots.map fun a => -a).prod) := by
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  have hPeq : P = C (P.leadingCoeff * (P.roots.map fun a => -a).prod)
      * (P.roots.map fun a => 1 + C (-a⁻¹) * X).prod := by
    rw [map_mul, mul_assoc, ← hC, ← hsplit2, hfac]
  have hc : P.leadingCoeff * (P.roots.map fun a => -a).prod = 1 := by
    have h := congrArg (Polynomial.eval (0 : ℝ)) hPeq
    rwa [hP0, Polynomial.eval_mul, Polynomial.eval_C, hGeval, mul_one, eq_comm] at h
  conv_lhs => rw [hPeq]
  rw [hc, map_one, one_mul]

/-- The paper's numerator test: a normalized real polynomial factors as
`∏ (1 + α_i X)` with every `α_i > 0` exactly when it splits over `ℝ` with every
root negative. -/
theorem exists_prod_one_add_iff {P : ℝ[X]} (hP0 : P.eval 0 = 1) :
    (∃ α : Multiset ℝ, (∀ a ∈ α, 0 < a) ∧ P = (α.map fun a => 1 + C a * X).prod)
      ↔ Multiset.card P.roots = P.natDegree ∧ ∀ x ∈ P.roots, x < 0 := by
  constructor
  · rintro ⟨α, hα, rfl⟩
    have hα0 : ∀ a ∈ α, a ≠ 0 := fun a ha => (hα a ha).ne'
    rw [roots_prod_one_add hα0, natDegree_prod_one_add hα0, Multiset.card_map]
    refine ⟨rfl, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have := inv_pos.mpr (hα a ha)
    linarith
  · rintro ⟨hsplit, hneg⟩
    refine ⟨P.roots.map fun x => -x⁻¹, ?_, eq_prod_one_add_of_splits hP0 hsplit⟩
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    have := inv_lt_zero'.mpr (hneg x hx)
    linarith

/-- The paper's denominator test: a normalized real polynomial factors as
`∏ (1 - β_j X)` with every `β_j > 0` exactly when it splits over `ℝ` with every
root positive. -/
theorem exists_prod_one_sub_iff {Q : ℝ[X]} (hQ0 : Q.eval 0 = 1) :
    (∃ β : Multiset ℝ, (∀ b ∈ β, 0 < b) ∧ Q = (β.map fun b => 1 - C b * X).prod)
      ↔ Multiset.card Q.roots = Q.natDegree ∧ ∀ x ∈ Q.roots, 0 < x := by
  have hrw : ∀ β : Multiset ℝ,
      (β.map fun b => 1 - C b * X) = ((β.map fun b => -b).map fun a => 1 + C a * X) := by
    intro β
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [sub_eq_add_neg]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    have hβ0 : ∀ a ∈ β.map fun b => -b, a ≠ 0 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      exact neg_ne_zero.mpr (hβ b hb).ne'
    rw [hrw β, roots_prod_one_add hβ0, natDegree_prod_one_add hβ0, Multiset.card_map,
      Multiset.card_map]
    refine ⟨rfl, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    have : (0 : ℝ) < b := hβ b hb
    rw [show -(-b)⁻¹ = b⁻¹ by simp]
    exact inv_pos.mpr this
  · rintro ⟨hsplit, hpos⟩
    refine ⟨Q.roots.map fun x => x⁻¹, ?_, ?_⟩
    · intro b hb
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hb
      exact inv_pos.mpr (hpos x hx)
    · have hcomp : Multiset.map (fun b : ℝ => -b) (Multiset.map (fun x : ℝ => x⁻¹) Q.roots)
          = Multiset.map (fun x : ℝ => -x⁻¹) Q.roots := by
        rw [Multiset.map_map]
        rfl
      rw [hrw, hcomp]
      exact eq_prod_one_add_of_splits hQ0 hsplit

/-- The Schoenberg--Edrei factored form of a normalized rational generating
function `P/Q`: `P = ∏ (1 + α_i X)` and `Q = ∏ (1 - β_j X)` with all `α_i`,
`β_j` positive.

The classification theorem of Aissen--Schoenberg--Whitney and Edrei identifies
this with membership of the underlying measure in the Schoenberg--Edrei spectral
image.  That identification is an input, not proved here. -/
structure IsSEFactored (P Q : ℝ[X]) : Prop where
  /-- The numerator is a product of factors `1 + α X` with `α > 0`. -/
  num : ∃ α : Multiset ℝ, (∀ a ∈ α, 0 < a) ∧ P = (α.map fun a => 1 + C a * X).prod
  /-- The denominator is a product of factors `1 - β X` with `β > 0`. -/
  den : ∃ β : Multiset ℝ, (∀ b ∈ β, 0 < b) ∧ Q = (β.map fun b => 1 - C b * X).prod

/-! ### From the factored numerator to total nonnegativity -/

/-- **The coefficients of `∏_{a ∈ l}(1 + a X)` are `EdreiRecon.listSeq l`.**  Multiplying a
polynomial by `1 + aX` adds `a` times its shift, which is exactly the convolution recursion
`convCoeff_rootSeq_succ`. -/
theorem coeff_prod_rootFactors (l : List ℝ) :
    ∀ k : ℕ, ((l.map fun a => 1 + Polynomial.C a * Polynomial.X).prod).coeff k = listSeq l k := by
  induction l with
  | nil =>
      intro k
      rw [List.map_nil, List.prod_nil, listSeq_nil]
      match k with
      | 0 => simp [rootSeq]
      | (m + 1) => simp [rootSeq, Polynomial.coeff_one]
  | cons a l ih =>
      intro k
      rw [List.map_cons, List.prod_cons, listSeq_cons, add_mul, one_mul, mul_assoc,
        Polynomial.coeff_add, Polynomial.coeff_C_mul]
      match k with
      | 0 => rw [convCoeff_rootSeq_zero, ih 0, Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
      | (m + 1) => rw [convCoeff_rootSeq_succ, ih (m + 1), Polynomial.coeff_X_mul, ih m]

/-- **The Toeplitz matrix of a factored Padé numerator is totally nonnegative.**  This is the
half of `prop:app-Pade`'s membership criterion that does not need the classification: the
factored form `P = ∏(1 + α X)` with every `α > 0` puts `P` in condition (2) of
`thm:Hausdorff-Toeplitz` outright, by `EdreiRecon.isTN_toeplitzMat_listSeq`.  Only the Edrei
direction, that (2) forces the factorization back, stays outside. -/
theorem isTN_toeplitzMat_of_factored_num {P : ℝ[X]} {α : Multiset ℝ}
    (hα : ∀ a ∈ α, 0 < a) (hP : P = (α.map fun a => 1 + Polynomial.C a * Polynomial.X).prod) :
    IsTN (toeplitzMat (extendZ fun k => P.coeff k)) := by
  have hcoe : (α.map fun a => 1 + Polynomial.C a * Polynomial.X).prod
      = (α.toList.map fun a => 1 + Polynomial.C a * Polynomial.X).prod := by
    conv_lhs => rw [← Multiset.coe_toList α]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hlist : P = ((α.toList.map fun a => 1 + Polynomial.C a * Polynomial.X).prod) :=
    hP.trans hcoe
  have hseq : (fun k => P.coeff k) = listSeq α.toList := by
    funext k
    rw [hlist, coeff_prod_rootFactors]
  rw [hseq]
  exact isTN_toeplitzMat_listSeq fun a ha => (hα a (Multiset.mem_toList.mp ha)).le

/-- The same read off `IsSEFactored`, whose numerator clause is exactly this hypothesis. -/
theorem isTN_toeplitzMat_num_of_isSEFactored {P Q : ℝ[X]} (h : IsSEFactored P Q) :
    IsTN (toeplitzMat (extendZ fun k => P.coeff k)) := by
  obtain ⟨α, hα, hP⟩ := h.num
  exact isTN_toeplitzMat_of_factored_num hα hP

/-- **The full membership half of `prop:app-Pade`.**  For a factored `P/Q` there is a
coefficient sequence expanding it -- in the division-free form `Q · D = P`, so no power-series
inverse appears -- and its Toeplitz matrix is totally nonnegative.

That is condition (2) of `thm:Hausdorff-Toeplitz` proved outright for a rational
Schoenberg--Edrei symbol, rather than quoted from the classification.  Only the Edrei
direction, that (2) forces the factorization back, still comes from `Aissen1952` and
`Edrei1953`.  The sequence is `EdreiRecon.edreiSeq` at the two parameter lists, and
`EdreiRecon.powerSeries_edreiSeq` is what identifies it with the expansion. -/
theorem isTN_toeplitzMat_of_isSEFactored {P Q : ℝ[X]} (h : IsSEFactored P Q) :
    ∃ d : ℕ → ℝ, (Q : PowerSeries ℝ) * PowerSeries.mk d = (P : PowerSeries ℝ)
      ∧ IsTN (toeplitzMat (extendZ d)) := by
  obtain ⟨α, hα, hP⟩ := h.num
  obtain ⟨β, hβ, hQ⟩ := h.den
  refine ⟨edreiSeq α.toList β.toList, ?_, isTN_toeplitzMat_edreiSeq
    (fun a ha => (hα a (Multiset.mem_toList.mp ha)).le)
    (fun b hb => (hβ b (Multiset.mem_toList.mp hb)).le)⟩
  have hPl : P = (α.toList.map fun a => 1 + C a * X).prod := by
    rw [hP]; conv_lhs => rw [← Multiset.coe_toList α]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hQl : Q = (β.toList.map fun b => 1 - C b * X).prod := by
    rw [hQ]; conv_lhs => rw [← Multiset.coe_toList β]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have hcoe : ∀ (l : List ℝ) (f : ℝ → ℝ[X]),
      (((l.map f).prod : ℝ[X]) : PowerSeries ℝ)
        = (l.map fun x => ((f x : ℝ[X]) : PowerSeries ℝ)).prod := by
    intro l f
    have h := map_list_prod (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) (l.map f)
    rwa [List.map_map] at h
  rw [hPl, hQl, hcoe, hcoe]
  simpa using powerSeries_edreiSeq α.toList β.toList

/-- The reduction of `prop:app-Pade`'s membership criterion to a root-location
test.  The factored form of a normalized `P/Q` is equivalent to: the numerator
has only real negative zeros and the denominator only real positive zeros.

Combined with the classification theorem this is the paper's second sentence;
the classification itself is not formalized. -/
theorem isSEFactored_iff_roots {P Q : ℝ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1) :
    IsSEFactored P Q ↔
      ((Multiset.card P.roots = P.natDegree ∧ ∀ x ∈ P.roots, x < 0)
        ∧ (Multiset.card Q.roots = Q.natDegree ∧ ∀ x ∈ Q.roots, 0 < x)) := by
  constructor
  · rintro ⟨hnum, hden⟩
    exact ⟨(exists_prod_one_add_iff hP0).mp hnum, (exists_prod_one_sub_iff hQ0).mp hden⟩
  · rintro ⟨hP, hQ⟩
    exact ⟨(exists_prod_one_add_iff hP0).mpr hP, (exists_prod_one_sub_iff hQ0).mpr hQ⟩

end RootLocation

/-! ### Splitting over `ℝ` as a condition on the complex zeros -/

section ComplexRoots

open Polynomial

/-- A real number is a zero of `P` exactly when it is a zero of `P` regarded as a
complex polynomial. -/
private theorem isRoot_map_iff {P : ℝ[X]} {x : ℝ} :
    (P.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) ↔ P.IsRoot x :=
  Polynomial.isRoot_map_iff (algebraMap ℝ ℂ).injective

private theorem card_roots_aux : ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ n → P ≠ 0 →
    (∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, z = (x : ℂ)) →
    Multiset.card P.roots = P.natDegree := by
  intro n
  induction n with
  | zero =>
    intro P hdeg _ _
    have h0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
    have hc : P.roots = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.roots_C]
    rw [hc, h0, Multiset.card_zero]
  | succ n ih =>
    intro P hdeg hP h
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · have hc : P.roots = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.roots_C]
      rw [hc, h0, Multiset.card_zero]
    · have hdegpos : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map]
        exact Polynomial.natDegree_pos_iff_degree_pos.mp h0
      obtain ⟨z, hz⟩ := Complex.exists_root hdegpos
      obtain ⟨x, rfl⟩ := h z hz
      obtain ⟨G, hG⟩ := Polynomial.dvd_iff_isRoot.mpr (isRoot_map_iff.mp hz)
      have hG0 : G ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hG
        exact hP hG
      have hsplit : P.natDegree = 1 + G.natDegree := by
        conv_lhs => rw [hG]
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hG0,
          Polynomial.natDegree_X_sub_C]
      have hdegG : G.natDegree ≤ n := by omega
      have hGroots : ∀ w : ℂ, (G.map (algebraMap ℝ ℂ)).IsRoot w → ∃ y : ℝ, w = (y : ℂ) := by
        intro w hw
        refine h w ?_
        rw [hG, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
          show (G.map (algebraMap ℝ ℂ)).eval w = 0 from hw, mul_zero]
      have hcard := ih G hdegG hG0 hGroots
      conv_lhs => rw [hG]
      rw [Polynomial.roots_mul (by rw [← hG]; exact hP), Polynomial.roots_X_sub_C,
        Multiset.card_add, Multiset.card_singleton, hcard, hsplit]

/-- A nonzero real polynomial all of whose complex zeros are real splits over
`ℝ`.  This is the bridge between "only real zeros", which is a statement about
the zeros in `ℂ`, and `Multiset.card P.roots = P.natDegree`, which is the form
used by the root-location tests. -/
theorem card_roots_eq_natDegree_of_complex_roots_real {P : ℝ[X]} (hP : P ≠ 0)
    (h : ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, z = (x : ℂ)) :
    Multiset.card P.roots = P.natDegree :=
  card_roots_aux P.natDegree P le_rfl hP h

/-- The converse: a real polynomial that splits over `ℝ` has only real complex
zeros. -/
theorem complex_roots_real_of_card_roots_eq_natDegree {P : ℝ[X]} (hP : P ≠ 0)
    (hsplit : Multiset.card P.roots = P.natDegree) :
    ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, z = (x : ℂ) := by
  intro z hz
  have hs : P.Splits := Polynomial.splits_iff_card_roots.mpr hsplit
  have hmap : (P.map (algebraMap ℝ ℂ)).roots = P.roots.map (algebraMap ℝ ℂ) :=
    hs.roots_map_of_injective (algebraMap ℝ ℂ).injective
  have hPne : P.map (algebraMap ℝ ℂ) ≠ 0 := by simpa using hP
  have hmem : z ∈ (P.map (algebraMap ℝ ℂ)).roots := (Polynomial.mem_roots hPne).mpr hz
  rw [hmap] at hmem
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hmem
  exact ⟨x, rfl⟩

/-- "Only real negative zeros", stated over `ℂ`, is exactly the numerator
condition of `prop:app-Pade`. -/
theorem exists_prod_one_add_iff_complex {P : ℝ[X]} (hP0 : P.eval 0 = 1) :
    (∃ α : Multiset ℝ, (∀ a ∈ α, 0 < a) ∧ P = (α.map fun a => 1 + C a * X).prod)
      ↔ ∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, x < 0 ∧ z = (x : ℂ) := by
  have hP : P ≠ 0 := fun h => by simp [h] at hP0
  rw [exists_prod_one_add_iff hP0]
  constructor
  · rintro ⟨hsplit, hneg⟩ z hz
    obtain ⟨x, rfl⟩ := complex_roots_real_of_card_roots_eq_natDegree hP hsplit z hz
    exact ⟨x, hneg x ((Polynomial.mem_roots hP).mpr (isRoot_map_iff.mp hz)), rfl⟩
  · intro h
    have hsplit := card_roots_eq_natDegree_of_complex_roots_real hP
      (fun z hz => (h z hz).imp fun x hx => hx.2)
    refine ⟨hsplit, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h (x : ℂ) (isRoot_map_iff.mpr ((Polynomial.mem_roots hP).mp hx))
    have hxy' : x = y := by exact_mod_cast hxy
    rwa [hxy']

/-- "Only real positive zeros", stated over `ℂ`, is the denominator condition of
`prop:app-Pade`. -/
theorem exists_prod_one_sub_iff_complex {Q : ℝ[X]} (hQ0 : Q.eval 0 = 1) :
    (∃ β : Multiset ℝ, (∀ b ∈ β, 0 < b) ∧ Q = (β.map fun b => 1 - C b * X).prod)
      ↔ ∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) := by
  have hQ : Q ≠ 0 := fun h => by simp [h] at hQ0
  rw [exists_prod_one_sub_iff hQ0]
  constructor
  · rintro ⟨hsplit, hpos⟩ z hz
    obtain ⟨x, rfl⟩ := complex_roots_real_of_card_roots_eq_natDegree hQ hsplit z hz
    exact ⟨x, hpos x ((Polynomial.mem_roots hQ).mpr (isRoot_map_iff.mp hz)), rfl⟩
  · intro h
    have hsplit := card_roots_eq_natDegree_of_complex_roots_real hQ
      (fun z hz => (h z hz).imp fun x hx => hx.2)
    refine ⟨hsplit, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h (x : ℂ) (isRoot_map_iff.mpr ((Polynomial.mem_roots hQ).mp hx))
    have hxy' : x = y := by exact_mod_cast hxy
    rwa [hxy']

/-- The root-location test of `prop:app-Pade` stated entirely over `ℂ`: the
Schoenberg--Edrei factored form of a normalized `P/Q` holds exactly when every
complex zero of the numerator is real and negative and every complex zero of the
denominator is real and positive. -/
theorem isSEFactored_iff_complex_roots {P Q : ℝ[X]} (hP0 : P.eval 0 = 1) (hQ0 : Q.eval 0 = 1) :
    IsSEFactored P Q ↔
      ((∀ z : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, x < 0 ∧ z = (x : ℂ))
        ∧ (∀ z : ℂ, (Q.map (algebraMap ℝ ℂ)).IsRoot z → ∃ x : ℝ, 0 < x ∧ z = (x : ℂ))) := by
  constructor
  · rintro ⟨hnum, hden⟩
    exact ⟨(exists_prod_one_add_iff_complex hP0).mp hnum,
      (exists_prod_one_sub_iff_complex hQ0).mp hden⟩
  · rintro ⟨hP, hQ⟩
    exact ⟨(exists_prod_one_add_iff_complex hP0).mpr hP,
      (exists_prod_one_sub_iff_complex hQ0).mpr hQ⟩

end ComplexRoots

/-! ### The rank bound of `subsec:scalar-finitecert` -/

section Rank

open Polynomial

/-- Bounding the rational rank `R = max(a, b)` bounds the total degree:
`a + b ≤ 2R`. -/
theorem add_le_two_mul_max (a b : ℕ) : a + b ≤ 2 * max a b := by
  omega

/-- `deg P + deg Q = a + b ≤ 2R` for a Schoenberg--Edrei factored `P/Q` with `a`
numerator factors and `b` denominator factors: the total-degree bound of
`subsec:scalar-finitecert` from a bound on the rational rank. -/
theorem natDegree_add_natDegree_le_two_mul_rank {P Q : ℝ[X]} {α β : Multiset ℝ}
    (hα : ∀ a ∈ α, 0 < a) (hβ : ∀ b ∈ β, 0 < b)
    (hP : P = (α.map fun a => 1 + C a * X).prod)
    (hQ : Q = (β.map fun b => 1 - C b * X).prod) :
    P.natDegree + Q.natDegree ≤ 2 * max (Multiset.card α) (Multiset.card β) := by
  have hα0 : ∀ a ∈ α, a ≠ 0 := fun a ha => (hα a ha).ne'
  have hβ0 : ∀ a ∈ β.map fun b => -b, a ≠ 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact neg_ne_zero.mpr (hβ b hb).ne'
  have hrw : (β.map fun b => 1 - C b * X) = ((β.map fun b => -b).map fun a => 1 + C a * X) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [sub_eq_add_neg]
  have hPd : P.natDegree = Multiset.card α := by
    rw [hP, natDegree_prod_one_add hα0]
  have hQd : Q.natDegree = Multiset.card β := by
    rw [hQ, hrw, natDegree_prod_one_add hβ0, Multiset.card_map]
  rw [hPd, hQd]
  exact add_le_two_mul_max _ _

end Rank

end EdreiRecon
