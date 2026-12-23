/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/Colors.lean (spanning ribbon head inclusions)
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.Roots

/-!
# The colors of the Fourier transform

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals», `eq:transform` and the paragraph after it).

For an operator `D` with `t = 0` matrix `D(0)` the coefficient of `d_{ij}` at degree `-a`,
`0 ≤ a < p`, is `ζ^{-ja} / p · Σ_{r=0}^{p-1-a} D(0)_{r,r+a} ζ^{(i-j) r}`
(`eq:transform`).  Up to the
unit `ζ^{-ja} / p` it is the value at `ζ^{i-j}` of the *level polynomial*
`Σ_{r=0}^{p-1-a} D(0)_{r,r+a} X^r` (`levelPoly`), which has coefficients in the base field `K` and
degree at most `p - 1 - a`.  A difference `u = i - j` is *colored by `D`* when some level
polynomial does not vanish at `ζ^u` (`IsColored`).

* `card_nonvanishing_ge`: a nonzero polynomial of degree at most `n < p` does not vanish at at
  least `p - n` of the `p`-th roots of unity: a nonzero upper diagonal of reach `a` needs at
  least `a + 1` frequencies of its color.
* `aeval_pow_eq_zero_iff_of_gcd`: if the cyclotomic polynomials `Φ_d` (`d ∣ p`) are irreducible over
  `K`, the vanishing of `P(ζ^u)` depends only on `gcd(u, p)`: the colors are unions of full packets
  of elements of a given order.  The irreducibility of `Φ_d` over the rational function field of the
  letters is the hypothesis `hirr`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The level polynomial `Σ_{r=0}^{p-1-a} D(0)_{r,r+a} X^r` of `eq:transform`. -/
noncomputable def levelPoly (D0 : ℕ → ℕ → K) (p a : ℕ) : K[X] :=
  ∑ r ∈ Finset.range (p - a), C (D0 r (r + a)) * X ^ r

theorem natDegree_levelPoly_le (D0 : ℕ → ℕ → K) (p a : ℕ) :
    (levelPoly D0 p a).natDegree ≤ p - 1 - a := by
  unfold levelPoly
  refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
  have : r < p - a := Finset.mem_range.mp hr
  calc (C (D0 r (r + a)) * X ^ r).natDegree ≤ r := natDegree_C_mul_X_pow_le _ _
    _ ≤ p - 1 - a := by omega

/-- The difference `u` is colored by `D` (with `t = 0` matrix `D0`) at the primitive `p`-th root
`ζ`: some level polynomial does not vanish at `ζ^u`. -/
def IsColored (ζ : L) (D0 : ℕ → ℕ → K) (p : ℕ) (u : ℕ) : Prop :=
  ∃ a < p, aeval (ζ ^ u) (levelPoly D0 p a) ≠ 0

open Classical in
/-- A nonzero polynomial of degree at most `n` has at most `n` roots among the `p`-th roots of
unity. -/
theorem card_nonvanishing_ge {ζ : L} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (P : K[X])
    (hP : P ≠ 0) {n : ℕ} (hn : P.natDegree ≤ n) :
    p - n ≤ ((Finset.range p).filter fun u => aeval (ζ ^ u) P ≠ 0).card := by
  classical
  have hPL : P.map (algebraMap K L) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff (algebraMap K L).injective]
  have hzero : ((Finset.range p).filter fun u => aeval (ζ ^ u) P = 0).card ≤ n := by
    have hsub : ((Finset.range p).filter fun u => aeval (ζ ^ u) P = 0).image (fun u => ζ ^ u) ⊆
        (P.map (algebraMap K L)).roots.toFinset := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hu' := (Finset.mem_filter.mp hu).2
      rw [Multiset.mem_toFinset, mem_roots hPL, IsRoot.def, eval_map_algebraMap]
      exact hu'
    have hinj : Set.InjOn (fun u => ζ ^ u) (((Finset.range p).filter fun u =>
        aeval (ζ ^ u) P = 0) : Set ℕ) := by
      intro u hu v hv huv
      exact hζ.pow_inj (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) huv
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card hsub).trans ?_
    refine (Multiset.toFinset_card_le _).trans ?_
    refine (card_roots' _).trans ?_
    rw [natDegree_map]
    exact hn
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range p)
    (fun u => aeval (ζ ^ u) P = 0)
  rw [Finset.card_range] at hsplit
  simp only [ne_eq]
  omega

/-- **Packets.**  If `Φ_d` is irreducible over `K` for every `d ∣ p`, the vanishing of `P(ζ^u)`
depends only on `gcd(u, p)`, for `P ∈ K[X]` and `ζ` a primitive `p`-th root of unity. -/
theorem aeval_pow_eq_zero_iff_of_gcd [CharZero K] {ζ : L} {p : ℕ} (hp : 0 < p)
    (hζ : IsPrimitiveRoot ζ p) (hirr : ∀ d, d ∣ p → Irreducible (cyclotomic d K)) (P : K[X])
    {u u' : ℕ} (h : Nat.gcd u p = Nat.gcd u' p) :
    aeval (ζ ^ u) P = 0 ↔ aeval (ζ ^ u') P = 0 := by
  have key : ∀ v : ℕ, aeval (ζ ^ v) P = 0 ↔ cyclotomic (p / Nat.gcd v p) K ∣ P := by
    intro v
    set g := Nat.gcd v p with hg
    have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hp.ne'
    have hgp : g ∣ p := Nat.gcd_dvd_right v p
    have hgv : g ∣ v := Nat.gcd_dvd_left v p
    obtain ⟨w, hw⟩ := hgv
    have hcop : Nat.Coprime w (p / g) := by
      have := Nat.coprime_div_gcd_div_gcd (m := v) (n := p) (Nat.gcd_pos_of_pos_right _ hp)
      rw [← hg] at this
      have hvg : v / g = w := by rw [hw]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg0)
      rwa [hvg] at this
    have hprim : IsPrimitiveRoot (ζ ^ v) (p / g) := by
      have h1 := hζ.pow_of_dvd hg0 hgp
      have h2 := h1.pow_of_coprime w hcop
      rwa [← pow_mul, ← hw] at h2
    have hne : NeZero ((p / g : ℕ) : K) := ⟨by
      have : 0 < p / g := Nat.div_pos (Nat.le_of_dvd hp hgp) (Nat.pos_of_ne_zero hg0)
      exact_mod_cast this.ne'⟩
    rw [hprim.minpoly_eq_cyclotomic_of_irreducible (hirr _ (Nat.div_dvd_of_dvd hgp))]
    exact (minpoly.dvd_iff).symm
  rw [key u, key u', h]

end SkewRestorationClock.Domino
