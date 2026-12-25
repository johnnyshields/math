/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-!
# The variation of a proper projection, and the private commutator identity

The algebra behind `eq:priv-comm` in the earlier case of `lem:smaller-grid`.  `R` is a commutative
ring of series and `δ` the derivation in a log-heat direction `e` of the heat `H`, that is,
`δ H = H e`.  A proper projection `Π` has image in the input space `X` and complement in
`H⁻¹ Z`, with `X`, `Z` fixed by `δ`; the signal `u` has unit head, `u - 1 ∈ X`, and `H u ∈ Z`, and
the normalized projection is `P g = Π (g u) / u`.  The directions range over an ideal `I`, such as
the series without constant term.

* `signal_derivation`: `δ u = -u P e`.
* `projection_derivation`: `δ (P g) = P (δ g) + [M_{Pe}, P] g + P (e (g - P g))`.
* `private_commutator`: if two such words have inputs `u' = r u` with `r` on the grid, then
  `[M_{Λe}, P] g + [M_{Λg}, P] e` lies on the grid for `e, g ∈ I`, where `Λ = P - P'`.
-/

namespace SkewExistenceAyb.Grids

variable {R : Type*} [CommRing R]

/-- A word in the heat `H`: input space `X`, test space `Z`, the oblique projection `proj` onto
`X` along `H⁻¹ Z`, and the signal `u` with `u - 1 ∈ X` and `H u ∈ Z`. -/
structure ProperWord (R : Type*) [CommRing R] (H : R) where
  /-- The inputs. -/
  X : AddSubgroup R
  /-- The values annihilated by the tests. -/
  Z : AddSubgroup R
  /-- The projection onto `X` along `H⁻¹ Z`. -/
  proj : R →+ R
  mem : ∀ x, proj x ∈ X
  compl : ∀ x, H * (x - proj x) ∈ Z
  indep : ∀ w ∈ X, H * w ∈ Z → w = 0
  /-- The signal. -/
  u : Rˣ
  umem : (u : R) - 1 ∈ X
  utest : H * u ∈ Z

namespace ProperWord

variable {H : R} (W : ProperWord R H)

/-- The normalized projection `P g = Π (g u) / u`. -/
def P (g : R) : R := W.proj (g * W.u) * ↑W.u⁻¹

theorem proj_eq_of (x w : R) (hw : w ∈ W.X) (h : H * (x - w) ∈ W.Z) : W.proj x = w := by
  refine sub_eq_zero.1 (W.indep _ (W.X.sub_mem (W.mem x) hw) ?_)
  have := W.Z.sub_mem h (W.compl x)
  rwa [show H * (x - w) - H * (x - W.proj x) = H * (W.proj x - w) by ring] at this

theorem proj_add_P (g : R) : W.proj (g * W.u) = W.P g * W.u := by
  rw [P, mul_assoc, Units.inv_mul, mul_one]

variable (δ : Derivation ℤ R R) {e : R}

/-- The derivative of the projection: `δ Π = Π ∘ δ + Π M_e (1 - Π)`. -/
theorem proj_derivation (hH : δ H = H * e) (hX : ∀ x ∈ W.X, δ x ∈ W.X)
    (hZ : ∀ z ∈ W.Z, δ z ∈ W.Z) (x : R) :
    δ (W.proj x) = W.proj (δ x) + W.proj (e * (x - W.proj x)) := by
  have h1 := hZ _ (W.compl x)
  rw [Derivation.leibniz, map_sub, hH, smul_eq_mul, smul_eq_mul] at h1
  have h2 : W.proj (δ x + e * (x - W.proj x)) = δ (W.proj x) := by
    refine W.proj_eq_of _ _ (hX _ (W.mem x)) ?_
    rwa [show H * (δ x + e * (x - W.proj x) - δ (W.proj x))
        = H * (δ x - δ (W.proj x)) + (x - W.proj x) * (H * e) by ring]
  rw [← map_add, h2]

/-- **The variation of the signal**: `δ u = -u P e`. -/
theorem signal_derivation (hH : δ H = H * e) (hX : ∀ x ∈ W.X, δ x ∈ W.X)
    (hZ : ∀ z ∈ W.Z, δ z ∈ W.Z) : δ (W.u : R) = -(W.P e * W.u) := by
  have h1 := hZ _ W.utest
  rw [Derivation.leibniz, hH, smul_eq_mul, smul_eq_mul] at h1
  have du : δ (W.u : R) ∈ W.X := by
    have := hX _ W.umem
    rwa [map_sub, Derivation.map_one_eq_zero, sub_zero] at this
  have h2 : W.proj (e * W.u) = -δ (W.u : R) := by
    refine W.proj_eq_of _ _ (W.X.neg_mem du) ?_
    rwa [show H * (e * ↑W.u - -δ ↑W.u) = H * δ ↑W.u + ↑W.u * (H * e) by ring]
  rw [← proj_add_P, h2, neg_neg]

/-- **The variation of the normalized projection.** -/
theorem projection_derivation (hH : δ H = H * e) (hX : ∀ x ∈ W.X, δ x ∈ W.X)
    (hZ : ∀ z ∈ W.Z, δ z ∈ W.Z) (g : R) :
    δ (W.P g) = W.P (δ g) + (W.P e * W.P g - W.P (W.P e * g)) + W.P (e * (g - W.P g)) := by
  have hu := W.signal_derivation δ hH hX hZ
  have h := W.proj_derivation δ hH hX hZ (g * W.u)
  rw [W.proj_add_P g, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hu] at h
  have a1 : g * -(W.P e * ↑W.u) + ↑W.u * δ g
      = δ g * ↑W.u - (W.P e * g) * ↑W.u := by ring
  have a2 : e * (g * ↑W.u - W.P g * ↑W.u) = (e * (g - W.P g)) * ↑W.u := by ring
  rw [a1, a2, map_sub, W.proj_add_P, W.proj_add_P, W.proj_add_P] at h
  have key : (δ (W.P g) - (W.P (δ g) + (W.P e * W.P g - W.P (W.P e * g))
      + W.P (e * (g - W.P g)))) * ↑W.u = 0 := by
    linear_combination h
  exact sub_eq_zero.1 (W.u.isUnit.mul_left_eq_zero.1 key)

end ProperWord

/-- **`eq:priv-comm`.**  Two words in the same heat whose signals differ by a unit `r` on the grid
`G`, and directions `δ e` for `e` in an ideal `I` which it preserves.  With `Λ = P - P'`, every
`Λ g` with `g ∈ I` is on the grid, and so is the symmetrized commutator
`[M_{Λe}, P] g + [M_{Λg}, P] e` for `e, g ∈ I`. -/
theorem private_commutator {H : R} (W W' : ProperWord R H) (G : Subring R) (I : Ideal R) (r : Rˣ)
    (hr : (r : R) ∈ G) (hri : (↑r⁻¹ : R) ∈ G) (hu : (W'.u : R) = r * W.u)
    (δ : R → Derivation ℤ R R) (hH : ∀ e ∈ I, δ e H = H * e) (hI : ∀ e ∈ I, ∀ x ∈ I, δ e x ∈ I)
    (hX : ∀ e ∈ I, ∀ x ∈ W.X, δ e x ∈ W.X) (hZ : ∀ e ∈ I, ∀ z ∈ W.Z, δ e z ∈ W.Z)
    (hX' : ∀ e ∈ I, ∀ x ∈ W'.X, δ e x ∈ W'.X) (hZ' : ∀ e ∈ I, ∀ z ∈ W'.Z, δ e z ∈ W'.Z)
    (hG : ∀ e ∈ I, ∀ x ∈ G, δ e x ∈ G) {e g : R} (he : e ∈ I) (hg : g ∈ I) :
    W.P g - W'.P g ∈ G ∧
      ((W.P e - W'.P e) * W.P g - W.P ((W.P e - W'.P e) * g))
        + ((W.P g - W'.P g) * W.P e - W.P ((W.P g - W'.P g) * e)) ∈ G := by
  -- the difference of the projections is the logarithmic derivative of the ratio
  have grid : ∀ x ∈ I, W.P x - W'.P x ∈ G := by
    intro x hx
    have h1 := W.signal_derivation (δ x) (hH x hx) (hX x hx) (hZ x hx)
    have h2 := W'.signal_derivation (δ x) (hH x hx) (hX' x hx) (hZ' x hx)
    rw [hu, Derivation.leibniz, smul_eq_mul, smul_eq_mul, h1] at h2
    have key : (W.P x - W'.P x) * (r : R) * W.u = δ x (r : R) * W.u := by
      linear_combination -h2
    have h3 : (W.P x - W'.P x) * (r : R) = δ x (r : R) := W.u.isUnit.mul_right_cancel key
    have h4 : W.P x - W'.P x = δ x (r : R) * ↑r⁻¹ := by
      rw [← h3, mul_assoc, Units.mul_inv, mul_one]
    rw [h4]
    exact G.mul_mem (hG x hx _ hr) hri
  refine ⟨grid g hg, ?_⟩
  -- both projections agree modulo the grid
  have mod : ∀ x, W'.P x = W.P x - (W.P x - W'.P x) := fun x => by ring
  have add : ∀ (V : ProperWord R H) (x y : R), V.P (x + y) = V.P x + V.P y := fun V x y => by
    simp only [ProperWord.P, add_mul, map_add]
  have sub : ∀ (V : ProperWord R H) (x y : R), V.P (x - y) = V.P x - V.P y := fun V x y => by
    simp only [ProperWord.P, sub_mul, map_sub]
  have d1 := W.projection_derivation (δ e) (hH e he) (hX e he) (hZ e he) g
  have d2 := W'.projection_derivation (δ e) (hH e he) (hX' e he) (hZ' e he) g
  have dΛ : δ e (W.P g - W'.P g) ∈ G := hG e he _ (grid g hg)
  set Λ : R → R := fun x => W.P x - W'.P x with hΛ
  have Λg : ∀ x ∈ I, Λ x ∈ G := grid
  have P' : ∀ x, W'.P x = W.P x - Λ x := mod
  rw [map_sub, d1, d2] at dΛ
  have e1 : W'.P (δ e g) = W.P (δ e g) - Λ (δ e g) := P' _
  have e2 : W'.P (W'.P e * g)
      = W.P (W.P e * g) - W.P (Λ e * g) - Λ (W'.P e * g) := by
    rw [P' (W'.P e * g)]
    conv_lhs => rw [P' e, sub_mul, sub W]
    rw [P' e]
    simp only [hΛ, sub_mul]
  have e3 : W'.P (e * (g - W'.P g))
      = W.P (e * (g - W.P g)) + W.P (Λ g * e) - Λ (e * (g - W'.P g)) := by
    rw [P' (e * (g - W'.P g))]
    conv_lhs => rw [P' g, show e * (g - (W.P g - Λ g)) = e * (g - W.P g) + Λ g * e by ring,
      add W]
    rw [P' g, show e * (g - (W.P g - Λ g)) = e * (g - W.P g) + Λ g * e by ring]
  rw [e1, e2, e3, P' e, P' g] at dΛ
  have rest : Λ (δ e g) - Λ (W'.P e * g) + Λ (e * (g - W'.P g)) - Λ e * Λ g ∈ G :=
    G.sub_mem (G.add_mem (G.sub_mem (Λg _ (hI e he g hg)) (Λg _ (I.mul_mem_left _ hg)))
      (Λg _ (I.mul_mem_right _ he))) (G.mul_mem (Λg _ he) (Λg _ hg))
  have := G.add_mem (G.sub_mem dΛ rest) (show (0 : R) ∈ G from G.zero_mem)
  rw [P' e, P' g] at this
  change (Λ e * W.P g - W.P (Λ e * g)) + (Λ g * W.P e - W.P (Λ g * e)) ∈ G
  rw [add_zero] at this
  convert this using 1
  ring

/-- The hypotheses of `private_commutator` are satisfiable with a nonzero ideal of directions: the
polynomial ring, the heat `1 + t`, the directions `e ∈ (t)` acting as `e (1 + t) d/dt`, and the word
with no inputs.  The projection of this instance is zero. -/
theorem private_commutator_witness :
    ∃ (H : Polynomial ℤ) (W : ProperWord (Polynomial ℤ) H) (I : Ideal (Polynomial ℤ))
      (δ : Polynomial ℤ → Derivation ℤ (Polynomial ℤ) (Polynomial ℤ)),
      I ≠ ⊥ ∧ (∀ e ∈ I, δ e H = H * e) ∧ (∀ e ∈ I, ∀ x ∈ I, δ e x ∈ I) ∧
      (∀ e ∈ I, ∀ x ∈ W.X, δ e x ∈ W.X) ∧ (∀ e ∈ I, ∀ z ∈ W.Z, δ e z ∈ W.Z) := by
  open Polynomial in
  set H : Polynomial ℤ := 1 + X with hH
  set δ : Polynomial ℤ → Derivation ℤ (Polynomial ℤ) (Polynomial ℤ) := fun e =>
    (e * H) • (Polynomial.derivative' (R := ℤ)) with hδ
  have app : ∀ e x, δ e x = e * H * Polynomial.derivative x := fun e x => by
    simp [hδ, Polynomial.derivative'_apply]
  let Z : AddSubgroup (Polynomial ℤ) := (Ideal.span {H}).toAddSubgroup
  have memZ : ∀ z, z ∈ Z ↔ H ∣ z := fun z => Ideal.mem_span_singleton
  let W : ProperWord (Polynomial ℤ) H :=
    { X := ⊥, Z := Z, proj := 0, mem := fun _ => zero_mem _
      compl := fun x => (memZ _).2 (by simp)
      indep := fun w hw _ => by simpa using hw
      u := 1, umem := by simp, utest := (memZ _).2 (by simp) }
  refine ⟨H, W, Ideal.span {Polynomial.X}, δ, ?_, fun e _ => ?_, fun e he x _ => ?_,
    fun e _ x hx => ?_, fun e _ z hz => ?_⟩
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact Polynomial.X_ne_zero
  · rw [app, hH, map_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one,
      mul_comm]
  · rw [app]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ he)
  · have : x = 0 := by simpa [W] using hx
    rw [this, map_zero]
    exact zero_mem _
  · rw [show W.Z = Z from rfl, memZ] at hz ⊢
    rw [app]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end SkewExistenceAyb.Grids
