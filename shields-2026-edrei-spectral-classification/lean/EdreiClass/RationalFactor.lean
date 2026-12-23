/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.LGVOddTableauM
import EdreiClass.LevelSet
import EdreiClass.RationalOrders
import EdreiClass.RationalSturm

/-!
# The endpoint factorization `eq:rational-factor`

Formalizes `shields-2026-edrei-spectral-classification.tex`, §10 «Rational hook
compactification» (`sec:rational`, `thm:rational-orders`, `eq:rational-factor`)
and Appendix B «Rational endpoint-order combinatorics»
(`app:rational-combinatorics`, `prop:app-endpoint-orders`, `prop:app-order-one`,
`eq:app-full-factor`).

`eq:rational-factor` reads
`𝒟_{n,k}(p) = p^{k+δ₀(n,k)} (1-p)^{δ₁(n,k)} 𝒟̂_{n,k}(p)` with
`𝒟̂_{n,k}(0) 𝒟̂_{n,k}(1) ≠ 0`.  What is proved here, and on which stratum.

* **The expansion.**  `staircasePoly_eq_sum` is `eq:app-Laplace` as a polynomial
  identity in `p`: `𝒟_{n,k}` is the sum, over pairs of selections of `Fin n`, of
  a sign, the amplitude `Δ_C`, and the basis polynomial `p^{|s|}(1-p)^{n-|s|}`,
  the sign depending on a pair only through `|s|`.
  `reflectHom_staircasePoly_eq_sum` is the same expansion read at the other
  endpoint, where the exponent is `|C| = n - |s|`.  `coeff_eq_of_fixed_sign`
  prices a valuation in that basis, so the two endpoints are one argument.

* **The amplitude is `Δ_C`.**  `minor_symbolWindow_eq_toeplitzMinor` identifies
  the `Fin n`-indexed minor of `eq:app-Laplace` with the `ℕ`-indexed
  `eq:app-DeltaC`; `rowSet_of_shift` and `exists_amp_pos` are the two directions
  of the correspondence between the pairs the shift factor leaves standing and
  the row sets of `eq:app-IJ`; and `amp_nonneg` is `lem:app-Laplace`'s
  nonnegativity clause — a theorem about the alphabet `ρ_D` through
  `eq:app-skew-Schur`, not a total-positivity hypothesis on the symbol window.

* **`p = 0`, proved.**  `isLeast_expCard_delta0` is `prop:app-endpoint-orders`:
  the least exponent carrying a positive amplitude is `k + δ₀(n,k)`.  It covers
  both `k ≤ b` — `eq:app-order-small-k`, where a shape with at most `b` rows
  cannot hold a block of `b+1` — and `b < k ≤ a`, priced by `lem:app-packing`
  through `LGVOddTableauM.endpoint_order_uncond`.  `coeff_zero_of_isLeast` turns
  a least exponent into an order of vanishing.

* **`p = 1` on `b ≤ a`, proved.**  `toeplitzMinor_range_pos` is `thm:hook` on the
  full window: at `k ≤ a` the shape of `eq:app-lambda-mu` at `I = [n]` is an
  `n × k` rectangle, which holds no `(b+1) × (a+1)` block, so `|C| = 0` occurs
  and `isLeast_expCompl_zero` gives order `0`, which is `δ₁(n,k)` there.

* **The factorization on `b ≤ a`, proved.**  `staircasePoly_factor` is
  `eq:app-full-factor` and `staircasePoly_factor_signs` adds the two residual
  endpoint signs.  `exists_residual_family` is the `factor`, `sign_zero` and
  `sign_one` fields of `RationalSturm.IsRationalStaircase` together, at every
  `n ≥ k`, for a rational symbol `eq:rational-f` with `b ≤ a` and odd `k ≤ a = R`.
  Nothing is assumed.

* **The duality transport, proved.**  `factor_of_duality` carries
  `eq:app-full-factor` across `eq:D-duality`: from a factorization of the dual
  determinant it produces one of the determinant itself, with the two excess
  exponents exchanged and the residual reflected.  This is the step
  `prop:app-order-one` takes, at the level of vanishing orders rather than of
  zero sets.  `duality_of_coeff` supplies `eq:D-duality` for the staircase
  polynomials from `eq:B-duality` for their coefficient sequences.

* **`a < b`.**  `staircasePoly_factor_dual` is `eq:rational-factor` on the
  denominator-dominant stratum, carrying `eq:D-duality` for the pair
  `(ρ_D, ρ_{D^∨})` as its hypothesis.  That hypothesis is discharged in
  `HEInvolution`, so `HEInvolution.staircasePoly_factor_denomDominant` is the
  unconditional form.  What it needed was one power-series identity: with
  `d_m = superHom b a m β α` and `d^∨_m = superHom a b m α β`,

  `(∑_m d_m t^m) · (∑_m (-1)^m d^∨_m t^m) = 1`,

  which is two instances of the single-alphabet involution
  `(∑_p h_p(x) t^p) · (∑_q (-1)^q e_q(x) t^q) = 1`.  Mathlib carries `esymm` and
  `hsymm` as `MvPolynomial`s and no identity relating them this way — `psum` and
  `esymm` are related in `NewtonIdentities`, `hsymm` is not — and `completeHom`
  and `elemHom` are defined here as the skew Schur functions of a row and of a
  column, with no product or generating-function API.  The route was an induction
  on the number of variables; the path models turned out to be unnecessary, the
  two extension lemmas being direct `BoundedSSYT` splits.

  **What this does not carry** is the pair of residual signs: the dual transport
  moves the factorization and the endpoint non-vanishing, not `sign_zero` and
  `sign_one`, so `exists_residual_family` below still covers `b ≤ a` only.

  The `p = 1` order on `a < b` is not reachable by the argument that prices
  `p = 0`: `lem:app-packing` computes a *minimum* admissible cardinality, and
  `p = 1` asks for a *maximum*.  The paper proves no such maximum either; it
  transports the minimum by exterior duality, which is what this module does.

Conventions are re-derived, independently of the Lean, in
`scripts/verify_rational_factor_lean_targets.py`: `eq:app-Laplace` read in both
variables against the exact valuations of `𝒟_{n,k}`, the two strata the hook
criterion decides directly, the alphabet duality, and the `ℤ`-valued ceilings of
`eq:delta0` at a negative numerator.

Sorry-free.
-/

namespace EdreiClass

namespace RationalFactor

open Finset

/-! ## The Bernstein basis of `eq:app-Laplace`

`eq:app-Laplace` expands the pencil determinant over pairs of index sets, the
term at a pair carrying `p^{|s|}(1-p)^{n-|s|}`.  These are the basis polynomials,
and the two facts a valuation argument needs about them are that the coefficient
below the exponent vanishes and the coefficient at the exponent is `1`.
-/

section Basis

/-- Below its own exponent the basis polynomial has no coefficient. -/
theorem coeff_basis_of_lt {i j m : ℕ} (h : j < i) :
    ((Polynomial.X ^ i * (1 - Polynomial.X) ^ m : Polynomial ℝ)).coeff j = 0 := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]

/-- At its own exponent the basis polynomial has coefficient `1`. -/
theorem coeff_basis_self (i m : ℕ) :
    ((Polynomial.X ^ i * (1 - Polynomial.X) ^ m : Polynomial ℝ)).coeff i = 1 := by
  rw [mul_comm, Polynomial.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]
  simp

end Basis

/-! ## The valuation of a fixed-sign expansion

`Packing.order_eq_min_of_fixed_sign` prices a polynomial written in the monomial
basis.  The pencil expansion produces the basis above instead, and the same
argument runs: below the least exponent carrying a positive amplitude every term
is either killed by the basis or has amplitude zero, and at that exponent the
surviving terms are a positive sum times a nonzero sign.
-/

section FixedSign

variable {ι : Type*}

/-- **`eq:app-valuation-minor` in the basis of `eq:app-Laplace`.**  For a
polynomial whose expansion over a finite index set has nonnegative amplitudes and
a sign depending on the term only through its exponent, the order of vanishing at
the origin is the least exponent carrying a strictly positive amplitude. -/
theorem coeff_eq_of_fixed_sign (T : Finset ι) (f : ι → ℕ) (Δ : ι → ℝ) (ε : ℕ → ℝ)
    (N : ℕ) (hΔ : ∀ i ∈ T, 0 ≤ Δ i) (hε : ∀ j, ε j ≠ 0) (P : Polynomial ℝ)
    (hP : P = ∑ i ∈ T, Polynomial.C (ε (f i) * Δ i)
      * (Polynomial.X ^ f i * (1 - Polynomial.X) ^ (N - f i)))
    (m : ℕ) (hm : ∃ i ∈ T, f i = m ∧ 0 < Δ i)
    (hmin : ∀ i ∈ T, 0 < Δ i → m ≤ f i) :
    0 < ε m * P.coeff m ∧ ∀ j < m, P.coeff j = 0 := by
  have hcoeff : ∀ j : ℕ, P.coeff j
      = ∑ i ∈ T, ε (f i) * Δ i
          * ((Polynomial.X ^ f i * (1 - Polynomial.X) ^ (N - f i) : Polynomial ℝ)).coeff j := by
    intro j
    rw [hP, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, mul_assoc]
  constructor
  · rw [hcoeff m]
    have hterm : ∀ i ∈ T, ε (f i) * Δ i
        * ((Polynomial.X ^ f i * (1 - Polynomial.X) ^ (N - f i) : Polynomial ℝ)).coeff m
        = ε m * (if f i = m then Δ i else 0) := by
      intro i hi
      rcases lt_trichotomy (f i) m with hlt | heq | hgt
      · have hzero : Δ i = 0 := by
          by_contra hcon
          exact absurd (hmin i hi (lt_of_le_of_ne (hΔ i hi) (Ne.symm hcon))) (by omega)
        rw [hzero, ite_eq_right (by omega)]
        ring
      · subst heq
        rw [coeff_basis_self, ite_eq_left rfl]
        ring
      · rw [coeff_basis_of_lt hgt, ite_eq_right (by omega)]
        ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    obtain ⟨i₀, hi₀T, hi₀f, hi₀pos⟩ := hm
    have hS : 0 < ∑ i ∈ T, (if f i = m then Δ i else 0) := by
      refine Finset.sum_pos' (fun i hi => ?_) ⟨i₀, hi₀T, ?_⟩
      · split_ifs with h
        · exact hΔ i hi
        · exact le_rfl
      · rw [ite_eq_left hi₀f]
        exact hi₀pos
    calc (0 : ℝ) < (ε m * ε m) * ∑ i ∈ T, (if f i = m then Δ i else 0) :=
          mul_pos (mul_self_pos.2 (hε m)) hS
      _ = ε m * (ε m * ∑ i ∈ T, (if f i = m then Δ i else 0)) := by ring
  · intro j hj
    rw [hcoeff j]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Nat.lt_or_ge j (f i) with hlt | hge
    · rw [coeff_basis_of_lt hlt]
      ring
    · have hzero : Δ i = 0 := by
        by_contra hcon
        exact absurd (hmin i hi (lt_of_le_of_ne (hΔ i hi) (Ne.symm hcon))) (by omega)
      rw [hzero]
      ring

end FixedSign

/-! ## `eq:app-Laplace` for the staircase polynomial

`LaplaceSet.det_pencil_eq_sum_minor` expands `det(p T + (1-p) S^k)` over pairs of
selections.  With `p` the indeterminate this is the polynomial `𝒟_{n,k}` written
in the basis above, with amplitude `RationalOrders.amp` and a sign that sees a
pair only through `|s|` — `lem:app-Laplace`'s fixed-sign clause.
-/

section Expansion

/-- The `eq:candD` symbol window over `ℝ[X]` is the image of the one over `ℝ`. -/
theorem symbolWindow_map (d : ℕ → ℝ) (k n : ℕ) :
    symbolWindow (fun j => Polynomial.C (d j)) k n
      = (symbolWindow d k n).map (Polynomial.C : ℝ →+* Polynomial ℝ) := by
  refine Matrix.ext fun i j => ?_
  simp only [symbolWindow, Matrix.of_apply, Matrix.map_apply]
  split_ifs with h
  · exact (Polynomial.C_0 (R := ℝ)).symm
  · rfl

/-- The shift over `ℝ[X]` is the image of the one over `ℝ`. -/
theorem shiftPow_map (k n : ℕ) :
    (shiftPow (R := ℝ) k n).map (Polynomial.C : ℝ →+* Polynomial ℝ)
      = shiftPow (R := Polynomial ℝ) k n := by
  refine Matrix.ext fun i j => ?_
  simp only [shiftPow, Matrix.of_apply, Matrix.map_apply]
  split_ifs with h
  · exact Polynomial.C_1 (R := ℝ)
  · exact Polynomial.C_0 (R := ℝ)

/-- `𝒟_{n,k}` as the determinant of the linear pencil over `ℝ[X]`. -/
theorem staircasePoly_eq_det (d : ℕ → ℝ) (k n : ℕ) (hd0 : d 0 = 1) :
    staircasePoly d k n
      = ((Polynomial.X : Polynomial ℝ) • ((symbolWindow d k n).map Polynomial.C)
          + ((1 : Polynomial ℝ) - Polynomial.X) • shiftPow (R := Polynomial ℝ) k n).det := by
  have hC : (fun j : ℕ => Polynomial.C (d j)) 0 = 1 := by simp [hd0]
  rw [staircasePoly, ← candMinor_eq_staircaseMinor _ _ hC, candMinor,
    candMatrix_eq_transpose _ _ hC, Matrix.det_transpose, pencilWindow, symbolWindow_map]

/-- **`eq:app-Laplace` as a polynomial identity in `p`.**  `𝒟_{n,k}` is the sum
over pairs of selections of a sign, an amplitude `Δ_C`, and the basis polynomial
`p^{|s|}(1-p)^{n-|s|}`.  The sign depends on the pair only through `|s|`, which
is what makes both endpoint valuations fixed-sign arguments. -/
theorem staircasePoly_eq_sum (d : ℕ → ℝ) (k n : ℕ) (hd0 : d 0 = 1) :
    staircasePoly d k n
      = ∑ st : Finset (Fin n) × Finset (Fin n),
          Polynomial.C ((-1 : ℝ) ^ (k * (n - st.1.card)) * RationalOrders.amp d k n st.1 st.2)
            * (Polynomial.X ^ st.1.card * (1 - Polynomial.X) ^ (n - st.1.card)) := by
  have hB := shiftPow_map k n
  rw [staircasePoly_eq_det d k n hd0, LaplaceSet.det_pencil_eq_sum_minor,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hcs : sᶜ.card = n - s.card := by
    have h := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h
    omega
  refine Eq.trans ?_
    (Finset.sum_subset (Finset.subset_univ (Finset.univ.powersetCard s.card)) ?_)
  · refine Finset.sum_congr rfl fun t ht => ?_
    have h1 : LaplaceSet.minor ((symbolWindow d k n).map (Polynomial.C : ℝ →+* Polynomial ℝ)) s t
        = Polynomial.C (LaplaceSet.minor (symbolWindow d k n) s t) :=
      LaplaceSet.minor_map _ _ s t
    have h2 : LaplaceSet.minor (shiftPow (R := Polynomial ℝ) k n) sᶜ tᶜ
        = Polynomial.C (LaplaceSet.minor (shiftPow (R := ℝ) k n) sᶜ tᶜ) := by
      rw [← hB]
      exact LaplaceSet.minor_map _ _ _ _
    have hsign := LaplaceSet.sign_mul_minor_shiftPow (R := Polynomial ℝ) k s t
    dsimp only
    rw [RationalOrders.amp, ← hcs]
    calc (Polynomial.X : Polynomial ℝ) ^ s.card * (1 - Polynomial.X) ^ sᶜ.card
            * ((-1) ^ (LaplaceSet.idxSum s + LaplaceSet.idxSum t)
              * (LaplaceSet.minor ((symbolWindow d k n).map Polynomial.C) s t
                * LaplaceSet.minor (shiftPow (R := Polynomial ℝ) k n) sᶜ tᶜ))
        = Polynomial.X ^ s.card * (1 - Polynomial.X) ^ sᶜ.card
            * (LaplaceSet.minor ((symbolWindow d k n).map Polynomial.C) s t
              * ((-1) ^ (LaplaceSet.idxSum s + LaplaceSet.idxSum t)
                * LaplaceSet.minor (shiftPow (R := Polynomial ℝ) k n) sᶜ tᶜ)) := by ring
      _ = Polynomial.X ^ s.card * (1 - Polynomial.X) ^ sᶜ.card
            * (LaplaceSet.minor ((symbolWindow d k n).map Polynomial.C) s t
              * ((-1) ^ (k * sᶜ.card)
                * LaplaceSet.minor (shiftPow (R := Polynomial ℝ) k n) sᶜ tᶜ)) := by
            rw [hsign]
      _ = Polynomial.C ((-1 : ℝ) ^ (k * sᶜ.card)
              * (LaplaceSet.minor (symbolWindow d k n) s t
                * LaplaceSet.minor (shiftPow (R := ℝ) k n) sᶜ tᶜ))
            * (Polynomial.X ^ s.card * (1 - Polynomial.X) ^ sᶜ.card) := by
            rw [h1, h2]
            simp only [map_mul, map_pow, map_neg, map_one]
            ring
  · intro t _ ht
    have hne : ¬ t.card = s.card := by simpa [Finset.mem_powersetCard] using ht
    dsimp only
    rw [RationalOrders.amp, LaplaceSet.minor_of_card_ne _ hne, zero_mul, mul_zero, map_zero,
      zero_mul]

/-- **`eq:app-Laplace` read at the other endpoint.**  Reflecting `p ↦ 1-p`
exchanges the two factors of the basis, so the same expansion prices the
valuation at `p = 1` with exponent `|C| = n - |s|`.  The sign is again a function
of the exponent alone. -/
theorem reflectHom_staircasePoly_eq_sum (d : ℕ → ℝ) (k n : ℕ) (hd0 : d 0 = 1) :
    reflectHom (staircasePoly d k n)
      = ∑ st : Finset (Fin n) × Finset (Fin n),
          Polynomial.C ((-1 : ℝ) ^ (k * (n - st.1.card)) * RationalOrders.amp d k n st.1 st.2)
            * (Polynomial.X ^ (n - st.1.card)
              * (1 - Polynomial.X) ^ (n - (n - st.1.card))) := by
  rw [staircasePoly_eq_sum d k n hd0, map_sum]
  refine Finset.sum_congr rfl fun st _ => ?_
  have hcard : st.1.card ≤ n := by
    simpa using Finset.card_le_card (Finset.subset_univ st.1)
  have hrev : n - (n - st.1.card) = st.1.card := by omega
  have hrefl1 : reflectHom (1 - Polynomial.X : Polynomial ℝ) = Polynomial.X := by
    rw [map_sub, map_one, reflectHom_X]
    ring
  rw [hrev]
  simp only [map_mul, map_pow, reflectHom_C, reflectHom_X, hrefl1]
  ring

end Expansion

/-! ## From `Fin n` selections to the appendix's index sets

`eq:app-Laplace` selects rows and columns as subsets of `Fin n`; `eq:app-IJ`
names them as subsets of `ℕ` and lists them through `nthElem`.  The two
enumerations agree, both being the increasing one, and `Finset.orderEmbOfFin` is
where the agreement is proved.
-/

section Enumeration

/-- The increasing enumeration `nthElem` is strictly increasing below the
cardinality. -/
theorem nthElem_strictMono {S : Finset ℕ} {u v : ℕ} (h : u < v) (hv : v < S.card) :
    nthElem S u < nthElem S v := by
  have hfin := Set.finite_mem_finset S
  exact Nat.nth_lt_nth_of_lt_card hfin h (by rwa [toFinset_setOf_mem])

/-- `nthElem` is `Finset.orderEmbOfFin`: both list the set increasingly. -/
theorem nthElem_eq_orderEmbOfFin (S : Finset ℕ) {m : ℕ} (hm : S.card = m) (u : Fin m) :
    nthElem S u = S.orderEmbOfFin hm u := by
  have huniq : (fun v : Fin m => nthElem S v) = ⇑(S.orderEmbOfFin hm) :=
    Finset.orderEmbOfFin_unique hm (fun x => nthElem_mem (by omega))
      (fun a b hab => nthElem_strictMono hab (by omega))
  exact congrFun huniq u

/-- Every element of a finite index set is enumerated. -/
theorem exists_nthElem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    ∃ u, u < S.card ∧ nthElem S u = x := by
  have hmem : x ∈ Set.range ⇑(S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u, u.isLt, by rw [nthElem_eq_orderEmbOfFin S rfl u, hu]⟩

/-- The shift `x ↦ x + k` is injective, so it preserves cardinalities. -/
theorem card_image_add (A : Finset ℕ) (k : ℕ) : (A.image (· + k)).card = A.card :=
  Finset.card_image_of_injective _ fun a b hab => by omega

/-- Shifting an index set by `k` shifts its enumeration by `k`. -/
theorem nthElem_image_add (A : Finset ℕ) (k : ℕ) {u : ℕ} (hu : u < A.card) :
    nthElem (A.image (· + k)) u = nthElem A u + k := by
  have hc : (A.image (· + k)).card = A.card := card_image_add A k
  have huniq : (fun v : Fin A.card => nthElem A v + k) = ⇑((A.image (· + k)).orderEmbOfFin hc) :=
    Finset.orderEmbOfFin_unique hc
      (fun x => Finset.mem_image.2 ⟨nthElem A x, nthElem_mem x.isLt, rfl⟩)
      (fun a b hab => by
        have := nthElem_strictMono (S := A) hab b.isLt
        omega)
  rw [nthElem_eq_orderEmbOfFin _ hc ⟨u, hu⟩, ← congrFun huniq ⟨u, hu⟩]

/-- Conversely, two index sets of the same size whose enumerations differ by `k`
are related by the shift. -/
theorem eq_image_add_of_nthElem {A B : Finset ℕ} {k m : ℕ} (hA : A.card = m) (hB : B.card = m)
    (h : ∀ u, u < m → nthElem B u = nthElem A u + k) : B = A.image (· + k) := by
  have hc : (A.image (· + k)).card = B.card := by rw [card_image_add, hA, hB]
  refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) (le_of_eq hc.symm)).symm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨u, hu, hux⟩ := exists_nthElem hx
  rw [← hux, ← h u (by omega)]
  exact nthElem_mem (by omega)

/-- The value image of a selection of `Fin n` has the same size. -/
theorem card_image_val {n : ℕ} (s : Finset (Fin n)) : (s.image Fin.val).card = s.card :=
  Finset.card_image_of_injective s Fin.val_injective

/-- The two enumerations agree: the `u`-th smallest value of `s` is the `u`-th
element of the value image. -/
theorem nthElem_image_val {n : ℕ} (s : Finset (Fin n)) {m : ℕ} (hm : s.card = m) (u : Fin m) :
    nthElem (s.image Fin.val) u = ((s.orderEmbOfFin hm u : Fin n) : ℕ) := by
  have hc : (s.image Fin.val).card = m := by rw [card_image_val]; exact hm
  have huniq : (fun v : Fin m => ((s.orderEmbOfFin hm v : Fin n) : ℕ))
      = ⇑((s.image Fin.val).orderEmbOfFin hc) :=
    Finset.orderEmbOfFin_unique hc
      (fun x => Finset.mem_image.2 ⟨s.orderEmbOfFin hm x, Finset.orderEmbOfFin_mem s hm x, rfl⟩)
      (fun a b hab => (s.orderEmbOfFin hm).strictMono hab)
  rw [nthElem_eq_orderEmbOfFin _ hc, ← congrFun huniq u]

/-- Complementation of a selection is complementation inside `{0, …, n-1}` of its
value image. -/
theorem image_val_compl {n : ℕ} (s : Finset (Fin n)) :
    sᶜ.image Fin.val = Finset.range n \ s.image Fin.val := by
  ext x
  simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_range,
    not_exists, not_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, fun j hj hji => hi (by rwa [Fin.val_injective hji] at hj)⟩
  · rintro ⟨hx, hnot⟩
    exact ⟨⟨x, hx⟩, fun hmem => hnot ⟨x, hx⟩ hmem rfl, rfl⟩

/-- **The amplitude of `eq:app-Laplace` is the Toeplitz minor `eq:app-DeltaC`.**
The `Fin n`-indexed minor of the symbol window on the pair `(s, t)` is the
`ℕ`-indexed minor of `eq:app-DeltaC` with row set the value image of `t` and
column set the value image of `s` — the symbol window being the transpose of the
Toeplitz matrix. -/
theorem minor_symbolWindow_eq_toeplitzMinor {n : ℕ} (d : ℕ → ℝ) (k : ℕ)
    {s t : Finset (Fin n)} (h : t.card = s.card) :
    LaplaceSet.minor (symbolWindow d k n) s t
      = toeplitzMinor d k s.card (t.image Fin.val) (s.image Fin.val) := by
  have hmat : (symbolWindow d k n).submatrix (s.orderEmbOfFin rfl) (t.orderEmbOfFin h)
      = Matrix.transpose (Matrix.of fun u v : Fin s.card =>
          shiftedCoeff d k (nthElem (t.image Fin.val) u) (nthElem (s.image Fin.val) v)) := by
    refine Matrix.ext fun u v => ?_
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
      nthElem_image_val t h v, nthElem_image_val s rfl u]
    simp only [symbolWindow, shiftedCoeff, Matrix.of_apply]
    by_cases hc : k + ((s.orderEmbOfFin rfl u : Fin n) : ℕ)
        < ((t.orderEmbOfFin h v : Fin n) : ℕ)
    · rw [ite_eq_left hc, ite_eq_right (by omega)]
    · rw [ite_eq_right hc, ite_eq_left (by omega)]
  rw [LaplaceSet.minor_of_card _ h, hmat, Matrix.det_transpose, toeplitzMinor]

end Enumeration

/-! ## The pairs `eq:app-Laplace` leaves standing

Only the pairs of `eq:app-IJ` contribute: the shift minor vanishes unless the
column complement is the row complement moved up by `k`.  On such a pair the row
set is `I_C = [n] \ (C+k)`, the column set is `J_C = [n] \ C`, and the amplitude
is `Δ_C`.
-/

section Pairs

/-- **`eq:app-IJ` from the shift condition.**  A pair `(s, t)` at which the shift
minor of `lem:app-Laplace` does not vanish has for its value images the row and
column sets of `eq:app-IJ`, and the row set contains `eq:app-initial-ones`. -/
theorem rowSet_of_shift {n k : ℕ} (hkn : k ≤ n) {s t : Finset (Fin n)}
    (hc : tᶜ.card = sᶜ.card)
    (hs : ∀ a : Fin sᶜ.card, ((tᶜ.orderEmbOfFin hc a : Fin n) : ℕ)
      = ((sᶜ.orderEmbOfFin rfl a : Fin n) : ℕ) + k) :
    t.card = s.card ∧ t.image Fin.val ⊆ Finset.range n ∧
      (∀ j, j < k → j ∈ t.image Fin.val) ∧
      tailSet n k (t.image Fin.val) = s.image Fin.val := by
  have hsubrange : ∀ x : Finset (Fin n), x.image Fin.val ⊆ Finset.range n := by
    intro x y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_range.2 i.isLt
  have hcardn : ∀ x : Finset (Fin n), x.card + xᶜ.card = n := by
    intro x
    have h := Finset.card_add_card_compl x
    rwa [Fintype.card_fin] at h
  have hts : t.card = s.card := by
    have h1 := hcardn t
    have h2 := hcardn s
    omega
  have hCcard : (sᶜ.image Fin.val).card = sᶜ.card := card_image_val sᶜ
  have hTcard : (tᶜ.image Fin.val).card = sᶜ.card := by rw [card_image_val]; exact hc
  have hnth : ∀ u, u < sᶜ.card →
      nthElem (tᶜ.image Fin.val) u = nthElem (sᶜ.image Fin.val) u + k := by
    intro u hu
    rw [nthElem_image_val tᶜ hc ⟨u, hu⟩, nthElem_image_val sᶜ rfl ⟨u, hu⟩]
    exact hs ⟨u, hu⟩
  have hTeq : tᶜ.image Fin.val = (sᶜ.image Fin.val).image (· + k) :=
    eq_image_add_of_nthElem hCcard hTcard hnth
  have hCsub : sᶜ.image Fin.val ⊆ Finset.range (n - k) := by
    intro c hc'
    have hmem : c + k ∈ tᶜ.image Fin.val := by
      rw [hTeq]
      exact Finset.mem_image.2 ⟨c, hc', rfl⟩
    have := Finset.mem_range.1 (hsubrange tᶜ hmem)
    exact Finset.mem_range.2 (by omega)
  have hImT : t.image Fin.val = Finset.range n \ (sᶜ.image Fin.val).image (· + k) := by
    rw [← hTeq, image_val_compl t, Finset.sdiff_sdiff_eq_self (hsubrange t)]
  have hImS : s.image Fin.val = Finset.range n \ sᶜ.image Fin.val := by
    rw [image_val_compl s, Finset.sdiff_sdiff_eq_self (hsubrange s)]
  refine ⟨hts, hsubrange t, fun j hj => ?_, ?_⟩
  · rw [hImT]
    exact lt_mem_rowSet _ hkn hj
  · rw [hImT, tailSet_compl _ hCsub, hImS]

/-- The value image of the `Fin n` selection cut out by an index set inside
`{0, …, n-1}` is that index set. -/
theorem image_val_filter {n : ℕ} {I : Finset ℕ} (hIn : I ⊆ Finset.range n) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ I).image Fin.val = I := by
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, Finset.mem_range.1 (hIn hx)⟩, hx, rfl⟩

/-- **The converse of `rowSet_of_shift`.**  Every row set of `eq:app-IJ` with a
positive Toeplitz minor is realized by a pair of selections with a positive
amplitude and the same exponent. -/
theorem exists_amp_pos {d : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n) {I : Finset ℕ}
    (hIn : I ⊆ Finset.range n) (hkI : ∀ j, j < k → j ∈ I)
    (hpos : 0 < toeplitzMinor d k I.card I (tailSet n k I)) :
    ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ st.1.card = I.card := by
  classical
  set C : Finset ℕ := (Finset.range n \ I).image (· - k) with hCdef
  have hIsub : Finset.range n \ I ⊆ Finset.Ico k n := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_range] at hx
    exact Finset.mem_Ico.2 ⟨by by_contra hlt; exact hx.2 (hkI x (by omega)), hx.1⟩
  have hCimage : C.image (· + k) = Finset.range n \ I := by
    ext x
    simp only [hCdef, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have := Finset.mem_Ico.1 (hIsub hz)
      rwa [Nat.sub_add_cancel this.1]
    · intro hx
      have := Finset.mem_Ico.1 (hIsub hx)
      exact ⟨x - k, ⟨x, hx, rfl⟩, by omega⟩
  have hCsub : C ⊆ Finset.range (n - k) := by
    intro c hc'
    have hmem : c + k ∈ Finset.range n \ I := by
      rw [← hCimage]
      exact Finset.mem_image.2 ⟨c, hc', rfl⟩
    have := Finset.mem_range.1 (Finset.mem_sdiff.1 hmem).1
    exact Finset.mem_range.2 (by omega)
  have hIeq : I = Finset.range n \ C.image (· + k) := by
    rw [hCimage, Finset.sdiff_sdiff_eq_self hIn]
  have hJeq : tailSet n k I = Finset.range n \ C := by
    rw [hIeq, tailSet_compl _ hCsub]
  have hJsub : tailSet n k I ⊆ Finset.range n := by rw [hJeq]; exact Finset.sdiff_subset
  refine ⟨(Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ tailSet n k I,
    Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ I), ?_, ?_⟩
  all_goals
    set t : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ I with htdef
    set s : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ tailSet n k I
      with hsdef
  · have hTim : t.image Fin.val = I := image_val_filter hIn
    have hSim : s.image Fin.val = tailSet n k I := image_val_filter hJsub
    have hTcard : t.card = I.card := by rw [← hTim, card_image_val]
    have hScard : s.card = (tailSet n k I).card := by rw [← hSim, card_image_val]
    have hcardJ : (tailSet n k I).card = I.card := card_tailSet hIn hkI hkn
    have hts : t.card = s.card := by omega
    have hcardn : ∀ x : Finset (Fin n), x.card + xᶜ.card = n := by
      intro x
      have h := Finset.card_add_card_compl x
      rwa [Fintype.card_fin] at h
    have hc : tᶜ.card = sᶜ.card := by
      have h1 := hcardn t
      have h2 := hcardn s
      omega
    have hTc : tᶜ.image Fin.val = C.image (· + k) := by
      rw [image_val_compl t, hTim, hCimage]
    have hSc : sᶜ.image Fin.val = C := by
      rw [image_val_compl s, hSim, hJeq, Finset.sdiff_sdiff_eq_self (hCsub.trans (by
        intro x hx
        exact Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega)))]
    have hshift : ∀ a : Fin sᶜ.card, ((tᶜ.orderEmbOfFin hc a : Fin n) : ℕ)
        = ((sᶜ.orderEmbOfFin rfl a : Fin n) : ℕ) + k := by
      intro a
      rw [← nthElem_image_val tᶜ hc a, ← nthElem_image_val sᶜ rfl a, hTc, hSc]
      refine nthElem_image_add C k ?_
      have : C.card = sᶜ.card := by rw [← hSc, card_image_val]
      omega
    have hminorB : LaplaceSet.minor (shiftPow (R := ℝ) k n) sᶜ tᶜ = 1 := by
      rw [LaplaceSet.minor_shiftPow k hc, ite_eq_left hshift]
    have hminorA : LaplaceSet.minor (symbolWindow d k n) s t
        = toeplitzMinor d k I.card I (tailSet n k I) := by
      rw [minor_symbolWindow_eq_toeplitzMinor d k hts, hTim, hSim, hScard, hcardJ]
    rw [RationalOrders.amp, hminorA, hminorB, mul_one]
    exact hpos
  · have hSim : s.image Fin.val = tailSet n k I := image_val_filter hJsub
    have hScard : s.card = (tailSet n k I).card := by rw [← hSim, card_image_val]
    rw [hScard]
    exact card_tailSet hIn hkI hkn

end Pairs

/-! ## The amplitude is `Δ_C`, and is nonnegative

`eq:app-skew-Schur` reads the amplitude of a surviving pair as the branching sum
of `eq:app-super-branching`, whose summands are products of skew Schur functions
in nonnegative variables.  So `lem:app-Laplace`'s "sum of nonnegative terms" is
a theorem about the alphabet `ρ_D`, not a total-positivity hypothesis.
-/

section Amplitude

/-- Nonnegativity of `eq:app-super-branching` in nonnegative variables.  Read off the super
tableaux: every letter of the alphabet has a nonnegative variable, so every term is a product of
nonnegative factors.  No containment `mu ⊆ lam` is needed. -/
theorem superSkewSchur_nonneg {lam mu : YoungDiagram} {a b : ℕ} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < b → 0 ≤ β i) (hα : ∀ i, i < a → 0 ≤ α i) :
    0 ≤ superSkewSchur lam mu b a β α := by
  rw [superSkewSchur]
  refine Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun c hc => ?_
  have hlt : T c.1 c.2 < b + a := T.lt_add hc
  by_cases h : T c.1 c.2 < b
  · rw [Shields.superWeight_of_lt _ _ h]
    exact hβ _ h
  · rw [Shields.superWeight_of_le _ _ (Nat.not_lt.mp h)]
    exact hα _ (by omega)

/-- **A nonzero amplitude is a Toeplitz minor of `eq:app-DeltaC`**, on the row set
`eq:app-IJ` builds from the pair. -/
theorem amp_structure {d : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n) {s t : Finset (Fin n)}
    (h : RationalOrders.amp d k n s t ≠ 0) :
    t.image Fin.val ⊆ Finset.range n ∧ (∀ j, j < k → j ∈ t.image Fin.val) ∧
      (t.image Fin.val).card = s.card ∧
      RationalOrders.amp d k n s t
        = toeplitzMinor d k (t.image Fin.val).card (t.image Fin.val)
            (tailSet n k (t.image Fin.val)) := by
  rw [RationalOrders.amp] at h ⊢
  by_cases hc : tᶜ.card = sᶜ.card
  · rw [LaplaceSet.minor_shiftPow k hc] at h ⊢
    by_cases hs : ∀ a : Fin sᶜ.card, ((tᶜ.orderEmbOfFin hc a : Fin n) : ℕ)
        = ((sᶜ.orderEmbOfFin rfl a : Fin n) : ℕ) + k
    · obtain ⟨hts, hIn, hkI, hJ⟩ := rowSet_of_shift hkn hc hs
      have hcardI : (t.image Fin.val).card = s.card := by rw [card_image_val]; exact hts
      refine ⟨hIn, hkI, hcardI, ?_⟩
      rw [ite_eq_left hs, mul_one, minor_symbolWindow_eq_toeplitzMinor d k hts, hJ, hcardI]
    · rw [ite_eq_right hs, mul_zero] at h
      exact absurd rfl h
  · rw [LaplaceSet.minor_of_card_ne _ hc, mul_zero] at h
    exact absurd rfl h

/-- **`lem:app-Laplace`, the nonnegativity clause, for the alphabet `ρ_D`.** -/
theorem amp_nonneg {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ} (hd : ∀ j, d j = superHom b a j β α)
    {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n) (hnL : n ≤ Lk)
    (hβ : ∀ i, i < b → 0 ≤ β i) (hα : ∀ i, i < a → 0 ≤ α i)
    (s t : Finset (Fin n)) : 0 ≤ RationalOrders.amp d k n s t := by
  by_cases h : RationalOrders.amp d k n s t = 0
  · rw [h]
  · obtain ⟨hIn, hkI, _, heq⟩ := amp_structure hkn h
    rw [heq, toeplitzMinor_eq_superSkewSchur_uncond hd hL hkn hnL hIn hkI]
    exact superSkewSchur_nonneg hβ hα

end Amplitude

/-! ## The two endpoint valuations

`prop:app-endpoint-orders` prices the least exponent, and the expansion turns
that into the order of vanishing of `𝒟_{n,k}` at `p = 0`.  The same expansion
read through `reflectHom` prices `p = 1` by the least `|C|`.
-/

section Valuation

/-- **`prop:app-endpoint-orders` as a statement about the exponents of
`eq:app-Laplace`.**  The least exponent carrying a positive amplitude is the raw
endpoint order `eq:app-order-raw`. -/
theorem isLeast_expCard {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b < a) (hbk : b < k) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ st.1.card = c} (Packing.rawOrder n k a b) := by
  obtain ⟨⟨I, ⟨hIn, hkI, hIpos⟩, hIcard⟩, hlb⟩ :=
    endpoint_order_uncond hd hL hkn hnL hba hbk hka hβ hα
  constructor
  · obtain ⟨st, hstpos, hstcard⟩ := exists_amp_pos hkn hIn hkI hIpos
    exact ⟨st, hstpos, by rw [hstcard, hIcard]⟩
  · rintro c ⟨st, hstpos, rfl⟩
    obtain ⟨hIn', hkI', hcard', heq⟩ := amp_structure hkn (ne_of_gt hstpos)
    refine hlb ⟨st.2.image Fin.val, ⟨hIn', hkI', ?_⟩, hcard'⟩
    rw [← heq]
    exact hstpos

/-- **The valuation of `𝒟_{n,k}` at `p = 0`.**  Whatever the least exponent of
`eq:app-Laplace` carrying a positive amplitude, it is the order of vanishing at
the origin. -/
theorem coeff_zero_of_isLeast {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hβ : ∀ i, i < b → 0 ≤ β i) (hα : ∀ i, i < a → 0 ≤ α i)
    {m : ℕ} (hm : IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ st.1.card = c} m) :
    0 < (-1 : ℝ) ^ (k * (n - m)) * (staircasePoly d k n).coeff m ∧
      ∀ j < m, (staircasePoly d k n).coeff j = 0 := by
  obtain ⟨⟨st₀, hst₀pos, hst₀card⟩, hlb⟩ := hm
  exact coeff_eq_of_fixed_sign (ι := Finset (Fin n) × Finset (Fin n)) Finset.univ
    (fun st => st.1.card) (fun st => RationalOrders.amp d k n st.1 st.2)
    (fun j => (-1 : ℝ) ^ (k * (n - j))) n
    (fun st _ => amp_nonneg hd hL hkn hnL hβ hα st.1 st.2)
    (fun _ => pow_ne_zero _ (by norm_num)) _ (staircasePoly_eq_sum d k n hd0) _
    ⟨st₀, Finset.mem_univ _, hst₀card, hst₀pos⟩
    (fun st _ hpos => hlb ⟨st, hpos, rfl⟩)

/-- **The valuation of `𝒟_{n,k}` at `p = 1`.**  The same expansion read through
`p ↦ 1-p`: the order at `p = 1` is the least `|C| = n - |I_C|` carrying a
positive amplitude. -/
theorem coeff_one_of_isLeast {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hβ : ∀ i, i < b → 0 ≤ β i) (hα : ∀ i, i < a → 0 ≤ α i)
    {m : ℕ} (hm : IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ n - st.1.card = c} m) :
    0 < (-1 : ℝ) ^ (k * m) * (reflectHom (staircasePoly d k n)).coeff m ∧
      ∀ j < m, (reflectHom (staircasePoly d k n)).coeff j = 0 := by
  obtain ⟨⟨st₀, hst₀pos, hst₀card⟩, hlb⟩ := hm
  exact coeff_eq_of_fixed_sign (ι := Finset (Fin n) × Finset (Fin n)) Finset.univ
    (fun st => n - st.1.card) (fun st => RationalOrders.amp d k n st.1 st.2)
    (fun j => (-1 : ℝ) ^ (k * j)) n
    (fun st _ => amp_nonneg hd hL hkn hnL hβ hα st.1 st.2)
    (fun _ => pow_ne_zero _ (by norm_num)) _ (reflectHom_staircasePoly_eq_sum d k n hd0) _
    ⟨st₀, Finset.mem_univ _, hst₀card, hst₀pos⟩
    (fun st _ hpos => hlb ⟨st, hpos, rfl⟩)

/-- **`prop:app-endpoint-orders`, part 2, for the polynomial `𝒟_{n,k}`.**  For
`b < k ≤ a` the order of vanishing at `p = 0` is the raw endpoint order
`eq:app-order-raw`, which `Packing.rawOrder_eq_delta0` reads as `k + δ₀(n,k)`. -/
theorem coeff_zero_endpoint {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hba : b < a) (hbk : b < k) (hka : k ≤ a)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    0 < (-1 : ℝ) ^ (k * (n - Packing.rawOrder n k a b))
        * (staircasePoly d k n).coeff (Packing.rawOrder n k a b) ∧
      ∀ j < Packing.rawOrder n k a b, (staircasePoly d k n).coeff j = 0 :=
  coeff_zero_of_isLeast hd hd0 hL hkn hnL (fun i hi => (hβ i hi).le) (fun i hi => (hα i hi).le)
    (isLeast_expCard hd hL hkn hnL hba hbk hka hβ hα)

end Valuation

/-! ## The two strata the hook criterion decides directly

Two row sets are admissible for geometric reasons rather than by the packing
count: the full window `[n]`, whose shape is an `n × k` rectangle and which is
admissible exactly at `k ≤ a`, and any set of `k ≤ b` sites, whose shape is too
short to hold a block of `b+1` rows.  The first gives `eq:app-order-one` with
`δ₁ = 0`; the second is `eq:app-order-small-k`.
-/

section Hook

/-- `belowCount` of an initial segment. -/
theorem belowCount_range (n y : ℕ) : belowCount (Finset.range n) y = min y n := by
  rw [belowCount]
  have hf : (Finset.range n).filter (fun x => x < y) = Finset.range (min n y) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [hf, Finset.card_range]
  omega

/-- `eq:app-IJ-relation` at `C = ∅`: the full row set has the full column set. -/
theorem tailSet_range (n k : ℕ) : tailSet n k (Finset.range n) = Finset.range n := by
  ext x
  simp only [mem_tailSet, Finset.mem_range]
  omega

/-- **The shape of `eq:app-lambda-mu` at `I = [n]` is an `n × k` rectangle**, and
at `k ≤ a` it holds no block of `b+1` rows by `a+1` columns. -/
theorem noBigRect_range {n k L Lk a b : ℕ} (hL : Lk + k = L) (hka : k ≤ a) :
    NoBigRect (betaDiagram (Finset.range n) L) (betaDiagram (Finset.range n) Lk) b a := by
  intro i j hmem
  rw [mem_betaDiagram, belowCount_range] at hmem ⊢
  omega

/-- **`thm:hook` on the full window.**  At `k ≤ a` the Toeplitz minor at `C = ∅`
is positive, so `eq:app-Laplace` has a nonvanishing term of exponent `|C| = 0`. -/
theorem toeplitzMinor_range_pos {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    0 < toeplitzMinor d k (Finset.range n).card (Finset.range n)
        (tailSet n k (Finset.range n)) := by
  have hIn : (Finset.range n : Finset ℕ) ⊆ Finset.range n := le_rfl
  have hkI : ∀ x, x < k → x ∈ Finset.range n := fun x hx => Finset.mem_range.2 (by omega)
  have hmu : betaDiagram (tailSet n k (Finset.range n)) Lk ≤ betaDiagram (Finset.range n) L :=
    betaDiagram_tailSet_le hL hkn hIn hkI
  rw [tailSet_range] at hmu
  rw [toeplitzMinor_eq_superSkewSchur_uncond hd hL hkn hnL hIn hkI, tailSet_range]
  exact superSkewSchur_pos hmu hβ hα (noBigRect_range hL hka)

/-- **`prop:app-order-one` on the stratum where the hook is not exhausted.**  At
`k ≤ a` the least `|C|` is `0`, so `𝒟_{n,k}` does not vanish at `p = 1`. -/
theorem isLeast_expCompl_zero {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ n - st.1.card = c} 0 := by
  refine ⟨?_, fun c _ => Nat.zero_le c⟩
  obtain ⟨st, hpos, hcard⟩ := exists_amp_pos hkn (le_rfl : (Finset.range n : Finset ℕ) ⊆ _)
    (fun x hx => Finset.mem_range.2 (by omega))
    (toeplitzMinor_range_pos hd hL hkn hnL hka hβ hα)
  refine ⟨st, hpos, ?_⟩
  rw [hcard, Finset.card_range]
  omega

/-- **`eq:app-order-small-k`, the admissibility half.**  A row set of at most `b`
sites has a shape with at most `b` rows, which cannot hold a block of `b+1`; the
minor is positive with no packing condition. -/
theorem toeplitzMinor_pos_of_card_le {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    {I : Finset ℕ} (hIn : I ⊆ Finset.range n) (hkI : ∀ x, x < k → x ∈ I) (hcard : I.card ≤ b) :
    0 < toeplitzMinor d k I.card I (tailSet n k I) := by
  rw [toeplitzMinor_eq_superSkewSchur_uncond hd hL hkn hnL hIn hkI]
  refine superSkewSchur_pos (betaDiagram_tailSet_le hL hkn hIn hkI) hβ hα ?_
  intro i j hmem
  refine absurd (YoungDiagram.mem_iff_lt_rowLen.mp hmem) ?_
  rw [rowLen_betaDiagram_of_card_le (show I.card ≤ i + b by omega)]
  omega

/-- **`eq:app-order-small-k`.**  For `k ≤ b` the least exponent of
`eq:app-Laplace` is `k`: the initial block is forced and nothing more is. -/
theorem isLeast_expCard_of_le {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hkb : k ≤ b) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ st.1.card = c} k := by
  have hIn : (Finset.range k : Finset ℕ) ⊆ Finset.range n := fun x hx =>
    Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega)
  have hkI : ∀ x, x < k → x ∈ Finset.range k := fun x hx => Finset.mem_range.2 hx
  constructor
  · obtain ⟨st, hpos, hcard⟩ := exists_amp_pos hkn hIn hkI
      (toeplitzMinor_pos_of_card_le hd hL hkn hnL hβ hα hIn hkI (by rw [Finset.card_range]; omega))
    exact ⟨st, hpos, by rw [hcard, Finset.card_range]⟩
  · rintro c ⟨st, hpos, rfl⟩
    obtain ⟨-, hkI', hcard', -⟩ := amp_structure hkn (ne_of_gt hpos)
    have hsub : Finset.range k ⊆ st.2.image Fin.val := fun x hx =>
      hkI' x (Finset.mem_range.1 hx)
    have := Finset.card_le_card hsub
    rw [Finset.card_range, hcard'] at this
    exact this

end Hook

/-! ## `eq:app-full-factor`

Two coefficient statements make a factorization: the vanishing below the order at
each endpoint gives the two divisibilities, coprimality multiplies them, and the
nonvanishing at the order says the residual misses both endpoints.
-/

section Factorization

/-- A nonzero sign times a coefficient being positive forces the coefficient to
be nonzero. -/
theorem ne_of_gt_mul {c x : ℝ} (h : 0 < c * x) : x ≠ 0 := by
  intro hx
  rw [hx, mul_zero] at h
  exact lt_irrefl 0 h

/-- From the two endpoint valuations to `eq:app-full-factor`. -/
theorem exists_residual {P : Polynomial ℝ} {e0 e1 : ℕ}
    (h0 : P.coeff e0 ≠ 0) (h0' : ∀ j < e0, P.coeff j = 0)
    (h1 : (reflectHom P).coeff e1 ≠ 0) (h1' : ∀ j < e1, (reflectHom P).coeff j = 0) :
    ∃ Q : Polynomial ℝ,
      P = Polynomial.X ^ e0 * (1 - Polynomial.X) ^ e1 * Q ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  have hrefl1 : reflectHom ((1 : Polynomial ℝ) - Polynomial.X) = Polynomial.X := by
    rw [map_sub, map_one, reflectHom_X]
    ring
  have hdvd0 : (Polynomial.X : Polynomial ℝ) ^ e0 ∣ P := Polynomial.X_pow_dvd_iff.2 h0'
  have hdvd1 : ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 ∣ P := by
    rw [← reflectHom_dvd_iff, map_pow, hrefl1]
    exact Polynomial.X_pow_dvd_iff.2 h1'
  have hcop : IsCoprime ((Polynomial.X : Polynomial ℝ) ^ e0) (((1 : Polynomial ℝ)
      - Polynomial.X) ^ e1) :=
    (IsCoprime.pow (H := ⟨1, 1, by ring⟩))
  obtain ⟨Q, hQ⟩ := hcop.mul_dvd hdvd0 hdvd1
  refine ⟨Q, hQ, fun hz => h0 ?_, fun hz => h1 ?_⟩
  · refine Polynomial.X_pow_dvd_iff.1 ?_ e0 (Nat.lt_succ_self e0)
    obtain ⟨Q', hQ'⟩ : (Polynomial.X : Polynomial ℝ) ∣ Q := by
      have := (Polynomial.dvd_iff_isRoot (a := (0 : ℝ)) (p := Q)).2 hz
      rwa [Polynomial.C_0, sub_zero] at this
    exact ⟨((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q', by rw [hQ, hQ', pow_succ]; ring⟩
  · refine Polynomial.X_pow_dvd_iff.1 ?_ e1 (Nat.lt_succ_self e1)
    obtain ⟨Q', hQ'⟩ : (Polynomial.X : Polynomial ℝ) ∣ reflectHom Q := by
      have hroot : (reflectHom Q).IsRoot 0 := by
        rw [Polynomial.IsRoot, eval_reflectHom, sub_zero]
        exact hz
      have := (Polynomial.dvd_iff_isRoot (a := (0 : ℝ)) (p := reflectHom Q)).2 hroot
      rwa [Polynomial.C_0, sub_zero] at this
    refine ⟨((1 : Polynomial ℝ) - Polynomial.X) ^ e0 * Q', ?_⟩
    rw [hQ, map_mul, map_mul, map_pow, map_pow, reflectHom_X, hrefl1, hQ', pow_succ]
    ring

/-- Every exponent of `eq:app-Laplace` carrying a positive amplitude is at least
`k`: `eq:app-initial-ones` forces the first `k` sites into the row set. -/
theorem le_card_of_amp_pos {d : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    {st : Finset (Fin n) × Finset (Fin n)} (hpos : 0 < RationalOrders.amp d k n st.1 st.2) :
    k ≤ st.1.card := by
  obtain ⟨-, hkI, hcard, -⟩ := amp_structure hkn (ne_of_gt hpos)
  have hsub : Finset.range k ⊆ st.2.image Fin.val := fun x hx => hkI x (Finset.mem_range.1 hx)
  have := Finset.card_le_card hsub
  rw [Finset.card_range, hcard] at this
  exact this

/-- **`eq:app-order-delta` for the least exponent.**  On the numerator-dominant
stratum the least exponent of `eq:app-Laplace` is `k + δ₀(n,k)`, in both the
regime `k ≤ b`, where `δ₀` vanishes, and the regime `b < k ≤ a` priced by
`lem:app-packing`. -/
theorem isLeast_expCard_delta0 {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b ≤ a) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) :
    IsLeast {c : ℕ | ∃ st : Finset (Fin n) × Finset (Fin n),
      0 < RationalOrders.amp d k n st.1 st.2 ∧ st.1.card = c}
      (k + (Packing.delta0 n k a b).toNat) := by
  rcases Nat.lt_or_ge b k with hbk | hkb
  · have hba' : b < a := by omega
    have hleast := isLeast_expCard hd hL hkn hnL hba' hbk hka hβ hα
    have hkraw : k ≤ Packing.rawOrder n k a b := by
      obtain ⟨⟨st, hpos, hcard⟩, -⟩ := hleast
      rw [← hcard]
      exact le_card_of_amp_pos hkn hpos
    have hraw := Packing.rawOrder_eq_delta0 n k a b hba' hbk hka hkn
    have hnn : 0 ≤ Packing.delta0 n k a b := by omega
    have : k + (Packing.delta0 n k a b).toNat = Packing.rawOrder n k a b := by
      have h := Int.toNat_of_nonneg hnn
      omega
    rw [this]
    exact hleast
  · rw [Packing.delta0_eq_zero_of_le n k a b hkb, Int.toNat_zero, Nat.add_zero]
    exact isLeast_expCard_of_le hd hL hkn hnL hkb hβ hα

/-- **`eq:rational-factor` on the numerator-dominant stratum.**  For a finite
rational symbol `eq:rational-f` with `b ≤ a` and rank `k ≤ a = R`, the staircase
polynomial factors as `eq:app-full-factor`, with the residual nonvanishing at
both endpoints.  Both excess exponents are as `eq:delta0` and `eq:delta1` predict;
`δ₁` vanishes identically here. -/
theorem staircasePoly_factor {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hba : b ≤ a) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * (1 - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  have hβ' : ∀ i, i < b → 0 ≤ β i := fun i hi => (hβ i hi).le
  have hα' : ∀ i, i < a → 0 ≤ α i := fun i hi => (hα i hi).le
  obtain ⟨h0, h0'⟩ := coeff_zero_of_isLeast hd hd0 hL hkn hnL hβ' hα'
    (isLeast_expCard_delta0 hd hL hkn hnL hba hka hβ hα)
  obtain ⟨h1, h1'⟩ := coeff_one_of_isLeast hd hd0 hL hkn hnL hβ' hα'
    (isLeast_expCompl_zero hd hL hkn hnL hka hβ hα)
  rw [RationalSturm.delta1_eq_zero_of_le n k a b hba, Int.toNat_zero]
  exact exists_residual (ne_of_gt_mul h0) h0' (ne_of_gt_mul h1) h1'

end Factorization

/-- On the numerator-dominant stratum the excess exponent `eq:delta0` is
nonnegative, so its `Int.toNat` is faithful. -/
theorem delta0_nonneg {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) {n k L Lk : ℕ} (hL : Lk + k = L) (hkn : k ≤ n)
    (hnL : n ≤ Lk) (hba : b ≤ a) (hka : k ≤ a) (hβ : ∀ i, i < b → 0 < β i)
    (hα : ∀ i, i < a → 0 < α i) : 0 ≤ Packing.delta0 n k a b := by
  rcases Nat.lt_or_ge b k with hbk | hkb
  · have hba' : b < a := by omega
    obtain ⟨⟨st, hpos, hcard⟩, -⟩ := isLeast_expCard hd hL hkn hnL hba' hbk hka hβ hα
    have hkraw : k ≤ Packing.rawOrder n k a b := by
      rw [← hcard]
      exact le_card_of_amp_pos hkn hpos
    have hraw := Packing.rawOrder_eq_delta0 n k a b hba' hbk hka hkn
    omega
  · rw [Packing.delta0_eq_zero_of_le n k a b hkb]

/-- **`eq:rational-factor` with the residual endpoint signs.**  On the stratum
`b ≤ a` with `k ≤ a = R` odd, the staircase polynomial factors as
`eq:app-full-factor` and the residual carries the two signs `thm:rational-sturm`
runs on: the `𝒟̂_{n,k}(0)` and `𝒟̂_{n,k}(1)` of `eq:app-full-factor`, with the
signs `prop:app-order-one` predicts. -/
theorem staircasePoly_factor_signs {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hba : b ≤ a) (hka : k ≤ a) (hk : Odd k)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * (1 - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * Q.eval 0
        ∧ 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * Q.eval 1 := by
  have hβ' : ∀ i, i < b → 0 ≤ β i := fun i hi => (hβ i hi).le
  have hα' : ∀ i, i < a → 0 ≤ α i := fun i hi => (hα i hi).le
  have hδ1 : Packing.delta1 n k a b = 0 := RationalSturm.delta1_eq_zero_of_le n k a b hba
  have hδ0 : 0 ≤ Packing.delta0 n k a b := delta0_nonneg hd hL hkn hnL hba hka hβ hα
  have hleast := isLeast_expCard_delta0 hd hL hkn hnL hba hka hβ hα
  have he0n : k + (Packing.delta0 n k a b).toNat ≤ n := by
    obtain ⟨⟨st, -, hcard⟩, -⟩ := hleast
    rw [← hcard]
    simpa using Finset.card_le_card (Finset.subset_univ st.1)
  obtain ⟨h0, h0'⟩ := coeff_zero_of_isLeast hd hd0 hL hkn hnL hβ' hα' hleast
  obtain ⟨h1, h1'⟩ := coeff_one_of_isLeast hd hd0 hL hkn hnL hβ' hα'
    (isLeast_expCompl_zero hd hL hkn hnL hka hβ hα)
  obtain ⟨Q, hQ, -, -⟩ := exists_residual (ne_of_gt_mul h0) h0' (ne_of_gt_mul h1) h1'
  have hres : RationalSturm.residualDegree n k a b
      = n - (k + (Packing.delta0 n k a b).toNat) := by
    rw [RationalSturm.residualDegree, RationalSturm.residualDegreeInt, hδ1]
    have := Int.toNat_of_nonneg hδ0
    omega
  have hQ0 : (staircasePoly d k n).coeff (k + (Packing.delta0 n k a b).toNat) = Q.eval 0 := by
    have hc : (staircasePoly d k n).coeff (0 + (k + (Packing.delta0 n k a b).toNat))
        = Q.coeff 0 := by
      rw [hQ, pow_zero, mul_one]
      exact Polynomial.coeff_X_pow_mul Q _ 0
    rw [zero_add] at hc
    rw [hc, Polynomial.coeff_zero_eq_eval_zero]
  have hQ1 : (reflectHom (staircasePoly d k n)).coeff 0 = Q.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_reflectHom, sub_zero, hQ]
    simp
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [hδ1, Int.toNat_zero]
    exact hQ
  · rw [hδ1, Int.toNat_zero, Nat.zero_add, hres, ← hQ0]
    rw [pow_mul, hk.neg_one_pow] at h0
    exact h0
  · rw [hδ1, Int.toNat_zero, pow_zero, one_mul, ← hQ1]
    rw [Nat.mul_zero, pow_zero, one_mul] at h1
    exact h1

/-! ## The duality transport

`thm:exterior-duality` reflects the spectral parameter, and with it the two
endpoint exponents: what is `p^{k+δ₀}` for a symbol is `(1-p)^{δ₀}` for its dual.
This is the step `prop:app-order-one` uses to price `p = 1` from `p = 0` on the
dual stratum, carried out at the level of the vanishing orders rather than of the
zero sets.
-/

section Transport

/-- **`prop:app-order-one`, the transport.**  Given `eq:D-duality` in its cleared
form and the factorization `eq:app-full-factor` of the dual determinant, the
determinant itself factors with the two excess exponents exchanged, and its
residual is the reflected dual residual.  No positivity, no combinatorics, and no
nonvanishing of the duality constant: the exchange is the reflection `p ↦ 1-p`
acting on `eq:app-full-factor`. -/
theorem factor_of_duality {P P' Q' : Polynomial ℝ} {c : ℝ} {k e0 e1 : ℕ}
    (hdual : ((1 : Polynomial ℝ) - Polynomial.X) ^ k * P
      = Polynomial.C c * Polynomial.X ^ k * reflectHom P')
    (hP' : P' = Polynomial.X ^ (k + e0) * ((1 : Polynomial ℝ) - Polynomial.X) ^ e1 * Q') :
    P = Polynomial.X ^ (k + e1) * ((1 : Polynomial ℝ) - Polynomial.X) ^ e0
      * (Polynomial.C c * reflectHom Q') := by
  have hrefl1 : reflectHom ((1 : Polynomial ℝ) - Polynomial.X) = Polynomial.X := by
    rw [map_sub, map_one, reflectHom_X]
    ring
  have hne : ((1 : Polynomial ℝ) - Polynomial.X) ^ k ≠ 0 :=
    pow_ne_zero _ fun hz => by
      have hd := congrArg Polynomial.natDegree hz
      rw [natDegree_one_sub_X, Polynomial.natDegree_zero] at hd
      exact one_ne_zero hd
  refine mul_left_cancel₀ hne ?_
  rw [hdual, hP']
  simp only [map_mul, map_pow, reflectHom_X, hrefl1]
  ring

/-- The reflected residual misses both endpoints exactly when the dual one
does. -/
theorem eval_reflect_ne_zero {Q' : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0) :
    (Q'.eval 1 ≠ 0 → (Polynomial.C c * reflectHom Q').eval 0 ≠ 0) ∧
      (Q'.eval 0 ≠ 0 → (Polynomial.C c * reflectHom Q').eval 1 ≠ 0) := by
  constructor <;> intro h hz <;>
    · rw [Polynomial.eval_mul, Polynomial.eval_C, eval_reflectHom] at hz
      norm_num at hz
      rcases hz with hz | hz
      · exact hc hz
      · exact h hz

/-- **`eq:rational-factor` on the denominator-dominant stratum.**  For `a ≤ b`
and `k ≤ b = R` the factorization follows from that of the dual symbol by
`eq:D-duality`: the reflection exchanges the two excess exponents, so the `δ₀`
of the dual is the `δ₁` here and conversely.  The dual side is discharged by
`staircasePoly_factor`; the duality identity is the hypothesis. -/
theorem staircasePoly_factor_dual {d d' : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd' : ∀ j, d' j = superHom a b j α β) (hd0' : d' 0 = 1) {n k L Lk : ℕ} (hL : Lk + k = L)
    (hkn : k ≤ n) (hnL : n ≤ Lk) (hab : a ≤ b) (hkb : k ≤ b)
    (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i)
    (hdual : ((1 : Polynomial ℝ) - Polynomial.X) ^ k * staircasePoly d k n
      = Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * Polynomial.X ^ k
        * reflectHom (staircasePoly d' k n)) :
    ∃ Q : Polynomial ℝ,
      staircasePoly d k n = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
          * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Q
        ∧ Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0 := by
  obtain ⟨Q', hQ', hQ'0, hQ'1⟩ := staircasePoly_factor hd' hd0' hL hkn hnL hab hkb hα hβ
  rw [← RationalSturm.delta1_eq_delta0_swap n k a b,
    RationalSturm.delta1_eq_delta0_swap n k b a] at hQ'
  have hc : ((-1 : ℝ) ^ (k * (n + 1))) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * reflectHom Q',
    factor_of_duality hdual hQ', ?_, ?_⟩
  · exact (eval_reflect_ne_zero hc).1 hQ'1
  · exact (eval_reflect_ne_zero hc).2 hQ'0

end Transport

/-! ## `eq:D-duality` for the staircase polynomial

`EdreiDuality.det_staircase_dual` is `eq:D-duality` for an abstract coefficient
sequence obeying `eq:B-duality`.  These two lemmas put it into the coordinates
this module works in: `staircasePoly` on the left, `reflectHom (staircasePoly)`
on the right.
-/

section DualitySupply

/-- `eq:dualJT-main` in the `staircaseMatrix` coordinates of `EdreiDuality`.  On
the staircase domain the guard `n + j < i` of `staircaseEntry` never fires. -/
theorem staircaseMinor_eq_det_staircaseMatrix {R : Type*} [CommRing R] (p : R) (d : ℕ → R)
    {k n : ℕ} (hkn : k ≤ n) :
    staircaseMinor p d k n
      = (staircaseMatrix (fun m => PowerSeries.coeff m (pencilInv p d)) n k).det := by
  rw [staircaseMinor]
  congr 1
  refine Matrix.ext fun i j => ?_
  have hik : (i : ℕ) < k := i.isLt
  have hidx : n + (j : ℕ) - (i : ℕ) = n - (i : ℕ) + (j : ℕ) := by omega
  simp only [Matrix.of_apply, staircaseEntry, staircaseMatrix_apply]
  rw [ite_eq_right (by omega), hidx]

/-- The reflected staircase polynomial is the staircase of the pencil taken at
`1 - p`: `pencilInv` is natural under the ring map `reflectHom`. -/
theorem reflectHom_staircasePoly (d : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    reflectHom (staircasePoly d k n)
      = (staircaseMatrix (fun m => PowerSeries.coeff m
          (pencilInv ((1 : Polynomial ℝ) - Polynomial.X) (fun j => Polynomial.C (d j)))) n k).det
        := by
  have hnat : ∀ m : ℕ, reflectHom (PowerSeries.coeff m
      (pencilInv (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j))))
      = PowerSeries.coeff m (pencilInv ((1 : Polynomial ℝ) - Polynomial.X)
        (fun j => Polynomial.C (d j))) := by
    intro m
    have h := congrArg (PowerSeries.coeff m)
      (pencilInv_map (reflectHom (R := ℝ)) (Polynomial.X : Polynomial ℝ)
        (fun j => Polynomial.C (d j)))
    rw [PowerSeries.coeff_map] at h
    rw [h]
    simp only [reflectHom_X, reflectHom_C]
  rw [staircasePoly, staircaseMinor_eq_det_staircaseMatrix _ _ hkn, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, staircaseMatrix_apply]
  exact hnat _

/-- **`eq:D-duality` for the staircase polynomials**, given `eq:B-duality` for
their coefficient sequences.  This is `EdreiDuality.det_staircase_dual` in the
coordinates above: nothing is assumed of either sequence beyond the scalar
relation `lem:scalar-duality`. -/
theorem duality_of_coeff (d d' : ℕ → ℝ) {k n : ℕ} (hkn : k ≤ n)
    (hB : ∀ m, 1 ≤ m →
      ((1 : Polynomial ℝ) - Polynomial.X) * PowerSeries.coeff m
          (pencilInv (Polynomial.X : Polynomial ℝ) (fun j => Polynomial.C (d j)))
        = (-1) ^ (m + 1) * (Polynomial.X * PowerSeries.coeff m
            (pencilInv ((1 : Polynomial ℝ) - Polynomial.X) (fun j => Polynomial.C (d' j))))) :
    ((1 : Polynomial ℝ) - Polynomial.X) ^ k * staircasePoly d k n
      = Polynomial.C ((-1 : ℝ) ^ (k * (n + 1))) * Polynomial.X ^ k
        * reflectHom (staircasePoly d' k n) := by
  have hmain := det_staircase_dual hB hkn
  rw [staircasePoly, staircaseMinor_eq_det_staircaseMatrix _ _ hkn,
    reflectHom_staircasePoly d' hkn]
  rw [hmain]
  simp only [map_pow, map_neg, map_one]

end DualitySupply

/-- **`IsRationalStaircase`'s three endpoint fields, discharged.**  On the
numerator-dominant stratum a residual family exists satisfying `eq:app-full-factor`
together with the two residual endpoint signs, at every `n ≥ k`.  These are the
`factor`, `sign_zero` and `sign_one` fields of
`RationalSturm.IsRationalStaircase`, for the rational symbol `eq:rational-f` with
`b ≤ a` and odd rank `k ≤ a = R`. -/
theorem exists_residual_family {d : ℕ → ℝ} {b a : ℕ} {β α : ℕ → ℝ}
    (hd : ∀ j, d j = superHom b a j β α) (hd0 : d 0 = 1) {k : ℕ} (hba : b ≤ a) (hka : k ≤ a)
    (hk : Odd k) (hβ : ∀ i, i < b → 0 < β i) (hα : ∀ i, i < a → 0 < α i) :
    ∃ Dh : ℕ → Polynomial ℝ,
      (∀ n, k ≤ n → staircasePoly d k n
          = Polynomial.X ^ (k + (Packing.delta0 n k a b).toNat)
            * ((1 : Polynomial ℝ) - Polynomial.X) ^ (Packing.delta1 n k a b).toNat * Dh n)
      ∧ (∀ n, k ≤ n → 0 < (-1 : ℝ) ^ ((Packing.delta1 n k a b).toNat
            + RationalSturm.residualDegree n k a b) * (Dh n).eval 0)
      ∧ (∀ n, k ≤ n → 0 < (-1 : ℝ) ^ (Packing.delta1 n k a b).toNat * (Dh n).eval 1) := by
  classical
  choose! Dh hfac hs0 hs1 using fun (n : ℕ) (hn : k ≤ n) =>
    staircasePoly_factor_signs hd hd0 (Lk := n) (L := n + k) rfl hn le_rfl hba hka hk hβ hα
  exact ⟨Dh, hfac, hs0, hs1⟩

/-! ## Axiom footprint -/

section AxiomGuards

/-- info: 'EdreiClass.RationalFactor.staircasePoly_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_eq_sum

/--
info: 'EdreiClass.RationalFactor.minor_symbolWindow_eq_toeplitzMinor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minor_symbolWindow_eq_toeplitzMinor

/-- info: 'EdreiClass.RationalFactor.amp_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amp_nonneg

/-- info: 'EdreiClass.RationalFactor.isLeast_expCard_delta0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_expCard_delta0

/-- info: 'EdreiClass.RationalFactor.isLeast_expCompl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLeast_expCompl_zero

/-- info: 'EdreiClass.RationalFactor.staircasePoly_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_factor

/-- info: 'EdreiClass.RationalFactor.staircasePoly_factor_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_factor_signs

/-- info: 'EdreiClass.RationalFactor.exists_residual_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_residual_family

/-- info: 'EdreiClass.RationalFactor.factor_of_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factor_of_duality

/-- info: 'EdreiClass.RationalFactor.duality_of_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms duality_of_coeff

/-- info: 'EdreiClass.RationalFactor.staircasePoly_factor_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms staircasePoly_factor_dual

end AxiomGuards

end RationalFactor

end EdreiClass
