/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Boundary

/-!
# Grid evaluation and pinned matrix entries

Formalizes the grid evaluation and entry-count formula of `shields-2026-skew-ribbon-tensor.tex`,
section `sec:pinned` (`eq:entry`, `eq:grid-count`).

Defines `evalGrid`, `pderivNat`, `deltaChi`, `pinnedEntry`, `pinnedMatrix` (`eq:entry`), and
`multFact`, and proves `coeff_pinnedMatrix` (`eq:grid-count`), `pinnedMatrix_isLowerTri`,
`pinnedMatrix_eq_zero_iff`, and `mult_eq_of_eq_or_rev`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial Matrix

/-! ### Grid evaluation and pinned entries (`eq:entry`) -/

/-- Grid evaluation `Lam →+* GridRing`, sending `h_j` to `x_{j / d}` when `d ∣ j` and `j / d < m`,
and to `0` otherwise (`sec:pinned`). -/
noncomputable def evalGrid (d m : ℕ) : Lam →+* GridRing :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℚ))
    (fun j : ℕ+ =>
      if d ∣ (j : ℕ) ∧ (j : ℕ) / d < m then MvPolynomial.X ((j : ℕ) / d) else 0)

theorem evalGrid_hgen (d m j : ℕ) :
    evalGrid d m (hgen j) =
      if j = 0 then 1 else if d ∣ j ∧ j / d < m then MvPolynomial.X (j / d) else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hgen]
  · have h : hgen j = MvPolynomial.X (Nat.toPNat j hj) := by
      simp only [hgen, hj, dite_true]; rfl
    have hval : ((Nat.toPNat j hj : ℕ+) : ℕ) = j := rfl
    rw [h, evalGrid, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ite_eq_right hj.ne', hval]

theorem evalGrid_hgen_mul {d m k : ℕ} (hd : 0 < d) (hk0 : 0 < k) (hkm : k < m) :
    evalGrid d m (hgen (d * k)) = MvPolynomial.X k := by
  have hdk : d * k ≠ 0 := (Nat.mul_pos hd hk0).ne'
  rw [evalGrid_hgen, ite_eq_right hdk, ite_eq_left ⟨dvd_mul_right d k, by
    rwa [Nat.mul_div_cancel_left _ hd]⟩, Nat.mul_div_cancel_left _ hd]

theorem evalGrid_hgen_of_not_dvd {d m i : ℕ} (hnd : ¬ d ∣ i) :
    evalGrid d m (hgen i) = 0 := by
  have hi0 : i ≠ 0 := fun h => by subst h; exact hnd (dvd_zero d)
  rw [evalGrid_hgen, ite_eq_right hi0, ite_eq_right (fun h => hnd h.1)]

/-- Partial derivative with respect to `h_i` in `Lam`, vanishing when `i = 0`. -/
noncomputable def pderivNat (i : ℕ) (p : Lam) : Lam :=
  if hi : 0 < i then MvPolynomial.pderiv (Nat.toPNat i hi) p else 0

/-- The scaled difference `Δχ = γ_v (χ_F - χ_{G'})` of `eq:entry`. -/
noncomputable def deltaChi (N d v : ℕ) (γ : ZMod d → ℤ) (F G' : Finset ℕ) : Lam :=
  (γ (v : ZMod d) : Lam) * (signedChi N F - signedChi N G')

/-- Entry `(ℓ, j)` of the pinned multiplication matrix `J^{(r)}` (`eq:entry`). -/
noncomputable def pinnedEntry (N d m u v r : ℕ) (γ : ZMod d → ℤ) (F G' : Finset ℕ)
    (ℓ j : ℕ) : GridRing :=
  evalGrid d m (pderivNat (N - r - d * ℓ) (pderivNat u (pderivNat (v + d * j)
    (deltaChi N d v γ F G'))))

/-- The pinned multiplication matrix `J^{(r)}` (`eq:entry`). -/
noncomputable def pinnedMatrix (N d m u v r : ℕ) (γ : ZMod d → ℤ) (F G' : Finset ℕ) :
    Matrix (Fin m) (Fin m) GridRing :=
  Matrix.of fun ℓ j => pinnedEntry N d m u v r γ F G' ℓ.val j.val

theorem pinnedEntry_eq_pderiv {N d m u v r ℓ j : ℕ} {γ : ZMod d → ℤ} {F G' : Finset ℕ}
    (ha : 0 < N - r - d * ℓ) (hb : 0 < u) (hc : 0 < v + d * j) :
    pinnedEntry N d m u v r γ F G' ℓ j =
      evalGrid d m (MvPolynomial.pderiv (Nat.toPNat (N - r - d * ℓ) ha)
        (MvPolynomial.pderiv (Nat.toPNat u hb)
          (MvPolynomial.pderiv (Nat.toPNat (v + d * j) hc) (deltaChi N d v γ F G')))) := by
  simp only [pinnedEntry, pderivNat, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc]

theorem pderiv_comm_lam (a b : ℕ+) (p : Lam) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b p) =
      MvPolynomial.pderiv b (MvPolynomial.pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero,
      Derivation.map_algebraMap, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    have hkx : ∀ x : ℕ+, MvPolynomial.pderiv x (MvPolynomial.X k : Lam) =
        if k = x then 1 else 0 := fun x => by
      by_cases h : k = x
      · subst h; rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self]
      · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne h]
    have hzero : ∀ x y : ℕ+,
        MvPolynomial.pderiv x (MvPolynomial.pderiv y (MvPolynomial.X k : Lam)) = 0 := fun x y => by
      rw [hkx y]; split_ifs <;> simp
    rw [hzero a b, hzero b a, hp]; ring

theorem pderiv_intCast_mul (x : ℕ+) (c : ℤ) (p : Lam) :
    MvPolynomial.pderiv x ((c : Lam) * p) = (c : Lam) * MvPolynomial.pderiv x p := by
  have hc : (c : Lam) = algebraMap ℤ Lam c := by simp
  rw [hc, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem pderivNat_intCast_mul (i : ℕ) (c : ℤ) (p : Lam) :
    pderivNat i ((c : Lam) * p) = (c : Lam) * pderivNat i p := by
  unfold pderivNat
  split_ifs
  · exact pderiv_intCast_mul _ c p
  · rw [mul_zero]

theorem pderivNat_sub (i : ℕ) (p q : Lam) :
    pderivNat i (p - q) = pderivNat i p - pderivNat i q := by
  unfold pderivNat
  split_ifs
  · exact map_sub _ p q
  · rw [sub_self]

/-! ### Grid coefficient formula (`eq:grid-count`) -/

/-- Multiplicity factorial `μ_B = ∏_{x ∈ B} (count_B x)!`. -/
def multFact (B : Multiset ℕ) : ℕ :=
  ∏ x ∈ B.toFinset, (B.count x).factorial

theorem multFact_pos (B : Multiset ℕ) : 0 < multFact B :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

private theorem pderiv_monomial_toFinsupp (x : ℕ+) (M : Multiset ℕ+) :
    MvPolynomial.pderiv x (MvPolynomial.monomial M.toFinsupp (1 : ℤ)) =
      ((M.count x : ℤ) : Lam) *
        MvPolynomial.monomial (M.toFinsupp - Finsupp.single x (1 : ℕ)) (1 : ℤ) := by
  induction M using Multiset.induction with
  | empty =>
    simp only [map_zero, MvPolynomial.monomial_zero', Multiset.count_zero, Nat.cast_zero,
      Int.cast_zero, zero_mul]
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  | cons a M ih =>
    have hadd : (a ::ₘ M).toFinsupp = Finsupp.single a (1 : ℕ) + M.toFinsupp := by
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    rw [hadd, ← one_mul (1 : ℤ), ← MvPolynomial.monomial_mul_monomial, mul_one,
      show MvPolynomial.monomial (Finsupp.single a (1 : ℕ)) (1 : ℤ) = MvPolynomial.X a from rfl,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    by_cases hax : a = x
    · subst hax
      have hsub :
          Finsupp.single a (1 : ℕ) + M.toFinsupp - Finsupp.single a (1 : ℕ) = M.toFinsupp := by
        ext y; simp
      rw [MvPolynomial.pderiv_X_self, mul_one,
        show ((a ::ₘ M).count a : ℤ) = (M.count a : ℤ) + 1 by simp, hsub]
      by_cases haM : a ∈ M
      · have hM :
            Finsupp.single a (1 : ℕ) + (M.toFinsupp - Finsupp.single a (1 : ℕ)) = M.toFinsupp := by
          ext y
          by_cases hy : y = a
          · subst hy
            have hpos : 0 < M.count y := Multiset.count_pos.mpr haM
            simp; omega
          · simp [hy]
        rw [show MvPolynomial.X a * (((M.count a : ℤ) : Lam) *
            MvPolynomial.monomial (M.toFinsupp - Finsupp.single a (1 : ℕ)) (1 : ℤ)) =
            ((M.count a : ℤ) : Lam) * MvPolynomial.monomial M.toFinsupp (1 : ℤ) by
          rw [MvPolynomial.X]
          calc _ = ((M.count a : ℤ) : Lam) *
                (MvPolynomial.monomial (Finsupp.single a (1 : ℕ)) 1 *
                  MvPolynomial.monomial (M.toFinsupp - Finsupp.single a (1 : ℕ)) 1) := by ring
            _ = _ := by rw [MvPolynomial.monomial_mul_monomial, mul_one, hM]]
        push_cast; ring
      · rw [Multiset.count_eq_zero.mpr haM]; push_cast; ring
    · rw [MvPolynomial.pderiv_X_of_ne hax, mul_zero, add_zero,
        show ((a ::ₘ M).count x : ℤ) = (M.count x : ℤ) by
          simp [Ne.symm hax]]
      have hsub : Finsupp.single a (1 : ℕ) + (M.toFinsupp - Finsupp.single x (1 : ℕ)) =
          Finsupp.single a (1 : ℕ) + M.toFinsupp - Finsupp.single x (1 : ℕ) := by
        ext y
        by_cases hya : y = a
        · subst hya; simp [hax]
        · simp [hya]
      rw [MvPolynomial.X]
      calc _ = ((M.count x : ℤ) : Lam) *
            (MvPolynomial.monomial (Finsupp.single a (1 : ℕ)) 1 *
              MvPolynomial.monomial (M.toFinsupp - Finsupp.single x (1 : ℕ)) 1) := by ring
        _ = _ := by rw [MvPolynomial.monomial_mul_monomial, mul_one, hsub]

private theorem pderiv_monomial_one (x : ℕ+) (s : ℕ+ →₀ ℕ) :
    MvPolynomial.pderiv x (MvPolynomial.monomial s (1 : ℤ)) =
      ((s x : ℤ) : Lam) * MvPolynomial.monomial (s - Finsupp.single x (1 : ℕ)) (1 : ℤ) := by
  have hs : s = (Finsupp.toMultiset s).toFinsupp := by
    ext y; rw [Multiset.toFinsupp_apply, Finsupp.count_toMultiset]
  conv_lhs => rw [hs]
  rw [pderiv_monomial_toFinsupp]
  simp only [← hs, Finsupp.count_toMultiset]

/-- Falling-factorial scalar produced by `∂_a ∂_b ∂_c` acting on the monomial of exponent `s`. -/
private def fallCoeff3 (a b c : ℕ+) (s : ℕ+ →₀ ℕ) : ℕ :=
  s c * (s b - if b = c then 1 else 0) *
    (s a - (if a = c then 1 else 0) - (if a = b then 1 else 0))

private theorem pderiv_three_monomial (a b c : ℕ+) (s : ℕ+ →₀ ℕ) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b (MvPolynomial.pderiv c
      (MvPolynomial.monomial s (1 : ℤ)))) =
      ((fallCoeff3 a b c s : ℤ) : Lam) *
        MvPolynomial.monomial
          (s - (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1)) (1 : ℤ) := by
  set s₁ : ℕ+ →₀ ℕ := s - Finsupp.single c (1 : ℕ)
  set s₂ : ℕ+ →₀ ℕ := s₁ - Finsupp.single b (1 : ℕ)
  have hs₁b : s₁ b = s b - if b = c then 1 else 0 := by
    simp only [s₁, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
  have hs₂a : s₂ a = s a - (if a = c then 1 else 0) - (if a = b then 1 else 0) := by
    simp only [s₂, s₁, Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
  have hsub : s₂ - Finsupp.single a (1 : ℕ) =
      s - (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1) := by
    ext y
    simp only [s₂, s₁, Finsupp.tsub_apply, Finsupp.add_apply]
    omega
  rw [pderiv_monomial_one c s, pderiv_intCast_mul, pderiv_monomial_one b s₁,
    pderiv_intCast_mul, pderiv_intCast_mul, pderiv_monomial_one a s₂, hsub]
  have hcast : ((s c : ℤ) : Lam) * ((s₁ b : ℤ) : Lam) * ((s₂ a : ℤ) : Lam) =
      ((fallCoeff3 a b c s : ℤ) : Lam) := by
    unfold fallCoeff3
    rw [hs₁b, hs₂a]
    push_cast
    rfl
  rw [← mul_assoc, ← mul_assoc, hcast]

private theorem fallCoeff3_eq_zero_of_not_le (a b c : ℕ+) (s : ℕ+ →₀ ℕ)
    (hnot : ¬ (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1) ≤ s) :
    fallCoeff3 a b c s = 0 := by
  by_contra hne
  apply hnot
  unfold fallCoeff3 at hne
  have h1 : 0 < s c := by by_contra h; simp [show s c = 0 by omega] at hne
  have h2 : 0 < s b - if b = c then 1 else 0 := by
    by_contra h; simp [show s b - (if b = c then 1 else 0) = 0 by omega] at hne
  have h3 : 0 < s a - (if a = c then 1 else 0) - (if a = b then 1 else 0) := by
    by_contra h
    simp [show s a - (if a = c then 1 else 0) - (if a = b then 1 else 0) = 0 by omega] at hne
  intro y
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hya : a = y <;> by_cases hyb : b = y <;> by_cases hyc : c = y
  · subst hya hyb hyc; simp at h3 ⊢; omega
  · subst hya hyb; simp [hyc, Ne.symm hyc] at h3 ⊢; omega
  · subst hya hyc; simp [hyb, Ne.symm hyb] at h3 ⊢; omega
  · subst hya; simp [hyb, Ne.symm hyb, hyc, Ne.symm hyc] at h3 ⊢; omega
  · subst hyb hyc; simp [hya] at h2 ⊢; omega
  · subst hyb; simp [hya, hyc, Ne.symm hyc] at h2 ⊢; omega
  · subst hyc; simp [hya, hyb]; omega
  · simp [hya, hyb, hyc]

private theorem multFact_three (x y z : ℕ) :
    multFact ({x, y, z} : Multiset ℕ) =
      if x = y ∧ y = z then 6 else if x = y ∨ x = z ∨ y = z then 2 else 1 := by
  unfold multFact
  rcases eq_or_ne x y with rfl | hxy <;> rcases eq_or_ne x z with rfl | hxz
  · rw [show ({x, x, x} : Multiset ℕ).toFinset = {x} by ext w; simp, Finset.prod_singleton,
      show ({x, x, x} : Multiset ℕ).count x = 3 by simp]; simp [Nat.factorial]
  · rw [show ({x, x, z} : Multiset ℕ).toFinset = {x, z} by ext w; simp, Finset.prod_pair hxz,
      show ({x, x, z} : Multiset ℕ).count x = 2 by simp [hxz],
      show ({x, x, z} : Multiset ℕ).count z = 1 by simp [hxz.symm]]; simp [hxz]
  · rw [show ({x, y, x} : Multiset ℕ).toFinset = {x, y} by ext w; simp; tauto, Finset.prod_pair hxy,
      show ({x, y, x} : Multiset ℕ).count x = 2 by simp [hxy],
      show ({x, y, x} : Multiset ℕ).count y = 1 by simp [hxy.symm]]; simp [hxy]
  · rcases eq_or_ne y z with rfl | hyz
    · rw [show ({x, y, y} : Multiset ℕ).toFinset = {x, y} by ext w; simp, Finset.prod_pair hxy,
        show ({x, y, y} : Multiset ℕ).count x = 1 by simp [hxy],
        show ({x, y, y} : Multiset ℕ).count y = 2 by simp [hxy.symm]]; simp [hxy]
    · have hs : ({x, y, z} : Multiset ℕ).toFinset = {x, y, z} := by ext w; simp
      rw [hs, Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz,
        show ({x, y, z} : Multiset ℕ).count x = 1 by simp [hxy, hxz],
        show ({x, y, z} : Multiset ℕ).count y = 1 by simp [hxy.symm, hyz],
        show ({x, y, z} : Multiset ℕ).count z = 1 by simp [hxz.symm, hyz.symm]]
      simp [hxy, hxz, hyz]

private theorem fallCoeff3_of_zero_rem (a b c : ℕ+) (r : ℕ+ →₀ ℕ)
    (hra : r a = 0) (hrb : r b = 0) (hrc : r c = 0) :
    fallCoeff3 a b c (Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1 + r) =
      multFact ({(a : ℕ), (b : ℕ), (c : ℕ)} : Multiset ℕ) := by
  unfold fallCoeff3
  simp only [Finsupp.add_apply, hra, hrb, hrc, add_zero, Finsupp.single_apply]
  rw [multFact_three]
  rcases eq_or_ne a b with rfl | hab <;> rcases eq_or_ne a c with rfl | hac
  · simp
  · have h1 : (a : ℕ) ≠ (c : ℕ) := fun h => hac (PNat.coe_injective h)
    simp [hac, hac.symm, h1]
  · have h1 : (a : ℕ) ≠ (b : ℕ) := fun h => hab (PNat.coe_injective h)
    simp [hab, hab.symm, h1]
  · rcases eq_or_ne b c with rfl | hbc
    · have h1 : (a : ℕ) ≠ (b : ℕ) := fun h => hab (PNat.coe_injective h)
      simp [hab, hab.symm, h1]
    · have h1 : (a : ℕ) ≠ (b : ℕ) := fun h => hab (PNat.coe_injective h)
      have h2 : (a : ℕ) ≠ (c : ℕ) := fun h => hac (PNat.coe_injective h)
      have h3 : (b : ℕ) ≠ (c : ℕ) := fun h => hbc (PNat.coe_injective h)
      simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm, h1, h2, h3]

private theorem weightedDeg_add (s₁ s₂ : ℕ+ →₀ ℕ) :
    (∑ x ∈ (s₁ + s₂).support, (x : ℕ) * (s₁ + s₂) x) =
      (∑ x ∈ s₁.support, (x : ℕ) * s₁ x) + (∑ x ∈ s₂.support, (x : ℕ) * s₂ x) := by
  set U := s₁.support ∪ s₂.support
  have hsub : ∀ s : ℕ+ →₀ ℕ, s.support ⊆ U → (∑ x ∈ s.support, (x : ℕ) * s x) =
      ∑ x ∈ U, (x : ℕ) * s x := fun s hs =>
    Finset.sum_subset hs fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
  rw [hsub (s₁ + s₂) Finsupp.support_add, hsub s₁ Finset.subset_union_left,
    hsub s₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.add_apply, mul_add]

private theorem weightedDeg_toFinsupp (L : Multiset ℕ+) :
    (∑ x ∈ L.toFinsupp.support, (x : ℕ) * L.toFinsupp x) =
      (L.map (fun x : ℕ+ => (x : ℕ))).sum := by
  induction L using Multiset.induction with
  | empty => simp
  | cons x L' ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, weightedDeg_add,
      Finsupp.support_single (a := x) Nat.one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, mul_one]

private theorem weightedDeg_posParts {M : Multiset ℕ} (hM : ∀ x ∈ M, 0 < x) :
    (∑ x ∈ (posParts M).toFinsupp.support, (x : ℕ) * (posParts M).toFinsupp x) = M.sum := by
  rw [weightedDeg_toFinsupp, map_val_posParts hM]

private theorem posParts_map_val_pnat (L : Multiset ℕ+) :
    posParts (L.map (fun x : ℕ+ => (x : ℕ))) = L := by
  induction L using Multiset.induction with
  | empty => simp [posParts]
  | cons x L ih =>
    rw [Multiset.map_cons, posParts_cons_pos x.pos, ih]
    exact congrArg (· ::ₘ L) (Subtype.ext rfl)

private theorem posParts_add_pos {B R : Multiset ℕ} (hB : ∀ x ∈ B, 0 < x) :
    posParts (B + R) = posParts B + posParts R := by
  induction B using Multiset.induction with
  | empty => simp [posParts]
  | cons x B' ih =>
    have hx0 := hB x (Multiset.mem_cons_self _ _)
    rw [Multiset.cons_add, posParts_cons_pos hx0, posParts_cons_pos hx0,
      ih (fun y hy => hB y (Multiset.mem_cons_of_mem hy)), Multiset.cons_add]

private theorem sum_map_mul_left (d : ℕ) (μ : Multiset ℕ) :
    (μ.map (d * ·)).sum = d * μ.sum := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons x t ih => simp [ih, mul_add]

private theorem prod_X_grid_eq_monomial (μ : Multiset ℕ) :
    (μ.map (fun p => (MvPolynomial.X p : GridRing))).prod =
      MvPolynomial.monomial μ.toFinsupp (1 : ℚ) := by
  induction μ using Multiset.induction with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
      Multiset.toFinsupp_singleton, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

private theorem posParts_B_eq (a b c : ℕ+) :
    posParts ({(a : ℕ), (b : ℕ), (c : ℕ)} : Multiset ℕ) = {a, b, c} := by
  rw [show ({(a : ℕ), (b : ℕ), (c : ℕ)} : Multiset ℕ) =
      (a : ℕ) ::ₘ (b : ℕ) ::ₘ (c : ℕ) ::ₘ 0 from rfl,
    posParts_cons_pos a.pos, posParts_cons_pos b.pos, posParts_cons_pos c.pos]
  simp [posParts]; rfl

private theorem single_three_toFinsupp (a b c : ℕ+) :
    Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1 =
      ({a, b, c} : Multiset ℕ+).toFinsupp := by
  have h : ({a, b, c} : Multiset ℕ+) = ({a} : Multiset ℕ+) + {b} + {c} := by
    rw [add_assoc, Multiset.singleton_add, Multiset.singleton_add]; rfl
  rw [h, map_add, map_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton,
    Multiset.toFinsupp_singleton]

open Classical in
private theorem coeff_three_pderiv_evalGrid {d m : ℕ} (hd : 0 < d)
    {a b c : ℕ+} (hnd_a : ¬ d ∣ (a : ℕ)) (hnd_b : ¬ d ∣ (b : ℕ)) (hnd_c : ¬ d ∣ (c : ℕ))
    (M : Multiset ℕ) (hM_pos : ∀ p ∈ M, 0 < p) (hM_sum : M.sum = d * m) (s : ℕ →₀ ℕ) :
    let B : Multiset ℕ := {(a : ℕ), (b : ℕ), (c : ℕ)}
    (evalGrid d m (MvPolynomial.pderiv a (MvPolynomial.pderiv b (MvPolynomial.pderiv c
        ((M.map hgen).prod))))).coeff s =
      if ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ M = B + ν.map (d * ·) then
        (multFact B : ℚ) else 0 := by
  intro B
  set t : ℕ+ →₀ ℕ := Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1
  set ms : ℕ+ →₀ ℕ := (posParts M).toFinsupp
  have ht_eq : t = (posParts B).toFinsupp := by
    simp only [t, B, posParts_B_eq, single_three_toFinsupp]
  have hB_mem_pos : ∀ x ∈ B, 0 < x := fun x hx => by
    simp only [B, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact a.pos
    · exact b.pos
    · exact c.pos
  rw [prod_hgen_eq, prod_X_eq_monomial, pderiv_three_monomial]
  by_cases htle : t ≤ ms
  · set r : ℕ+ →₀ ℕ := ms - t
    have hms_eq : ms = t + r := by
      ext y; have := htle y; simp only [r, Finsupp.add_apply, Finsupp.tsub_apply]; omega
    set R' : Multiset ℕ+ := Finsupp.toMultiset r
    set R : Multiset ℕ := R'.map (fun x : ℕ+ => (x : ℕ))
    have hR'_toFinsupp : R'.toFinsupp = r := by
      ext y; rw [Multiset.toFinsupp_apply, Finsupp.count_toMultiset]
    have hR_pos : ∀ q ∈ R, 0 < q := fun q hq => by
      obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hq; exact x.pos
    have hR_pp : posParts R = R' := posParts_map_val_pnat R'
    have hM_eq : M = B + R := by
      have hpp := Multiset.toFinsupp.injective (by
        rw [map_add, ← ht_eq, hR'_toFinsupp]; exact hms_eq :
        (posParts M).toFinsupp = (posParts B + R').toFinsupp)
      have h1 := map_val_posParts hM_pos
      rw [hpp, Multiset.map_add, map_val_posParts hB_mem_pos] at h1
      exact h1.symm
    have hmon_R : MvPolynomial.monomial r (1 : ℤ) = (R.map hgen).prod := by
      rw [← hR'_toFinsupp, ← prod_X_eq_monomial, ← hR_pp, prod_hgen_eq]
    rw [hmon_R, map_mul, map_multiset_prod, Multiset.map_map]
    by_cases hRdvd : ∀ q ∈ R, d ∣ q
    · have hr0 : ∀ x ∈ ({a, b, c} : Finset ℕ+), r x = 0 := fun x hx => by
        by_contra hne
        have hxR' : x ∈ R' := Multiset.count_pos.mp
          (by rw [Finsupp.count_toMultiset]; exact Nat.pos_of_ne_zero hne)
        have hdvd := hRdvd _ (Multiset.mem_map.mpr ⟨x, hxR', rfl⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> contradiction
      have hms_t : fallCoeff3 a b c ms = multFact B := by
        rw [hms_eq]
        exact fallCoeff3_of_zero_rem a b c r (hr0 a (by simp)) (hr0 b (by simp)) (hr0 c (by simp))
      have hcast : evalGrid d m (((fallCoeff3 a b c ms : ℤ) : Lam)) =
          MvPolynomial.C (multFact B : ℚ) := by
        rw [hms_t, map_intCast]; simp
      set μ : Multiset ℕ := R.map (· / d)
      have hμ_pos : ∀ p ∈ μ, 0 < p := fun p hp => by
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
        exact Nat.div_pos (Nat.le_of_dvd (hR_pos q hq) (hRdvd q hq)) hd
      have hμ_map : μ.map (d * ·) = R := by
        rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id R]
        exact Multiset.map_congr rfl fun q hq => Nat.mul_div_cancel' (hRdvd q hq)
      have hR_sum_lt : R.sum < d * m := by
        have hsum := congrArg Multiset.sum hM_eq; rw [Multiset.sum_add] at hsum
        have haB : (a : ℕ) ∈ B := Multiset.mem_cons_self _ _
        have hBpos : 0 < B.sum := lt_of_lt_of_le a.pos (Multiset.le_sum_of_mem haB)
        omega
      have hμ_sum_lt : μ.sum < m := by
        have hds : d * μ.sum = R.sum := by rw [← sum_map_mul_left, hμ_map]
        exact (Nat.mul_lt_mul_left hd).mp (hds.trans_lt hR_sum_lt)
      have hprod_eval :
          (R.map (evalGrid d m ∘ hgen)).prod = MvPolynomial.monomial μ.toFinsupp (1 : ℚ) := by
        have hvars :
            (μ.map (d * ·)).map (evalGrid d m ∘ hgen) =
              μ.map (fun p => (MvPolynomial.X p : GridRing)) := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun p hp => evalGrid_hgen_mul hd (hμ_pos p hp)
            (lt_of_le_of_lt (Multiset.le_sum_of_mem hp) hμ_sum_lt)
        rw [hμ_map] at hvars
        rw [hvars, prod_X_grid_eq_monomial]
      rw [hcast, hprod_eval, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hiff : μ.toFinsupp = s ↔
          ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ M = B + ν.map (d * ·) :=
        ⟨fun hs => ⟨μ, hμ_pos, hs, by rw [hM_eq, hμ_map]⟩, fun ⟨ν, _, hνs, hMν⟩ => by
          have hRν : R = ν.map (d * ·) := add_left_cancel (a := B) (by rw [← hM_eq, hMν])
          have hμν : μ = ν := by
            rw [show μ = R.map (· / d) from rfl, hRν, Multiset.map_map]
            conv_rhs => rw [← Multiset.map_id ν]
            exact Multiset.map_congr rfl fun p _ => Nat.mul_div_cancel_left p hd
          rw [hμν, hνs]⟩
      by_cases hcond : μ.toFinsupp = s
      · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond), mul_one]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h)), mul_zero]
    · push Not at hRdvd; obtain ⟨q, hqR, hqnd⟩ := hRdvd
      have hz : (R.map (evalGrid d m ∘ hgen)).prod = 0 :=
        Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨q, hqR, evalGrid_hgen_of_not_dvd hqnd⟩)
      have hno : ¬ ∃ ν : Multiset ℕ,
          (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ M = B + ν.map (d * ·) := by
        rintro ⟨ν, _, _, hMν⟩
        have hRν : R = ν.map (d * ·) := add_left_cancel (a := B) (by rw [← hM_eq, hMν])
        rw [hRν] at hqR
        obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hqR
        exact hqnd (dvd_mul_right d p)
      rw [hz, mul_zero, ite_eq_right hno]
      simp
  · have hno : ¬ ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ M = B + ν.map (d * ·) := by
      rintro ⟨ν, _, _, hMν⟩; apply htle
      have hpp : posParts M = posParts B + posParts (ν.map (d * ·)) := by
        rw [hMν]; exact posParts_add_pos hB_mem_pos
      rw [show ms = (posParts M).toFinsupp from rfl, hpp, map_add, ← ht_eq]
      intro y; rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
    rw [fallCoeff3_eq_zero_of_not_le a b c ms htle, Nat.cast_zero, Int.cast_zero, zero_mul,
      map_zero, ite_eq_right hno]
    simp

private theorem not_dvd_of_triple {d u v r : ℕ} {γ : ZMod d → ℤ}
    (hchoice : IsTripleChoice d γ u v r) :
    (¬ d ∣ u) ∧ (∀ j : ℕ, ¬ d ∣ (v + d * j)) ∧
      (∀ N m ℓ : ℕ, N = d * m → ℓ < m → ¬ d ∣ (N - r - d * ℓ)) := by
  have hu0 := hchoice.1; have hv0 := hchoice.2.1
  have huv := hchoice.2.2.1; have hrd := hchoice.2.2.2.1
  refine ⟨fun hd => by have := Nat.le_of_dvd hu0 hd; omega,
    fun j hd => by
      have := Nat.le_of_dvd hv0 ((Nat.dvd_add_left (dvd_mul_right d j)).mp hd); omega,
    fun N m ℓ hN hℓ hd => ?_⟩
  have hr0 : 0 < r := by omega
  have hle : r + d * ℓ < N := by
    rw [hN]; have := Nat.mul_le_mul_left d hℓ; rw [Nat.mul_succ] at this; omega
  have hdr : d ∣ N - (N - r - d * ℓ + d * ℓ) :=
    Nat.dvd_sub (by rw [hN]; exact dvd_mul_right d m) (Nat.dvd_add hd (dvd_mul_right d ℓ))
  rw [show N - (N - r - d * ℓ + d * ℓ) = r by omega] at hdr
  have := Nat.le_of_dvd hr0 hdr; omega

open Classical in
private theorem coeff_pinned_signedChi {N d m u v r k j : ℕ} {S : Finset ℕ} {γ : ZMod d → ℤ}
    (hN : N = d * m) (hS : IsCutSet N S) (hchoice : IsTripleChoice d γ u v r) (hjk : j + k < m)
    (s : ℕ →₀ ℕ) :
    (evalGrid d m (pderivNat (N - r - d * (j + k))
      (pderivNat u (pderivNat (v + d * j) (signedChi N S))))).coeff s =
      if h : ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ ν.sum = k then
        let ν := Classical.choose h
        (-1 : ℚ) ^ (ν.card + 2) * (multFact (Bfamily N d u v r k j) : ℚ) *
          (mult N S (Bfamily N d u v r k j + ν.map (d * ·)) : ℚ)
      else 0 := by
  have hd : 0 < d := by have := hchoice.2.2.2.1; omega
  have hm : 0 < m := by omega
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hu0 := hchoice.1; have hv0 : 0 < v + d * j := by have := hchoice.2.1; omega
  have hrem0 : 0 < N - r - d * (j + k) := by
    have := hchoice.2.2.2.1; rw [hN]; have := Nat.mul_le_mul_left d hjk
    rw [Nat.mul_succ] at this; omega
  simp only [pderivNat, dite_eq_left hrem0, dite_eq_left hu0, dite_eq_left hv0]
  rw [signedChi_eq_sum hNpos hS, map_sum, map_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
  have hnd := not_dvd_of_triple hchoice; set a := Nat.toPNat (N - r - d * (j + k)) hrem0
  set b := Nat.toPNat u hu0; set c := Nat.toPNat (v + d * j) hv0
  have hB_eq : Bfamily N d u v r k j = {(a : ℕ), (b : ℕ), (c : ℕ)} := by
    have ha' : (a : ℕ) = N - r - d * (j + k) := rfl
    have hb' : (b : ℕ) = u := rfl
    have hc' : (c : ℕ) = v + d * j := rfl
    rw [Bfamily, ha', hb', hc']
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  have hterm : ∀ T ∈ S.powerset,
      (evalGrid d m (MvPolynomial.pderiv a (MvPolynomial.pderiv b (MvPolynomial.pderiv c
        ((-1 : Lam) ^ ((gaps N T).card - 1) * ((gaps N T).map hgen).prod))))).coeff s =
      if ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧
          gaps N T = Bfamily N d u v r k j + ν.map (d * ·) then
        (-1 : ℚ) ^ ((gaps N T).card - 1) * (multFact (Bfamily N d u v r k j) : ℚ)
      else 0 := fun T hT => by
    have hTS := (Finset.mem_powerset.mp hT).trans hS
    have hsign : (-1 : Lam) ^ ((gaps N T).card - 1) =
        (((-1 : ℤ) ^ ((gaps N T).card - 1) : ℤ) : Lam) := by push_cast; rfl
    rw [hsign, pderiv_intCast_mul, pderiv_intCast_mul, pderiv_intCast_mul, map_mul, map_intCast,
      show (((-1 : ℤ) ^ ((gaps N T).card - 1) : ℤ) : GridRing) =
        MvPolynomial.C ((-1 : ℚ) ^ ((gaps N T).card - 1)) by simp, MvPolynomial.coeff_C_mul]
    have hce := coeff_three_pderiv_evalGrid (a := a) (b := b) (c := c) hd
      (hnd.2.2 N m (j + k) hN hjk) hnd.1 (hnd.2.1 j) (gaps N T)
      (fun x hx => gaps_pos hNpos hTS x hx) (by rw [sum_gaps hTS, hN]) s
    rw [← hB_eq] at hce; rw [hce]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hB_sum : (Bfamily N d u v r k j).sum = N - d * k := by
    have huv := hchoice.2.2.1; have hrd := hchoice.2.2.2.1
    have hle := Nat.mul_le_mul_left d hjk; rw [Nat.mul_succ] at hle
    simp only [Bfamily, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    have : d * (j + k) = d * j + d * k := by ring
    omega
  by_cases hs : ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ ν.sum = k
  · rw [dite_eq_left hs]
    set ν := Classical.choose hs; have hν := Classical.choose_spec hs
    have huniq : ∀ T ∈ S.powerset,
        (∃ ν' : Multiset ℕ, (∀ p ∈ ν', 0 < p) ∧ ν'.toFinsupp = s ∧
            gaps N T = Bfamily N d u v r k j + ν'.map (d * ·)) ↔
          gaps N T = Bfamily N d u v r k j + ν.map (d * ·) := fun T _ =>
      ⟨fun ⟨ν', _, hν's, hTν'⟩ => by
        rwa [Multiset.toFinsupp.injective (hν's.trans hν.2.1.symm)] at hTν',
       fun hTν => ⟨ν, hν.1, hν.2.1, hTν⟩⟩
    have hsum_eq : ∑ T ∈ S.powerset,
          (if ∃ ν' : Multiset ℕ, (∀ p ∈ ν', 0 < p) ∧ ν'.toFinsupp = s ∧
              gaps N T = Bfamily N d u v r k j + ν'.map (d * ·) then
            (-1 : ℚ) ^ ((gaps N T).card - 1) * (multFact (Bfamily N d u v r k j) : ℚ) else 0) =
        ∑ T ∈ S.powerset, (if gaps N T = Bfamily N d u v r k j + ν.map (d * ·) then
            (-1 : ℚ) ^ (ν.card + 2) * (multFact (Bfamily N d u v r k j) : ℚ) else 0) :=
      Finset.sum_congr rfl fun T hT => by
        rw [if_congr (huniq T hT) rfl rfl]; split_ifs with hTg
        · rw [hTg, Multiset.card_add, Multiset.card_map,
            show (Bfamily N d u v r k j).card = 3 by simp [Bfamily],
            show 3 + ν.card - 1 = ν.card + 2 by omega]
        · rfl
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mult]; ring
  · rw [dite_eq_right hs]; refine Finset.sum_eq_zero fun T hT => ?_
    rw [ite_eq_right]; rintro ⟨ν', hν'_pos, hν's, hTν'⟩; apply hs; refine ⟨ν', hν'_pos, hν's, ?_⟩
    have hTS := (Finset.mem_powerset.mp hT).trans hS; have hg_sum := sum_gaps hTS
    rw [hTν', Multiset.sum_add, hB_sum] at hg_sum
    have hdk_le : d * k ≤ N := by rw [hN]; exact Nat.mul_le_mul_left d (by omega)
    have hmul_sum : (ν'.map (d * ·)).sum = d * ν'.sum := sum_map_mul_left d ν'
    exact Nat.eq_of_mul_eq_mul_left hd (by omega)

/-- `eq:grid-count`: coefficient of `x_ν` in `J^{(r)}_{j+k, j}`. -/
theorem coeff_pinnedMatrix {N d m u v r k j : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hN : N = d * m) (hF : IsCutSet N F) (hG' : IsCutSet N G')
    (hchoice : IsTripleChoice d γ u v r) (hjk : j + k < m)
    {ν : Multiset ℕ} (hν_pos : ∀ p ∈ ν, 0 < p) (hν_sum : ν.sum = k) :
    (pinnedMatrix N d m u v r γ F G' ⟨j + k, hjk⟩ ⟨j, by omega⟩).coeff ν.toFinsupp =
      (γ (v : ZMod d) : ℚ) * (-1 : ℚ) ^ (ν.card + 2) *
        (multFact (Bfamily N d u v r k j) : ℚ) *
        ((mult N F (Bfamily N d u v r k j + ν.map (d * ·)) : ℚ) -
          (mult N G' (Bfamily N d u v r k j + ν.map (d * ·)) : ℚ)) := by
  simp only [pinnedMatrix, Matrix.of_apply, pinnedEntry, deltaChi,
    pderivNat_intCast_mul, pderivNat_sub, map_mul, map_sub, map_intCast]
  rw [show ((γ (v : ZMod d) : ℤ) : GridRing) = MvPolynomial.C (γ (v : ZMod d) : ℚ) by simp,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub]
  have hF_c := coeff_pinned_signedChi hN hF hchoice hjk ν.toFinsupp
  have hG_c := coeff_pinned_signedChi hN hG' hchoice hjk ν.toFinsupp
  have hex : ∃ ν' : Multiset ℕ, (∀ p ∈ ν', 0 < p) ∧ ν'.toFinsupp = ν.toFinsupp ∧ ν'.sum = k :=
    ⟨ν, hν_pos, rfl, hν_sum⟩
  rw [dite_eq_left hex] at hF_c hG_c
  dsimp only at hF_c hG_c
  rw [Multiset.toFinsupp.injective (Classical.choose_spec hex).2.1] at hF_c hG_c
  rw [hF_c, hG_c]; ring

/-- Vanishing of `J^{(r)}` strictly above the main diagonal (`sec:pinned`). -/
theorem pinnedMatrix_isLowerTri {N d m u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hN : N = d * m) (hF : IsCutSet N F) (hG' : IsCutSet N G')
    (hchoice : IsTripleChoice d γ u v r) :
    IsLowerTri (pinnedMatrix N d m u v r γ F G') := by
  intro ℓ j hlt
  have hd : 0 < d := by have := hchoice.2.2.2.1; omega
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 ℓ)
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hu0 : 0 < u := hchoice.1; have hv0 : 0 < v + d * j.val := by have := hchoice.2.1; omega
  have hrem0 : 0 < N - r - d * ℓ.val := by
    have := hchoice.2.2.2.1
    rw [hN]; have := Nat.mul_le_mul_left d ℓ.isLt; rw [Nat.mul_succ] at this; omega
  have hkill : ∀ S : Finset ℕ, IsCutSet N S →
      pderivNat (N - r - d * ℓ.val)
        (pderivNat u (pderivNat (v + d * j.val) (signedChi N S))) = 0 := fun S hS => by
    simp only [pderivNat, dite_eq_left hrem0, dite_eq_left hu0, dite_eq_left hv0]
    rw [signedChi_eq_sum hNpos hS, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS := (Finset.mem_powerset.mp hT).trans hS
    have hsign : (-1 : Lam) ^ ((gaps N T).card - 1) =
        (((-1 : ℤ) ^ ((gaps N T).card - 1) : ℤ) : Lam) := by push_cast; rfl
    rw [hsign, pderiv_intCast_mul, pderiv_intCast_mul, pderiv_intCast_mul, prod_hgen_eq,
      prod_X_eq_monomial, pderiv_three_monomial]
    set a := Nat.toPNat (N - r - d * ℓ.val) hrem0
    set b := Nat.toPNat u hu0; set c := Nat.toPNat (v + d * j.val) hv0
    set ms := (posParts (gaps N T)).toFinsupp
    set t := Finsupp.single a (1 : ℕ) + Finsupp.single b 1 + Finsupp.single c 1
    have hnot : ¬ t ≤ ms := fun htle => by
      have hsum_t : (∑ x ∈ t.support, (x : ℕ) * t x) = (a : ℕ) + (b : ℕ) + (c : ℕ) := by
        rw [show t = ({a, b, c} : Multiset ℕ+).toFinsupp from single_three_toFinsupp a b c,
          weightedDeg_toFinsupp]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton]
        ring
      have hsupp : t.support ⊆ ms.support := fun x hx => by
        rw [Finsupp.mem_support_iff] at hx ⊢; have := htle x; omega
      have hsum_le : (a : ℕ) + (b : ℕ) + (c : ℕ) ≤ ∑ x ∈ ms.support, (x : ℕ) * ms x := by
        rw [← hsum_t]
        exact le_trans
          (Finset.sum_le_sum fun x _ => Nat.mul_le_mul_left (x : ℕ) (htle x))
          (Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ => Nat.zero_le _)
      have hms_sum : ∑ x ∈ ms.support, (x : ℕ) * ms x = N := by
        rw [weightedDeg_posParts (gaps_pos hNpos hTS), sum_gaps hTS]
      have hgt : N < (a : ℕ) + (b : ℕ) + (c : ℕ) := by
        have huv := hchoice.2.2.1; have hdj := (Nat.mul_lt_mul_left hd).mpr hlt
        have ha' : (a : ℕ) = N - r - d * ℓ.val := rfl
        have hb' : (b : ℕ) = u := rfl
        have hc' : (c : ℕ) = v + d * j.val := rfl
        rw [ha', hb', hc']; omega
      omega
    rw [fallCoeff3_eq_zero_of_not_le a b c ms hnot, Nat.cast_zero, Int.cast_zero, zero_mul,
      mul_zero]
  simp only [pinnedMatrix, Matrix.of_apply, pinnedEntry, deltaChi,
    pderivNat_intCast_mul, pderivNat_sub, hkill F hF, hkill G' hG', sub_self, mul_zero, map_zero]

open Classical in
/-- Vanishing of `J^{(r)}_{j+k, j}` is equivalent to `EntryEq N d u v r k j F G'` (`sec:pinned`). -/
theorem pinnedMatrix_eq_zero_iff {N d m u v r k j : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hN : N = d * m) (hF : IsCutSet N F) (hG' : IsCutSet N G')
    (hchoice : IsTripleChoice d γ u v r) (hjk : j + k < m) :
    pinnedMatrix N d m u v r γ F G' ⟨j + k, hjk⟩ ⟨j, by omega⟩ = 0 ↔
      EntryEq N d u v r k j F G' := by
  constructor
  · intro hzero ν hν_pos hν_sum
    have hc := coeff_pinnedMatrix hN hF hG' hchoice hjk hν_pos hν_sum
    rw [hzero, AddMonoidAlgebra.coeff_zero] at hc
    have hγv : (γ (v : ZMod d) : ℚ) ≠ 0 := by exact_mod_cast hchoice.2.2.2.2.1
    have hsign : ((-1 : ℚ) ^ (ν.card + 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hμ : (multFact (Bfamily N d u v r k j) : ℚ) ≠ 0 := by
      exact_mod_cast (multFact_pos (Bfamily N d u v r k j)).ne'
    have hdiff : (mult N F (Bfamily N d u v r k j + ν.map (d * ·)) : ℚ) -
        (mult N G' (Bfamily N d u v r k j + ν.map (d * ·)) : ℚ) = 0 := by
      by_contra hne; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hγv hsign) hμ) hne hc.symm
    exact_mod_cast sub_eq_zero.mp hdiff
  · intro hentry
    ext s
    rw [AddMonoidAlgebra.coeff_zero]
    simp only [pinnedMatrix, Matrix.of_apply, pinnedEntry, deltaChi,
      pderivNat_intCast_mul, pderivNat_sub, map_mul, map_sub, map_intCast]
    rw [show ((γ (v : ZMod d) : ℤ) : GridRing) = MvPolynomial.C (γ (v : ZMod d) : ℚ) by simp,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub,
      coeff_pinned_signedChi hN hF hchoice hjk s, coeff_pinned_signedChi hN hG' hchoice hjk s]
    by_cases hs : ∃ ν : Multiset ℕ, (∀ p ∈ ν, 0 < p) ∧ ν.toFinsupp = s ∧ ν.sum = k
    · rw [dite_eq_left hs, dite_eq_left hs]
      dsimp only
      have hspec := Classical.choose_spec hs
      rw [hentry (Classical.choose hs) hspec.1 hspec.2.2, sub_self, mul_zero]
      simp
    · rw [dite_eq_right hs, dite_eq_right hs, sub_self, mul_zero]
      simp

/-- Reversal invariance of `mult`: when `G' = G ∨ G' = revCuts N G`, `mult N G' = mult N G`. -/
theorem mult_eq_of_eq_or_rev {N : ℕ} (hN : 0 < N) {G G' : Finset ℕ} (hG : IsCutSet N G)
    (hG' : G' = G ∨ G' = revCuts N G) (lam : Multiset ℕ) :
    mult N G' lam = mult N G lam := by
  rcases hG' with rfl | rfl
  · rfl
  · exact (ribbon_eq_iff_mult_eq hN (revCuts_isCutSet hG) hG).mp (ribbon_revCuts hN hG) lam

end SkewRibbonTensor
