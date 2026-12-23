/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Expansion.lean (border matching and window readout)
import SkewGluing.SchurFunction
import SkewRestorationClock.Operators.Diagram
import Mathlib

/-!
# Expansion of the letters at a pole coordinate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "In an ordering of the residue field with each
successive free letter above `b` positive and dominant over earlier letters".

The letters `h_n` of `Λ = ℚ[h_1, h_2, …]` are sent to the monomials `X^{e_n}` of the Hahn series
field `ℚ((Γ))`, `Γ = Lex (ℕ →₀ ℤ)`, `e_n = single n 1`.  The exponents `e_n` are linearly
independent over `ℤ`, so the induced ring map `Λ → ℚ((Γ))` is injective
(`letterHom_injective`): a monomial goes to a single term, and distinct monomials to distinct
exponents.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open HahnSeries SkewGluing SkewRestorationClock.Operators

/-- The exponent group: functions with finite support, lexicographically ordered, so that the
smaller index is more significant. -/
abbrev Gam : Type := Lex (ℕᵒᵈ →₀ ℤ)

/-- The exponent of a monomial of `Λ`: `h_n ↦ -e_n`. -/
noncomputable def expo : (ℕ+ →₀ ℕ) →+ (ℕᵒᵈ →₀ ℤ) :=
  (Finsupp.mapDomain.addMonoidHom (fun n : ℕ+ => OrderDual.toDual (n : ℕ))).comp
    (Finsupp.mapRange.addMonoidHom (-(Nat.castAddMonoidHom ℤ)))

theorem expo_injective : Function.Injective expo := by
  intro s t h
  have h2 : Finsupp.mapDomain (fun n : ℕ+ => OrderDual.toDual (n : ℕ))
      (Finsupp.mapRange (-(Nat.castAddMonoidHom ℤ)) (by simp) s) =
      Finsupp.mapDomain (fun n : ℕ+ => OrderDual.toDual (n : ℕ))
        (Finsupp.mapRange (-(Nat.castAddMonoidHom ℤ)) (by simp) t) := h
  have hinj : Function.Injective (fun n : ℕ+ => OrderDual.toDual (n : ℕ)) :=
    fun a b hab => PNat.coe_injective (OrderDual.toDual.injective hab)
  have h3 := Finsupp.mapDomain_injective hinj h2
  ext n
  have := congrArg (fun f : ℕ+ →₀ ℤ => f n) h3
  simpa using this

/-- The monomial `X^{e_n}` of the Hahn series field. -/
noncomputable def letterHahn (n : ℕ+) : HahnSeries Gam ℚ :=
  HahnSeries.single (toLex (Finsupp.single (OrderDual.toDual (n : ℕ)) (-1))) 1

/-- The ring map `Λ → ℚ((Γ))` sending `h_n` to `X^{e_n}`. -/
noncomputable def letterHom : Lambda →+* HahnSeries Gam ℚ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (HahnSeries Gam ℚ)) letterHahn

theorem letterHom_monomial (s : ℕ+ →₀ ℕ) (c : ℚ) :
    letterHom (MvPolynomial.monomial s c) = HahnSeries.single (toLex (expo s)) c := by
  have key : (s.prod fun n e => letterHahn n ^ e) = HahnSeries.single (toLex (expo s)) 1 := by
    induction s using Finsupp.induction_linear with
    | zero => simp [expo]
    | add f g hf hg =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), hf, hg,
        single_mul_single, map_add]
      simp
    | single n k =>
      rw [Finsupp.prod_single_index (h := fun n e => letterHahn n ^ e) (pow_zero _), letterHahn,
        single_pow]
      have : (k • toLex (Finsupp.single (OrderDual.toDual (n : ℕ)) (-1 : ℤ)) : Gam) =
          toLex (expo (Finsupp.single n k)) := by
        apply ofLex.injective
        show k • (Finsupp.single (OrderDual.toDual (n : ℕ)) (-1 : ℤ)) = expo (Finsupp.single n k)
        ext i
        simp only [expo, AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
        simp [Finsupp.single_apply]
      rw [this]; simp
  rw [letterHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, key,
    HahnSeries.algebraMap_apply]
  have := C_mul_eq_smul (r := c) (x := HahnSeries.single (toLex (expo s)) (1 : ℚ))
  simp only [Algebra.algebraMap_self_apply]
  rw [this]
  ext i
  simp [HahnSeries.coeff_single]

theorem letterHom_coeff (p : Lambda) (s : ℕ+ →₀ ℕ) :
    (letterHom p).coeff (toLex (expo s)) = p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial s' c =>
    rw [letterHom_monomial, HahnSeries.coeff_single, MvPolynomial.coeff_monomial]
    by_cases h : s' = s
    · subst h; simp
    · have : toLex (expo s) ≠ toLex (expo s') := fun e =>
        h (expo_injective (toLex.injective e)).symm
      simp [this, h]
  | add p q hp hq => simp [hp, hq]

theorem letterHom_injective : Function.Injective letterHom := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext s
  have := letterHom_coeff p s
  rw [hp] at this
  simpa using this.symm

/-- The ordered coefficient field of the expansion (lexicographic order of Hahn series: the sign
of an element is the sign of its leading coefficient). -/
abbrev KK : Type := Lex (HahnSeries Gam ℚ)

/-- The identity of Hahn series, as a ring map into the lexicographically ordered copy. -/
noncomputable def toLexHom : HahnSeries Gam ℚ →+* KK where
  toFun := toLex
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toLexHom_injective : Function.Injective toLexHom := toLex.injective

/-- Letters other than `h_b`. -/
abbrev Others (b : ℕ+) : Type := {n : ℕ+ // n ≠ b}

/-- The ring map from the polynomials in the letters other than `h_b` to the ordered field. -/
noncomputable def othersHom (b : ℕ+) : MvPolynomial (Others b) ℚ →+* KK :=
  toLexHom.comp (letterHom.comp (MvPolynomial.rename (Subtype.val : Others b → ℕ+)).toRingHom)

theorem othersHom_injective (b : ℕ+) : Function.Injective (othersHom b) :=
  toLexHom_injective.comp (letterHom_injective.comp
    (MvPolynomial.rename_injective _ Subtype.val_injective))

/-- `Λ ≃ ℚ[h_n, n ≠ b][h_b]`. -/
noncomputable def splitB (b : ℕ+) : Lambda ≃ₐ[ℚ] Polynomial (MvPolynomial (Others b) ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe b)).symm.trans
    (MvPolynomial.optionEquivLeft ℚ (Others b))

theorem splitB_X_ne (b : ℕ+) (n : ℕ+) (h : n ≠ b) :
    splitB b (MvPolynomial.X n) = Polynomial.C (MvPolynomial.X ⟨n, h⟩) := by
  simp only [splitB, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_symm,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_of_ne h,
    MvPolynomial.optionEquivLeft_X_some]

theorem splitB_X_self (b : ℕ+) : splitB b (MvPolynomial.X b) = Polynomial.X := by
  simp only [splitB, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_symm,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_self,
    MvPolynomial.optionEquivLeft_X_none]

/-- Polynomials in `T` over `KK` as Laurent series in `T`. -/
noncomputable def laurentOfPoly : Polynomial KK →+* LaurentSeries KK :=
  (HahnSeries.ofPowerSeries ℤ KK).comp Polynomial.coeToPowerSeries.ringHom

theorem laurentOfPoly_injective : Function.Injective laurentOfPoly := fun _ _ h =>
  Polynomial.coe_injective KK (HahnSeries.ofPowerSeries_injective h)

theorem laurentOfPoly_C (u : KK) : laurentOfPoly (Polynomial.C u) = HahnSeries.C u := by
  simp [laurentOfPoly, HahnSeries.ofPowerSeries_C]

theorem laurentOfPoly_X : laurentOfPoly Polynomial.X = HahnSeries.single (1 : ℤ) (1 : KK) := by
  simp [laurentOfPoly, HahnSeries.ofPowerSeries_X]

theorem compRingHom_injective (c : KK) :
    Function.Injective (Polynomial.compRingHom (Polynomial.X - Polynomial.C c) :
      Polynomial KK →+* Polynomial KK) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  change p.comp (Polynomial.X - Polynomial.C c) = 0 at hp
  rw [Polynomial.comp_eq_zero_iff] at hp
  rcases hp with h | ⟨-, h⟩
  · exact h
  · exfalso
    have := congrArg Polynomial.natDegree h
    simp at this

/-- **The expansion at a pole coordinate**: `h_n ↦ X^{e_n}` for `n ≠ b` and `h_b ↦ T - c`, with
`T` the pole coordinate and `c ∈ KK`. -/
noncomputable def expandHom (b : ℕ+) (c : KK) : Lambda →+* LaurentSeries KK :=
  laurentOfPoly.comp ((Polynomial.compRingHom (Polynomial.X - Polynomial.C c)).comp
    ((Polynomial.mapRingHom (othersHom b)).comp (splitB b).toRingEquiv.toRingHom))

theorem expandHom_injective (b : ℕ+) (c : KK) : Function.Injective (expandHom b c) :=
  laurentOfPoly_injective.comp ((compRingHom_injective c).comp
    ((Polynomial.map_injective _ (othersHom_injective b)).comp (splitB b).injective))

theorem expandHom_apply (b : ℕ+) (c : KK) (f : Lambda) :
    expandHom b c f =
      laurentOfPoly (((splitB b f).map (othersHom b)).comp (Polynomial.X - Polynomial.C c)) := rfl

theorem othersHom_X (b : ℕ+) (s : Others b) :
    othersHom b (MvPolynomial.X s) = toLexHom (letterHahn s.1) := by
  simp [othersHom, letterHom, MvPolynomial.eval₂_X]

theorem expandHom_X_ne (b : ℕ+) (c : KK) (n : ℕ+) (h : n ≠ b) :
    expandHom b c (MvPolynomial.X n) = HahnSeries.C (toLexHom (letterHahn n)) := by
  rw [expandHom_apply, splitB_X_ne b n h, Polynomial.map_C, Polynomial.C_comp, laurentOfPoly_C,
    othersHom_X]

theorem expandHom_X_self (b : ℕ+) (c : KK) :
    expandHom b c (MvPolynomial.X b) = HahnSeries.single (1 : ℤ) (1 : KK) - HahnSeries.C c := by
  rw [expandHom_apply, splitB_X_self, Polynomial.map_X, Polynomial.X_comp, map_sub,
    laurentOfPoly_X, laurentOfPoly_C]

theorem expandHom_rename (b : ℕ+) (c : KK) (q : MvPolynomial (Others b) ℚ) :
    expandHom b c (MvPolynomial.rename (Subtype.val : Others b → ℕ+) q) =
      HahnSeries.C (othersHom b q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.rename_C]
    have := RingHom.ext_rat ((expandHom b c).comp MvPolynomial.C)
      ((HahnSeries.C (Γ := ℤ) (R := KK)).comp ((othersHom b).comp MvPolynomial.C))
    exact congrArg (fun f => f a) this
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.rename_X, hp, expandHom_X_ne b c n.1 n.2, othersHom_X]

theorem expandHom_free (b : ℕ+) (c : KK) (p : Lambda) (hp : b ∉ p.vars) :
    expandHom b c p = HahnSeries.C (toLexHom (letterHom p)) := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range p
    (Subtype.val : Others b → ℕ+) Subtype.val_injective (by
      intro n hn
      refine ⟨⟨n, ?_⟩, rfl⟩
      rintro rfl; exact hp hn)
  rw [← hq, expandHom_rename]
  simp [othersHom]

/-- The letters other than `h_b` are positive in the ordered field. -/
theorem letter_pos (n : ℕ+) : 0 < toLexHom (letterHahn n) := by
  change (0 : KK) < toLex (HahnSeries.single (toLex (Finsupp.single (OrderDual.toDual (n : ℕ))
    (-1 : ℤ))) (1 : ℚ))
  exact (leadingCoeff_pos_iff (x := toLex (HahnSeries.single (toLex (Finsupp.single
    (OrderDual.toDual (n : ℕ)) (-1 : ℤ))) (1 : ℚ)))).mp (by simp [leadingCoeff_of_single])

theorem letterHom_eq_sum (p : Lambda) :
    letterHom p = ∑ s ∈ p.support, HahnSeries.single (toLex (expo s)) (p.coeff s) := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  exact Finset.sum_congr rfl fun s _ => letterHom_monomial s _

/-- The exponent of a letter. -/
noncomputable def letterExp (j : ℕ+) : Gam := toLex (Finsupp.single (OrderDual.toDual (j : ℕ)) (-1))

theorem expo_apply (s : ℕ+ →₀ ℕ) (n : ℕ+) :
    expo s (OrderDual.toDual (n : ℕ)) = -(s n : ℤ) := by
  have hinj : Function.Injective (fun n : ℕ+ => OrderDual.toDual (n : ℕ)) :=
    fun a b hab => PNat.coe_injective (OrderDual.toDual.injective hab)
  simp only [expo, AddMonoidHom.comp_apply, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapDomain.addMonoidHom_apply]
  exact (Finsupp.mapDomain_apply_of_injective hinj _ n).trans (by simp)

theorem expo_apply_of_notMem (s : ℕ+ →₀ ℕ) (i : ℕᵒᵈ) (h : OrderDual.ofDual i = 0) :
    expo s i = 0 := by
  simp only [expo, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply]
  refine Finsupp.mapDomain_of_notMem_range _ _ ?_
  rintro ⟨n, hn⟩
  have : (n : ℕ) = 0 := by
    have := congrArg OrderDual.ofDual hn
    simp only [OrderDual.ofDual_toDual] at this
    rw [this, h]
  exact absurd this n.ne_zero

/-- Every monomial in letters below `h_j` has a larger exponent than `h_j`, so `h_j` dominates. -/
theorem letterExp_lt_expo (j : ℕ+) (s : ℕ+ →₀ ℕ) (hs : ∀ n ∈ s.support, n < j) :
    letterExp j < toLex (expo s) := by
  rw [Finsupp.Lex.lt_iff]
  have hz : ∀ i : ℕᵒᵈ, (j : ℕ) ≤ OrderDual.ofDual i → i ≠ OrderDual.toDual (j : ℕ) →
      expo s i = 0 := by
    intro i hi hne
    rcases Nat.eq_zero_or_pos (OrderDual.ofDual i) with h0 | hpos
    · exact expo_apply_of_notMem s i h0
    · have this : expo s i = -(s ⟨OrderDual.ofDual i, hpos⟩ : ℤ) :=
        expo_apply s ⟨OrderDual.ofDual i, hpos⟩
      rw [this]
      have : s ⟨OrderDual.ofDual i, hpos⟩ = 0 := by
        by_contra hne0
        have hm := hs _ (Finsupp.mem_support_iff.mpr hne0)
        have : (⟨OrderDual.ofDual i, hpos⟩ : ℕ+) < j := hm
        have := PNat.coe_lt_coe _ _ |>.mpr this
        have h2 : OrderDual.ofDual i < (j : ℕ) := this
        omega
      simp [this]
  refine ⟨OrderDual.toDual (j : ℕ), fun i' hi' => ?_, ?_⟩
  · have hi'' : (j : ℕ) < OrderDual.ofDual i' := hi'
    have hne : i' ≠ OrderDual.toDual (j : ℕ) := fun h => by
      rw [h] at hi''; exact lt_irrefl _ hi''
    show (Finsupp.single (OrderDual.toDual (j : ℕ)) (-1 : ℤ) : ℕᵒᵈ →₀ ℤ) i' = expo s i'
    rw [hz i' hi''.le hne]
    simp [hne.symm]
  · have h1 : expo s (OrderDual.toDual (j : ℕ)) = 0 := by
      rw [expo_apply]
      have : s j = 0 := by
        by_contra hne
        exact lt_irrefl _ (hs j (Finsupp.mem_support_iff.mpr hne))
      simp [this]
    show (Finsupp.single (OrderDual.toDual (j : ℕ)) (-1 : ℤ)) (OrderDual.toDual (j : ℕ)) <
      expo s (OrderDual.toDual (j : ℕ))
    rw [h1]; simp

/-- **A polynomial monic in its largest letter is positive.**  If every letter of `q` is below
`h_j`, then `h_j + q` is positive in the ordered field. -/
theorem pos_of_monic_top (j : ℕ+) (q : Lambda) (hq : ∀ k ∈ q.vars, k < j) :
    0 < toLexHom (letterHom (MvPolynomial.X j + q)) := by
  have hy : ∀ i, (letterHom q).coeff i ≠ 0 → letterExp j < i := by
    intro i hi
    rw [letterHom_eq_sum, HahnSeries.coeff_sum] at hi
    obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    rw [HahnSeries.coeff_single] at hne
    have hi' : i = toLex (expo s) := by
      by_contra h; exact hne (by simp [h])
    rw [hi']
    refine letterExp_lt_expo j s fun n hn => hq n ?_
    rw [MvPolynomial.mem_vars_iff_mem_support]
    exact ⟨s, hs, hn⟩
  have hot : (HahnSeries.single (letterExp j) (1 : ℚ)).orderTop < (letterHom q).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]
    rcases eq_or_ne (letterHom q) 0 with h0 | h0
    · rw [h0]; simp
    · rw [HahnSeries.orderTop_of_ne_zero h0]
      exact WithTop.coe_lt_coe.mpr (hy _ (by
        have := HahnSeries.coeff_orderTop_ne (x := letterHom q) (orderTop_of_ne_zero h0)
        simpa using this))
  have hlc : (letterHom (MvPolynomial.X j + q)).leadingCoeff = 1 := by
    rw [map_add]
    have : letterHom (MvPolynomial.X j) = HahnSeries.single (letterExp j) (1 : ℚ) := by
      simp [letterHom, letterHahn, letterExp]
    rw [this, HahnSeries.leadingCoeff_add_eq_left hot, HahnSeries.leadingCoeff_of_single]
  exact (leadingCoeff_pos_iff (x := toLexHom (letterHom (MvPolynomial.X j + q)))).mp
    (by
      change 0 < (letterHom (MvPolynomial.X j + q)).leadingCoeff
      rw [hlc]; exact one_pos)

/-- **The expansion at the pole coordinate of a prime linear in `h_b`.**  Let `s = a h_b + r` with
`a ≠ 0` and `a`, `r` free of `h_b`.  There is a field map from `Frac Λ` to Laurent series in `T`
over the ordered field `KK`, extending the ring map `h_n ↦ X^{e_n}` (`n ≠ b`) on polynomials free of
`h_b`, with `s ↦ (image of a) T`, so `T` is the pole coordinate at `s`. -/
theorem exists_expansion {F : Type*} [Field F] [Algebra Lambda F] [IsFractionRing Lambda F]
    (b : ℕ+) (a r : Lambda) (ha : b ∉ a.vars) (hr : b ∉ r.vars) (ha0 : a ≠ 0) :
    ∃ ι : F →+* LaurentSeries KK,
      (∀ p : Lambda, b ∉ p.vars → ι (algebraMap Lambda F p) =
        HahnSeries.C (toLexHom (letterHom p))) ∧
      ι (algebraMap Lambda F (a * MvPolynomial.X b + r)) =
        HahnSeries.C (toLexHom (letterHom a)) * HahnSeries.single (1 : ℤ) (1 : KK) := by
  set c : KK := toLexHom (letterHom r) / toLexHom (letterHom a) with hc
  have hinj := expandHom_injective b c
  refine ⟨IsFractionRing.lift (A := Lambda) (K := F) (L := LaurentSeries KK) (g := expandHom b c)
    hinj, fun p hp => ?_, ?_⟩
  · rw [IsFractionRing.lift_algebraMap, expandHom_free b c p hp]
  · rw [IsFractionRing.lift_algebraMap, map_add, map_mul, expandHom_X_self,
      expandHom_free b c a ha, expandHom_free b c r hr, mul_sub]
    have hla : toLexHom (letterHom a) ≠ 0 :=
      (map_ne_zero_iff _ toLexHom_injective).mpr ((map_ne_zero_iff _ letterHom_injective).mpr ha0)
    have hcc : toLexHom (letterHom a) * c = toLexHom (letterHom r) := by
      rw [hc]; field_simp
    rw [← map_mul HahnSeries.C, hcc]
    ring

end SkewRestorationClock.Ribbon
