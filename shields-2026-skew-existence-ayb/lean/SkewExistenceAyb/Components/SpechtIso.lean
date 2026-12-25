/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import SkewExistenceAyb.Components.Multiplicities
import SkewExistenceAyb.Components.Specht

/-!
# The module assertions of the Specht criterion

`thm:specht-descents` and `eq:integer-multiplicities`: over a field in which `n!` is invertible,
the straight Specht modules `S^ν`, `ν ⊢ n`, are a complete set of simple modules of the
symmetric group, a skew Specht module is `⨁_ν (S^ν)^{c_D(ν)}`, and two skew Specht modules of
area `n` are isomorphic exactly when their skew Schur functions agree.

**Differs from the paper's route.**  The straight modules are shown to have only scalar
endomorphisms by the column antisymmetrizer, and to exhaust the simple modules by comparing
their characters with the class functions, in place of the Gram matrix of the Young modules.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv
open scoped MonoidAlgebra

variable (K : Type*) [Field K] {n : ℕ} {D E : Diagram}

/-- The skew Specht module as a module over the group algebra. -/
def SpechtMod (K : Type*) [Field K] (D : Diagram) (n : ℕ) : Type _ := spechtModule K D n

variable {K}

noncomputable instance (D : Diagram) (n : ℕ) : AddCommGroup (SpechtMod K D n) :=
  inferInstanceAs (AddCommGroup (spechtModule K D n))

noncomputable instance (D : Diagram) (n : ℕ) : Module K (SpechtMod K D n) :=
  inferInstanceAs (Module K (spechtModule K D n))

instance (D : Diagram) (n : ℕ) : FiniteDimensional K (SpechtMod K D n) :=
  inferInstanceAs (FiniteDimensional K (spechtModule K D n))

/-- The underlying vector space of the module. -/
noncomputable def spechtEquiv (K : Type*) [Field K] (D : Diagram) (n : ℕ) :
    SpechtMod K D n ≃ₗ[K] spechtModule K D n where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (D : Diagram) (n : ℕ) : Module K[Perm (Fin n)] (SpechtMod K D n) :=
  Module.compHom (spechtModule K D n) (spechtRep K D n).asAlgebraHom.toRingHom

theorem spechtEquiv_smul (r : K[Perm (Fin n)]) (x : SpechtMod K D n) :
    spechtEquiv K D n (r • x) = (spechtRep K D n).asAlgebraHom r (spechtEquiv K D n x) := rfl

instance (D : Diagram) (n : ℕ) : IsScalarTower K K[Perm (Fin n)] (SpechtMod K D n) :=
  ⟨fun c r x => (spechtEquiv K D n).injective (by
    rw [spechtEquiv_smul, map_smul (spechtEquiv K D n), spechtEquiv_smul, map_smul,
      LinearMap.smul_apply])⟩

theorem asModuleEquiv_of_smul (g : Perm (Fin n)) (x : SpechtMod K D n) :
    spechtEquiv K D n (MonoidAlgebra.of K (Perm (Fin n)) g • x)
      = spechtRep K D n g (spechtEquiv K D n x) := by
  rw [spechtEquiv_smul, Representation.asAlgebraHom_of]

theorem spechtEquiv_symm_rho (g : Perm (Fin n)) (v : spechtModule K D n) :
    (spechtEquiv K D n).symm (spechtRep K D n g v)
      = MonoidAlgebra.of K (Perm (Fin n)) g • (spechtEquiv K D n).symm v :=
  (spechtEquiv K D n).injective (by
    rw [asModuleEquiv_of_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-! ### The column antisymmetrizer -/

/-- A column permutation of the cells, transported to the labels. -/
def labelPerm (T : D ≃ Fin n) (σ : Perm D) : Perm (Fin n) := (T.symm.trans σ).trans T

theorem tabloidRep_labelPerm_polytabloid (T : D ≃ Fin n) {τ : Perm D} (hτ : τ ∈ colGroup D) :
    tabloidRep K n (labelPerm T τ) (polytabloid K T) = sgn K τ • polytabloid K T := by
  unfold polytabloid
  rw [map_sum, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨τ, hτ⟩ : colGroup D)⁻¹) _ _ fun σ => ?_
  have e : tabloid (σ.1.symm.trans T) ∘ ⇑(labelPerm T τ).symm
      = tabloid ((σ.1 * τ⁻¹).symm.trans T) := by
    funext l
    simp [tabloid, labelPerm, Perm.mul_def, Perm.inv_def]
  have s : sgn K τ * sgn K (σ.1 * τ⁻¹) = sgn K σ.1 := by
    rw [← sgn_mul]
    simp only [sgn, Perm.sign_mul, Perm.sign_inv]
    rw [mul_comm (Perm.sign σ.1), ← mul_assoc, Int.units_mul_self, one_mul]
  rw [map_smul, tabloidRep_single, e, coe_mulRight, Subgroup.coe_mul, Subgroup.coe_inv,
    smul_smul, s]

/-- The column antisymmetrizer of a numbering. -/
noncomputable def colSym (T : D ≃ Fin n) : ((Fin n → ℤ) →₀ K) →ₗ[K] ((Fin n → ℤ) →₀ K) :=
  ∑ σ : colGroup D, sgn K σ.1 • tabloidRep K n (labelPerm T σ.1)

theorem colSym_polytabloid (T : D ≃ Fin n) :
    colSym T (polytabloid K T) = (Fintype.card (colGroup D) : K) • polytabloid K T := by
  rw [colSym, LinearMap.sum_apply, sum_congr rfl (g := fun _ => polytabloid K T), sum_const,
    card_univ, Nat.cast_smul_eq_nsmul]
  intro σ _
  rw [LinearMap.smul_apply, tabloidRep_labelPerm_polytabloid T σ.2, smul_smul, sgn_mul_self,
    one_smul]

theorem colSym_tabloid_self (T : D ≃ Fin n) :
    colSym T (Finsupp.single (tabloid T) (1 : K)) = polytabloid K T := by
  rw [colSym, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  have e : tabloid T ∘ ⇑(labelPerm T σ.1).symm = tabloid ((σ.1⁻¹).symm.trans T) := by
    funext l
    simp [tabloid, labelPerm, Perm.inv_def]
  have s : sgn K σ.1⁻¹ = sgn K σ.1 := by simp [sgn]
  rw [LinearMap.smul_apply, tabloidRep_single, e, Equiv.inv_apply, Subgroup.coe_inv, s]

theorem colSym_tabloidRep (T : D ≃ Fin n) {τ : Perm D} (hτ : τ ∈ colGroup D)
    (v : (Fin n → ℤ) →₀ K) :
    colSym T (tabloidRep K n (labelPerm T τ) v) = sgn K τ • colSym T v := by
  unfold colSym
  rw [LinearMap.sum_apply, LinearMap.sum_apply, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨τ, hτ⟩ : colGroup D)) _ _ fun σ => ?_
  have e : labelPerm T σ.1 * labelPerm T τ = labelPerm T (σ.1 * τ) := by
    ext l
    simp [labelPerm]
  have s : sgn K τ * sgn K (σ.1 * τ) = sgn K σ.1 := by
    rw [sgn_mul, mul_left_comm, sgn_mul_self, mul_one]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, ← Module.End.mul_apply, ← map_mul, e,
    coe_mulRight, Subgroup.coe_mul, smul_smul, s]

theorem colIndex_le_of_colStrict (hD : IsSkew D) {m : ℕ} {V : D → Fin m} (hV : ColStrict V)
    (x : D) : colIndex D x ≤ V x := by
  suffices h : ∀ k (x : D), colIndex D x = k → k ≤ V x from h _ x rfl
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro x hx
    obtain ⟨z, hz⟩ : (D.filter fun y => y.2 = x.1.2 ∧ y.1 < x.1.1).Nonempty := by
      rw [← card_pos]
      unfold colIndex at hx
      omega
    obtain ⟨hzD, hz2, hz1⟩ := mem_filter.1 hz
    have hmem : (x.1.1 - 1, x.1.2) ∈ D :=
      hD z hzD x.1 x.2 hz1.le hz2.le (x.1.1 - 1) (mem_Icc.2 ⟨by omega, by omega⟩) x.1.2
        (mem_Icc.2 ⟨hz2.le, le_rfl⟩)
    have hstep : colIndex D (x.1.1 - 1, x.1.2) + 1 = colIndex D x := by
      have : (D.filter fun y => y.2 = x.1.2 ∧ y.1 < x.1.1)
          = insert (x.1.1 - 1, x.1.2)
            (D.filter fun y => y.2 = x.1.2 ∧ y.1 < x.1.1 - 1) := by
        ext y
        simp only [mem_filter, mem_insert, Prod.ext_iff]
        constructor
        · rintro ⟨a, b, c⟩
          rcases eq_or_lt_of_le (show y.1 ≤ x.1.1 - 1 by omega) with h | h
          · exact .inl ⟨h, b⟩
          · exact .inr ⟨a, b, h⟩
        · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
          · have : y = (x.1.1 - 1, x.1.2) := Prod.ext a b
            exact ⟨this ▸ hmem, b, by omega⟩
          · exact ⟨a, b, by omega⟩
      conv_rhs => rw [colIndex, this, card_insert_of_notMem (by simp)]
      rfl
    have h1 := ih ⟨_, hmem⟩ (show colIndex D (x.1.1 - 1, x.1.2) = k by omega)
    have h2 := hV ⟨_, hmem⟩ x rfl (show x.1.1 - 1 < x.1.1 by omega)
    omega

/-- For a straight shape the column antisymmetrizer of a numbering sends every tabloid of a
numbering to a multiple of the polytabloid. -/
theorem colSym_tabloid_mem (hK : (n.factorial : K) ≠ 0) (ν : n.Partition)
    (T T' : straight ν ≃ Fin n) :
    colSym T (Finsupp.single (tabloid T') (1 : K)) ∈ Submodule.span K {polytabloid K T} := by
  have hD := isSkew_straight ν
  set t := tabloid T' with ht
  by_cases hinj : ∀ x y : straight ν, x.1.2 = y.1.2 → t (T x) = t (T y) → x = y
  swap
  · push Not at hinj
    obtain ⟨x, y, hc, he, hne⟩ := hinj
    have hτ : swap x y ∈ colGroup (straight ν) := by
      intro z
      rcases eq_or_ne z x with rfl | hx
      · rw [swap_apply_left, hc]
      rcases eq_or_ne z y with rfl | hy
      · rw [swap_apply_right, hc]
      · rw [swap_apply_of_ne_of_ne hx hy]
    have fix : tabloidRep K n (labelPerm T (swap x y)) (Finsupp.single t 1)
        = Finsupp.single t (1 : K) := by
      rw [tabloidRep_single]
      congr 1
      funext l
      have : (labelPerm T (swap x y)).symm l = T (swap x y (T.symm l)) := rfl
      rw [Function.comp_apply, this]
      rcases eq_or_ne (T.symm l) x with h | h1
      · rw [h, swap_apply_left, ← he, ← h, apply_symm_apply]
      rcases eq_or_ne (T.symm l) y with h | h2
      · rw [h, swap_apply_right, he, ← h, apply_symm_apply]
      · rw [swap_apply_of_ne_of_ne h1 h2, apply_symm_apply]
    have h := colSym_tabloidRep (K := K) T hτ (Finsupp.single t 1)
    rw [fix, sgn_swap hne, neg_one_smul] at h
    have h2 : (2 : K) ≠ 0 := by
      have : 2 ∣ n.factorial := Nat.dvd_factorial two_pos (by
        rw [← card_straight ν]
        exact one_lt_card.2 ⟨x.1, x.2, y.1, y.2, fun h => hne (Subtype.ext h)⟩)
      obtain ⟨k, hk⟩ := this
      intro h0
      exact hK (by rw [hk, Nat.cast_mul, Nat.cast_ofNat, h0, zero_mul])
    have : (2 : K) • colSym T (Finsupp.single t (1 : K)) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel _
    rw [(smul_eq_zero.1 this).resolve_left h2]
    exact zero_mem _
  -- the rows of the cells carrying the labels form a column-injective coloring
  have row_lt : ∀ x : straight ν, (x.1.1).toNat < n ∧ 0 ≤ x.1.1 := by
    intro x
    have h := (mem_straight.1 x.2)
    refine ⟨?_, h.1⟩
    by_contra hc
    have := h.2.2
    rw [part_of_le ν (not_lt.1 hc)] at this
    omega
  set U : straight ν → Fin n := fun x =>
    ⟨(T'.symm (T x)).1.1.toNat, (row_lt _).1⟩ with hU
  have Uval : ∀ x, ((U x : ℕ) : ℤ) = t (T x) := fun x => by
    simp only [hU, ht, tabloid]
    exact Int.toNat_of_nonneg (row_lt _).2
  obtain ⟨τ, hτ, hs⟩ := exists_colStrict (U := U) fun x y hc h =>
    hinj x y hc (by rw [← Uval, ← Uval, h])
  have le : ∀ x : straight ν, colIndex (straight ν) x.1 ≤ ((U ∘ τ) x : ℕ) := colIndex_le_of_colStrict hD hs
  have sums : ∑ x : straight ν, colIndex (straight ν) x.1
      = ∑ x : straight ν, ((U ∘ τ) x : ℕ) := by
    refine (Fintype.sum_equiv ((τ.trans T).trans T'.symm) _ _ fun x => ?_).symm
    rw [colIndex_straight (Subtype.coe_prop _)]
    rfl
  have eq : ∀ x, ((U ∘ τ) x : ℕ) = x.1.1.toNat := by
    intro x
    have := (sum_eq_sum_iff_of_le fun x _ => le x).1 sums x (mem_univ _)
    rw [← this, colIndex_straight x.2]
  have e : t = tabloid (τ⁻¹.symm.trans T) := by
    funext l
    have h := eq (τ.symm (T.symm l))
    have h2 := Uval (τ (τ.symm (T.symm l)))
    rw [apply_symm_apply, apply_symm_apply] at h2
    rw [Function.comp_apply, apply_symm_apply] at h
    rw [← h2, h]
    exact Int.toNat_of_nonneg (row_lt _).2
  have e2 : Finsupp.single t (1 : K)
      = tabloidRep K n (labelPerm T τ) (Finsupp.single (tabloid T) 1) := by
    rw [tabloidRep_single, e]
    congr 1
    funext l
    simp [tabloid, labelPerm, Perm.inv_def]
  rw [e2, colSym_tabloidRep T hτ, colSym_tabloid_self]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### Endomorphisms and simplicity of the straight modules -/

theorem nontrivial_spechtMod (hD : IsSkew D) (hn : D.card = n) (hK : (n.factorial : K) ≠ 0) :
    Nontrivial (SpechtMod K D n) := by
  refine Module.nontrivial_of_finrank_pos (R := K) ?_
  rw [(spechtEquiv K D n).finrank_eq, finrank_spechtModule K hD hn hK]
  exact card_SYT_pos D

/-- The straight Specht modules have only scalar endomorphisms. -/
theorem end_straight_scalar (hK : (n.factorial : K) ≠ 0) (ν : n.Partition)
    (φ : SpechtMod K (straight ν) n →ₗ[K[Perm (Fin n)]] SpechtMod K (straight ν) n) :
    ∃ c : K, ∀ x, φ x = c • x := by
  set e := (spechtEquiv K (straight ν) n) with he
  set ψ : spechtModule K (straight ν) n →ₗ[K] spechtModule K (straight ν) n :=
    e.toLinearMap ∘ₗ φ.restrictScalars K ∘ₗ e.symm.toLinearMap with hψ
  have equivariant : ∀ g v, ψ (spechtRep K (straight ν) n g v)
      = spechtRep K (straight ν) n g (ψ v) := by
    intro g v
    have h := φ.map_smul (MonoidAlgebra.of K (Perm (Fin n)) g) (e.symm v)
    have h1 : e.symm (spechtRep K (straight ν) n g v)
        = MonoidAlgebra.of K (Perm (Fin n)) g • e.symm v :=
      spechtEquiv_symm_rho g v
    change e (φ (e.symm _)) = spechtRep K (straight ν) n g (e (φ (e.symm v)))
    rw [h1, h, asModuleEquiv_of_smul]
  have hcard : (Fintype.card (colGroup (straight ν)) : K) ≠ 0 :=
    cells_factorial_ne_zero (by rwa [card_straight]) _
  -- on each polytabloid the endomorphism is a scalar
  have coe_colSym : ∀ (T : straight ν ≃ Fin n) (v : spechtModule K (straight ν) n),
      ((∑ σ : colGroup (straight ν), sgn K σ.1 •
        spechtRep K (straight ν) n (labelPerm T σ.1) v : spechtModule K (straight ν) n) :
        (Fin n → ℤ) →₀ K) = colSym T v.1 := by
    intro T v
    rw [colSym, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    rfl
  set E : (straight ν ≃ Fin n) → spechtModule K (straight ν) n :=
    fun T => ⟨polytabloid K T, polytabloid_mem K _ n T⟩ with hE
  have scalar : ∀ T, ∃ c : K, ψ (E T) = c • E T := by
    intro T
    have h1 : colSym T (ψ (E T)).1 = (Fintype.card (colGroup (straight ν)) : K) • (ψ (E T)).1 := by
      have h2 : (∑ σ : colGroup (straight ν), sgn K σ.1 •
          spechtRep K (straight ν) n (labelPerm T σ.1) (E T))
          = (Fintype.card (colGroup (straight ν)) : K) • E T := by
        refine Subtype.ext ?_
        rw [coe_colSym]
        exact colSym_polytabloid T
      have h3 := congrArg (fun v => (ψ v).1) h2
      simp only [map_sum, map_smul, equivariant] at h3
      rw [coe_colSym] at h3
      exact h3
    have h4 : colSym T (ψ (E T)).1 ∈ Submodule.span K {polytabloid K T} := by
      have : spechtModule K (straight ν) n
          ≤ (Submodule.span K {polytabloid K T}).comap (colSym T) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨T', rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        change colSym T (polytabloid K T') ∈ _
        rw [show polytabloid K T' = ∑ σ : colGroup (straight ν), sgn K σ.1 •
            Finsupp.single (tabloid (σ.1.symm.trans T')) (1 : K) from rfl, map_sum]
        refine sum_mem fun σ _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (colSym_tabloid_mem hK ν T _)
      exact this (ψ (E T)).2
    rw [h1] at h4
    have h5 := Submodule.smul_mem _ (Fintype.card (colGroup (straight ν)) : K)⁻¹ h4
    rw [inv_smul_smul₀ hcard] at h5
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h5
    exact ⟨c, Subtype.ext hc.symm⟩
  -- the scalar does not depend on the numbering
  have T0 : straight ν ≃ Fin n := (straight ν).equivFinOfCardEq (card_straight ν)
  obtain ⟨c, hc⟩ := scalar T0
  have all : ∀ T, ψ (E T) = c • E T := by
    intro T
    have h : E T = spechtRep K (straight ν) n (T0.symm.trans T) (E T0) := by
      refine Subtype.ext ?_
      change polytabloid K T = tabloidRep K n (T0.symm.trans T) (polytabloid K T0)
      rw [tabloidRep_polytabloid]
      congr 1
      ext x
      simp
    rw [h, equivariant, hc, map_smul]
  have ψc : ψ = c • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    obtain ⟨v, hv⟩ := v
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T, rfl⟩ := hx
      exact all T
    | zero => exact (map_zero ψ).trans (smul_zero c).symm
    | add x y hx hy ihx ihy =>
      change ψ (⟨x, hx⟩ + ⟨y, hy⟩) = c • (⟨x, hx⟩ + ⟨y, hy⟩ : spechtModule K (straight ν) n)
      rw [map_add, ihx, ihy, smul_add]
      rfl
    | smul a x hx ih =>
      change ψ (a • ⟨x, hx⟩) = c • (a • ⟨x, hx⟩ : spechtModule K (straight ν) n)
      rw [map_smul, ih, smul_comm]
      rfl
  refine ⟨c, fun x => e.injective ?_⟩
  have := LinearMap.congr_fun ψc (e x)
  change e (φ (e.symm (e x))) = c • e x at this
  rw [e.symm_apply_apply] at this
  rw [this, map_smul]

theorem neZero_card_perm (hK : (n.factorial : K) ≠ 0) : NeZero (Nat.card (Perm (Fin n)) : K) :=
  ⟨by rwa [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]⟩

/-- **The straight Specht modules are simple.** -/
theorem isSimpleModule_straight (hK : (n.factorial : K) ≠ 0) (ν : n.Partition) :
    IsSimpleModule K[Perm (Fin n)] (SpechtMod K (straight ν) n) := by
  have := neZero_card_perm hK
  have := nontrivial_spechtMod (K := K) (isSkew_straight ν) (card_straight ν) hK
  have : Nontrivial (Submodule K[Perm (Fin n)] (SpechtMod K (straight ν) n)) :=
    (Submodule.nontrivial_iff _).2 ‹_›
  refine { eq_bot_or_eq_top := fun N => ?_ }
  obtain ⟨C, hC⟩ := exists_isCompl N
  set p := N.subtype ∘ₗ N.projectionOnto C hC with hp
  obtain ⟨c, hc⟩ := end_straight_scalar hK ν p
  by_cases h0 : c = 0
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have : p x = x := by
      rw [hp, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hC ⟨x, hx⟩]
      rfl
    rw [← this, hc, h0, zero_smul]
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have h : c • x ∈ N := hc x ▸ (N.projectionOnto C hC x).2
    have := N.smul_of_tower_mem c⁻¹ h
    rwa [inv_smul_smul₀ h0] at this

/-- Non-isomorphic partitions give non-isomorphic straight modules. -/
theorem straight_injective (hK : (n.factorial : K) ≠ 0) {ν μ : n.Partition}
    (e : SpechtMod K (straight ν) n ≃ₗ[K[Perm (Fin n)]] SpechtMod K (straight μ) n) :
    ν = μ := by
  classical
  have h : cellSchur (straight ν) = cellSchur (straight μ) := by
    set a := (spechtEquiv K (straight ν) n) with ha
    set b := (spechtEquiv K (straight μ) n) with hb
    refine cellSchur_eq_of_specht_equiv K (isSkew_straight ν) (isSkew_straight μ)
      (card_straight ν) (card_straight μ) hK
      ((a.symm.trans (e.restrictScalars K)).trans b) fun g v => ?_
    have h1 : a.symm (spechtRep K (straight ν) n g v)
        = MonoidAlgebra.of K (Perm (Fin n)) g • a.symm v :=
      spechtEquiv_symm_rho g v
    change b (e (a.symm _)) = spechtRep K (straight μ) n g (b (e (a.symm v)))
    rw [h1, e.map_smul, asModuleEquiv_of_smul]
  by_contra hne
  refine one_ne_zero (α := ℤ) ((det_kostkaMatrix (n := n)).symm.trans
    (Matrix.det_zero_of_row_eq hne (funext fun β => ?_)))
  exact congrArg _ ((cellSchur_eq_iff_kostka (isSkew_straight ν) (isSkew_straight μ)).1 h n
    (comp β))

/-! ### The characters of the straight modules -/

/-- The character of the straight module `S^ν`. -/
noncomputable def straightChar (K : Type*) [Field K] (ν : n.Partition) (g : Perm (Fin n)) : K :=
  LinearMap.trace K _ (spechtRep K (straight ν) n g)

theorem straightChar_conj (ν : n.Partition) (g h : Perm (Fin n)) :
    straightChar K ν (h * g * h⁻¹) = straightChar K ν g := by
  unfold straightChar
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul]
  congr 2
  group

/-- The trace of a group algebra element on a module, through its coefficients. -/
theorem trace_asAlgebraHom (ν : n.Partition) (r : K[Perm (Fin n)]) :
    LinearMap.trace K _ ((spechtRep K (straight ν) n).asAlgebraHom r)
      = ∑ g, r.coeff g * straightChar K ν g := by
  have : (spechtRep K (straight ν) n).asAlgebraHom r
      = ∑ g, r.coeff g • spechtRep K (straight ν) n g := by
    rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum_fintype]
    exact fun _ => zero_smul _ _
  simp only [this, map_sum, map_smul, smul_eq_mul, straightChar]

/-- Density: an element of the group algebra acting as a prescribed endomorphism, commuting with
all module endomorphisms, on a finite-dimensional semisimple module. -/
theorem exists_smul_eq (M : Type*) [AddCommGroup M] [Module K M] [Module K[Perm (Fin n)] M]
    [IsScalarTower K K[Perm (Fin n)] M] [FiniteDimensional K M]
    [IsSemisimpleModule K[Perm (Fin n)] M]
    (f : M →ₗ[K] M) (hf : ∀ (φ : Module.End K[Perm (Fin n)] M) (m : M), f (φ m) = φ (f m)) :
    ∃ r : K[Perm (Fin n)], ∀ m, f m = r • m := by
  classical
  have hr : ∀ (r : K[Perm (Fin n)]) (c : K) (m : M), r • c • m = c • r • m :=
    fun r c m => smul_comm r c m
  set F : Module.End (Module.End K[Perm (Fin n)] M) M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun φ m => hf φ m }
  set b := Module.finBasis K M
  obtain ⟨r, h⟩ := jacobson_density (R := K[Perm (Fin n)]) F (univ.image b)
  refine ⟨r, fun m => ?_⟩
  have : f = { toFun := fun m => r • m
               map_add' := smul_add r
               map_smul' := hr r } :=
    b.ext fun i => h _ (mem_image_of_mem _ (mem_univ _))
  exact LinearMap.congr_fun this m

/-- Hom between non-isomorphic simple modules vanishes. -/
theorem eq_zero_of_not_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N]
    (h : IsEmpty (M ≃ₗ[R] N)) (φ : M →ₗ[R] N) : φ = 0 := by
  rcases φ.bijective_or_eq_zero with hb | h0
  · exact (h.false (LinearEquiv.ofBijective φ hb)).elim
  · exact h0

/-- The characters of the straight modules are linearly independent. -/
theorem linearIndependent_straightChar (hK : (n.factorial : K) ≠ 0) :
    LinearIndependent K fun ν : n.Partition => straightChar K ν := by
  classical
  have := neZero_card_perm hK
  have simple := fun ν : n.Partition => isSimpleModule_straight hK ν
  rw [Fintype.linearIndependent_iff]
  intro a ha ν
  set X : n.Partition → Type _ := fun μ => SpechtMod K (straight μ) n with hX
  have := nontrivial_spechtMod (K := K) (isSkew_straight ν) (card_straight ν) hK
  -- a rank one endomorphism of `S^ν`
  obtain ⟨x, hx⟩ := exists_ne (0 : X ν)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hx
  set q : X ν →ₗ[K] X ν := (l x)⁻¹ • l.smulRight x with hq
  have trq : LinearMap.trace K (X ν) q = 1 := by
    rw [hq, map_smul, LinearMap.trace_smulRight, smul_eq_mul, inv_mul_cancel₀ hl]
  set f : (∀ μ, X μ) →ₗ[K] (∀ μ, X μ) :=
    LinearMap.single K X ν ∘ₗ q ∘ₗ LinearMap.proj ν with hf
  have comm : ∀ (φ : Module.End K[Perm (Fin n)] (∀ μ, X μ)) (m : ∀ μ, X μ),
      f (φ m) = φ (f m) := by
    intro φ m
    set block : ∀ μ κ : n.Partition, X κ →ₗ[K[Perm (Fin n)]] X μ := fun μ κ =>
      LinearMap.proj μ ∘ₗ φ ∘ₗ LinearMap.single K[Perm (Fin n)] X κ with hblock
    have off : ∀ μ κ, μ ≠ κ → block μ κ = 0 := fun μ κ h =>
      eq_zero_of_not_equiv ⟨fun e => h (straight_injective hK e).symm⟩ _
    have diag : ∀ μ (v : ∀ μ, X μ), φ v μ = block μ μ (v μ) := by
      intro μ v
      conv_lhs => rw [← univ_sum_single v]
      rw [map_sum, Finset.sum_apply, sum_eq_single μ]
      · rfl
      · intro κ _ h
        exact LinearMap.congr_fun (off μ κ h.symm) (v κ)
      · exact fun h => absurd (mem_univ _) h
    obtain ⟨c, hc⟩ := end_straight_scalar hK ν (block ν ν)
    have lhs : f (φ m) = Pi.single ν (c • q (m ν)) := by
      change Pi.single ν (q (φ m ν)) = _
      rw [diag, hc, map_smul]
    rw [lhs]
    funext μ
    rw [diag μ (f m)]
    change _ = block μ μ ((Pi.single ν (q (m ν)) : ∀ μ, X μ) μ)
    rcases eq_or_ne μ ν with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same, hc]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
  obtain ⟨r, hr⟩ := exists_smul_eq (∀ μ, X μ) f comm
  have tr : ∀ μ, ∑ g, r.coeff g * straightChar K μ g = if μ = ν then 1 else 0 := by
    intro μ
    rw [← trace_asAlgebraHom]
    set c := (spechtEquiv K (straight μ) n) with hc
    have act : ∀ v : spechtModule K (straight μ) n,
        (spechtRep K (straight μ) n).asAlgebraHom r v = c (f (Pi.single μ (c.symm v)) μ) := by
      intro v
      rw [hr, Pi.smul_apply, Pi.single_eq_same, spechtEquiv_smul]
      exact congrArg _ (c.apply_symm_apply v).symm
    split_ifs with h
    · subst h
      change LinearMap.trace K (X μ) ((spechtRep K (straight μ) n).asAlgebraHom r) = 1
      refine (congrArg _ (LinearMap.ext fun v => ?_)).trans trq
      change (spechtRep K (straight μ) n).asAlgebraHom r (c v) = c (q v)
      rw [act, show c.symm (c v) = v from c.symm_apply_apply v]
      exact congrArg c ((Pi.single_eq_same (M := X) μ _).trans
        (congrArg q (Pi.single_eq_same (M := X) μ v)))
    · have : (spechtRep K (straight μ) n).asAlgebraHom r = 0 := by
        refine LinearMap.ext fun v => ?_
        rw [act]
        change c ((Pi.single ν (q ((Pi.single μ (c.symm v) : ∀ μ, X μ) ν)) : ∀ μ, X μ) μ) = 0
        rw [Pi.single_eq_of_ne h, map_zero]
      rw [this, map_zero]
  have key : ∑ g, r.coeff g * (∑ μ, a μ • straightChar K μ) g = a ν := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (r.coeff _), ← mul_sum, tr, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq' univ ν, if_pos (mem_univ _)]
  rw [ha] at key
  simpa using key.symm

/-- Every class function is a combination of the straight characters. -/
theorem classFunction_mem_span (hK : (n.factorial : K) ≠ 0) (F : Perm (Fin n) → K)
    (hF : ∀ g h, F (h * g * h⁻¹) = F g) :
    F ∈ Submodule.span K (Set.range fun ν : n.Partition => straightChar K ν) := by
  classical
  set P := (Fintype.card (Fin n)).Partition with hP
  set part' : Perm (Fin n) → P := fun g => g.partition with hpart
  set pull : (P → K) →ₗ[K] (Perm (Fin n) → K) := LinearMap.funLeft K K part' with hpull
  have factor : ∀ G : Perm (Fin n) → K, (∀ g h, G (h * g * h⁻¹) = G g) →
      G ∈ LinearMap.range pull := by
    intro G hG
    have factors : Function.FactorsThrough G part' := by
      intro a b h
      obtain ⟨c, hc⟩ := isConj_iff.1 (Perm.partition_eq_of_isConj.2 h)
      rw [← hc, hG]
    exact ⟨Function.extend part' G 0, funext fun g => factors.extend_apply 0 g⟩
  have le : Submodule.span K (Set.range fun ν : n.Partition => straightChar K ν)
      ≤ LinearMap.range pull := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ν, rfl⟩
    exact factor _ fun g h => straightChar_conj ν g h
  have dim : Module.finrank K (LinearMap.range pull)
      ≤ Module.finrank K
        (Submodule.span K (Set.range fun ν : n.Partition => straightChar K ν)) := by
    rw [finrank_span_eq_card (linearIndependent_straightChar hK)]
    refine (LinearMap.finrank_range_le pull).trans_eq ?_
    rw [Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_congr (Equiv.cast (by rw [hP, Fintype.card_fin]))
  rw [Submodule.eq_of_le_of_finrank_le le dim]
  exact factor F hF

/-- **The straight modules exhaust the simple modules** (among the finite-dimensional ones). -/
theorem exists_equiv_straight (hK : (n.factorial : K) ≠ 0) (Y : Type*) [AddCommGroup Y]
    [Module K Y] [Module K[Perm (Fin n)] Y] [IsScalarTower K K[Perm (Fin n)] Y]
    [FiniteDimensional K Y] [IsSimpleModule K[Perm (Fin n)] Y] :
    ∃ ν : n.Partition, Nonempty (Y ≃ₗ[K[Perm (Fin n)]] SpechtMod K (straight ν) n) := by
  classical
  have := neZero_card_perm hK
  have simple := fun ν : n.Partition => isSimpleModule_straight hK ν
  by_contra hcon
  push Not at hcon
  set X : n.Partition → Type _ := fun μ => SpechtMod K (straight μ) n with hX
  set f : (Y × ∀ μ, X μ) →ₗ[K] (Y × ∀ μ, X μ) :=
    LinearMap.inl K Y (∀ μ, X μ) ∘ₗ LinearMap.fst K Y (∀ μ, X μ) with hf
  have comm : ∀ (φ : Module.End K[Perm (Fin n)] (Y × ∀ μ, X μ)) (m : Y × ∀ μ, X μ),
      f (φ m) = φ (f m) := by
    intro φ m
    have h1 : ∀ μ, LinearMap.proj μ ∘ₗ LinearMap.snd K[Perm (Fin n)] Y (∀ μ, X μ) ∘ₗ φ ∘ₗ
        LinearMap.inl K[Perm (Fin n)] Y (∀ μ, X μ) = 0 := fun μ =>
      eq_zero_of_not_equiv (hcon μ) _
    have h2 : LinearMap.fst K[Perm (Fin n)] Y (∀ μ, X μ) ∘ₗ φ ∘ₗ
        LinearMap.inr K[Perm (Fin n)] Y (∀ μ, X μ) = 0 := by
      refine LinearMap.pi_ext fun μ x => ?_
      have : (LinearMap.fst K[Perm (Fin n)] Y (∀ μ, X μ) ∘ₗ φ ∘ₗ
          LinearMap.inr K[Perm (Fin n)] Y (∀ μ, X μ)) ∘ₗ
          LinearMap.single K[Perm (Fin n)] X μ = 0 :=
        eq_zero_of_not_equiv ⟨fun e => (hcon μ).false e.symm⟩ _
      exact LinearMap.congr_fun this x
    have split : φ m = φ (m.1, 0) + φ (0, m.2) := by
      rw [← map_add]
      simp
    have a : (φ (m.1, 0)).2 = 0 := funext fun μ => LinearMap.congr_fun (h1 μ) m.1
    have b : (φ (0, m.2)).1 = 0 := LinearMap.congr_fun h2 m.2
    change ((φ m).1, (0 : ∀ μ, X μ)) = φ (m.1, 0)
    refine Prod.ext ?_ a.symm
    rw [split, Prod.fst_add, b, add_zero]
  obtain ⟨r, hr⟩ := exists_smul_eq (Y × ∀ μ, X μ) f comm
  have rY : ∀ y : Y, r • y = y := by
    intro y
    have := congrArg Prod.fst (hr (y, 0))
    exact this.symm
  have rX : ∀ (μ) (x : X μ), r • x = 0 := by
    intro μ x
    have := congrFun (congrArg Prod.snd (hr (0, Pi.single μ x))) μ
    simp only [Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same] at this
    exact this.symm
  -- symmetrize over conjugation
  set of' := MonoidAlgebra.of K (Perm (Fin n)) with hof
  set z : K[Perm (Fin n)] := ∑ g, of' g * r * of' g⁻¹ with hz
  have inv : ∀ g : Perm (Fin n), of' g * of' g⁻¹ = 1 := fun g => by
    rw [← map_mul, mul_inv_cancel, map_one]
  have zY : ∀ y : Y, z • y = (Fintype.card (Perm (Fin n)) : K) • y := by
    intro y
    rw [hz, sum_smul, Nat.cast_smul_eq_nsmul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun g _ => ?_
    rw [mul_smul, mul_smul, rY, ← mul_smul, inv, one_smul]
  have zX : ∀ (μ) (x : X μ), z • x = 0 := by
    intro μ x
    rw [hz, sum_smul]
    refine sum_eq_zero fun g _ => ?_
    rw [mul_smul, mul_smul, rX, smul_zero]
  have central : ∀ h g : Perm (Fin n), z.coeff (h * g * h⁻¹) = z.coeff g := by
    intro h g
    have e : of' h⁻¹ * z * of' h = z := by
      rw [hz, mul_sum, sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun k => ?_
      simp only [coe_mulLeft, mul_inv_rev, inv_inv, map_mul, mul_assoc]
    conv_rhs => rw [← e]
    simp only [hof, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_one, inv_inv, mul_assoc]
  have tr : ∀ μ, ∑ g, z.coeff g * straightChar K μ g = 0 := by
    intro μ
    rw [← trace_asAlgebraHom]
    have : (spechtRep K (straight μ) n).asAlgebraHom z = 0 := by
      refine LinearMap.ext fun v => ?_
      have := congrArg (spechtEquiv K (straight μ) n)
        (zX μ ((spechtEquiv K (straight μ) n).symm v))
      rw [spechtEquiv_smul, map_zero,
        LinearEquiv.apply_symm_apply] at this
      exact this
    rw [this, map_zero]
  have pairing : ∀ F : Perm (Fin n) → K, (∀ g h, F (h * g * h⁻¹) = F g) →
      ∑ g, z.coeff g * F g = 0 := by
    intro F hF
    have := classFunction_mem_span hK F hF
    clear hF
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨μ, rfl⟩ := hx
      exact tr μ
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      rw [hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (z.coeff _) a, ← mul_sum]
      rw [hx, mul_zero]
  have z0 : z = 0 := by
    refine MonoidAlgebra.ext (Finsupp.ext fun g0 => ?_)
    set C : Finset (Perm (Fin n)) := {g | IsConj g0 g} with hC
    have h := pairing (fun g => if IsConj g0 g then 1 else 0) fun g h => by
      have : IsConj g0 (h * g * h⁻¹) ↔ IsConj g0 g := by
        have c : IsConj g (h * g * h⁻¹) := isConj_iff.2 ⟨h, rfl⟩
        exact ⟨fun x => x.trans c.symm, fun x => x.trans c⟩
      simp only [this]
    have const : ∀ g ∈ C, z.coeff g = z.coeff g0 := by
      intro g hg
      obtain ⟨c, rfl⟩ := isConj_iff.1 (mem_filter.1 hg).2
      exact central c g0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [← sum_filter, ← hC, sum_congr rfl const, sum_const, nsmul_eq_mul] at h
    have hC0 : (C.card : K) ≠ 0 := by
      have dvd : C.card ∣ n.factorial := by
        have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
          (ConjAct (Perm (Fin n))) g0
        have h2 : C.card = Fintype.card (MulAction.orbit (ConjAct (Perm (Fin n))) g0) := by
          rw [← Set.toFinset_card]
          congr 1
          ext g
          rw [Set.mem_toFinset, ConjAct.mem_orbit_conjAct, hC, mem_filter]
          exact ⟨fun x => x.2.symm, fun x => ⟨mem_univ _, x.symm⟩⟩
        have h3 : Fintype.card (ConjAct (Perm (Fin n))) = n.factorial := by
          rw [ConjAct.card, Fintype.card_perm, Fintype.card_fin]
        exact ⟨_, by rw [h2, ← h3, h1]⟩
      intro h0
      obtain ⟨k, hk⟩ := dvd
      exact hK (by rw [hk, Nat.cast_mul, h0, zero_mul])
    simpa using (mul_eq_zero.1 h).resolve_left hC0
  have : Nontrivial Y := IsSimpleModule.nontrivial K[Perm (Fin n)] Y
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  have h := zY y
  rw [z0, zero_smul] at h
  have hG : (Fintype.card (Perm (Fin n)) : K) ≠ 0 := by
    rwa [Fintype.card_perm, Fintype.card_fin]
  exact hy ((smul_eq_zero.1 h.symm).resolve_left hG)

/-! ### The decomposition -/

/-- The invariants of a set of group elements in a module over the group algebra. -/
def invariantsOf (H : Subgroup (Perm (Fin n))) (M : Type*) [AddCommGroup M] [Module K M]
    [Module K[Perm (Fin n)] M] [IsScalarTower K K[Perm (Fin n)] M] : Submodule K M where
  carrier := {m | ∀ g ∈ H, MonoidAlgebra.of K (Perm (Fin n)) g • m = m}
  add_mem' ha hb g hg := by rw [smul_add, ha g hg, hb g hg]
  zero_mem' _ _ := smul_zero _
  smul_mem' c m h g hg := by rw [smul_comm, h g hg]

theorem finrank_invariantsOf_congr (H : Subgroup (Perm (Fin n))) {M N : Type*} [AddCommGroup M]
    [Module K M] [Module K[Perm (Fin n)] M] [IsScalarTower K K[Perm (Fin n)] M]
    [AddCommGroup N] [Module K N] [Module K[Perm (Fin n)] N]
    [IsScalarTower K K[Perm (Fin n)] N] (e : M ≃ₗ[K[Perm (Fin n)]] N) :
    Module.finrank K (invariantsOf (K := K) H M)
      = Module.finrank K (invariantsOf (K := K) H N) := by
  have : (invariantsOf (K := K) H M).map (e.restrictScalars K).toLinearMap
      = invariantsOf (K := K) H N := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩ g hg
      change MonoidAlgebra.of K (Perm (Fin n)) g • e v = e v
      rw [← e.map_smul, hv g hg]
    · refine ⟨e.symm w, fun g hg => ?_, e.apply_symm_apply w⟩
      rw [← e.symm.map_smul, hw g hg]
  rw [← this]
  exact ((e.restrictScalars K).finrank_map_eq _).symm

theorem finrank_invariantsOf_pi (H : Subgroup (Perm (Fin n))) {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, Module K[Perm (Fin n)] (M i)] [∀ i, IsScalarTower K K[Perm (Fin n)] (M i)]
    [∀ i, FiniteDimensional K (M i)] :
    Module.finrank K (invariantsOf (K := K) H (∀ i, M i))
      = ∑ i, Module.finrank K (invariantsOf (K := K) H (M i)) := by
  have e : invariantsOf (K := K) H (∀ i, M i)
      ≃ₗ[K] (∀ i, invariantsOf (K := K) H (M i)) :=
    { toFun := fun v i => ⟨v.1 i, fun g hg => congrFun (v.2 g hg) i⟩
      invFun := fun w => ⟨fun i => (w i).1, fun g hg => funext fun i => (w i).2 g hg⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem finrank_invariantsOf_spechtMod (hD : IsSkew D) (hn : D.card = n)
    (hK : (n.factorial : K) ≠ 0) {m : ℕ} {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) :
    Module.finrank K (invariantsOf (K := K) (youngSubgroup hγ) (SpechtMod K D n))
      = kostka D γ := by
  rw [← finrank_invariants_spechtRep K hD hn hK hγ]
  set a := (spechtEquiv K D n) with ha
  have : (invariantsOf (K := K) (youngSubgroup hγ) (SpechtMod K D n)).map a.toLinearMap
      = youngInvariants K D n hγ := by
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩ g hg
      change spechtRep K D n g (a v) = a v
      rw [← asModuleEquiv_of_smul, hv g hg]
    · refine ⟨a.symm w, fun g hg => a.injective ?_, a.apply_symm_apply w⟩
      rw [asModuleEquiv_of_smul, a.apply_symm_apply]
      exact hw g hg
  rw [← this]
  exact (a.finrank_map_eq _).symm

/-- **`eq:integer-multiplicities`**: the Littlewood--Richardson multiplicities are nonnegative
and `S^D_K ≃ ⨁_ν (S^ν_K)^{c_D(ν)}`. -/
theorem spechtMod_equiv_sum_straight (hD : IsSkew D) (hn : D.card = n)
    (hK : (n.factorial : K) ≠ 0) :
    (∀ ν : n.Partition, 0 ≤ lrCoeff D n ν) ∧
      Nonempty (SpechtMod K D n ≃ₗ[K[Perm (Fin n)]]
        ∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
          SpechtMod K (straight j.1) n) := by
  classical
  have := neZero_card_perm hK
  have simple := fun ν : n.Partition => isSimpleModule_straight hK ν
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp K[Perm (Fin n)]
    (SpechtMod K D n)
  have : IsNoetherian K[Perm (Fin n)] (SpechtMod K D n) :=
    isNoetherian_of_tower K inferInstance
  have hfin : Finite s := by
    have hne : ∀ m : s, Nontrivial m.1 := fun m =>
      have := hs m
      IsSimpleModule.nontrivial K[Perm (Fin n)] m.1
    have : FiniteDimensional K (Π₀ m : s, m.1) := Module.Finite.equiv (e.restrictScalars K)
    have li : LinearIndependent K fun m : s =>
        (DFinsupp.single m (exists_ne (0 : m.1)).choose : Π₀ m : s, m.1) := by
      rw [linearIndependent_iff']
      intro t c h m hm
      have := congrArg (fun v : Π₀ m : s, m.1 => v m) h
      simp only [DFinsupp.finsetSum_apply, DFinsupp.smul_apply, DFinsupp.zero_apply] at this
      rw [sum_eq_single m, DFinsupp.single_eq_same] at this
      · exact (smul_eq_zero.1 this).resolve_right (exists_ne (0 : m.1)).choose_spec
      · intro k _ hk
        rw [DFinsupp.single_eq_of_ne hk.symm, smul_zero]
      · exact fun h => absurd hm h
    exact li.finite
  have := Fintype.ofFinite s
  have pick : ∀ m : s, ∃ ν : n.Partition,
      Nonempty (m.1 ≃ₗ[K[Perm (Fin n)]] SpechtMod K (straight ν) n) := by
    intro m
    have := hs m
    have : FiniteDimensional K m.1 :=
      FiniteDimensional.of_injective (m.1.subtype.restrictScalars K) Subtype.val_injective
    exact exists_equiv_straight hK m.1
  choose ν hν using pick
  set e' : SpechtMod K D n ≃ₗ[K[Perm (Fin n)]] ∀ m : s, SpechtMod K (straight (ν m)) n :=
    (e.trans DFinsupp.linearEquivFunOnFintype).trans
      (LinearEquiv.piCongrRight fun m => (hν m).some) with he'
  set a : n.Partition → ℕ := fun μ => Fintype.card {m : s // ν m = μ} with ha
  have mult : ∀ β : n.Partition,
      (kostka D (comp β) : ℤ) = ∑ μ, (a μ : ℤ) * kostka (straight μ) (comp β) := by
    intro β
    have hγ : ∑ j, comp β j = n := sum_comp β
    have h := finrank_invariantsOf_congr (K := K) (youngSubgroup hγ) e'
    rw [finrank_invariantsOf_spechtMod hD hn hK hγ, finrank_invariantsOf_pi,
      sum_congr rfl fun m _ => finrank_invariantsOf_spechtMod (K := K) (isSkew_straight (ν m))
        (card_straight (ν m)) hK hγ] at h
    rw [h]
    push_cast
    rw [← Fintype.sum_fiberwise ν]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_congr rfl (g := fun _ => (kostka (straight μ) (comp β) : ℤ))
      fun m _ => by rw [m.2], sum_const, card_univ, nsmul_eq_mul]
  have coeff : ∀ μ, lrCoeff D n μ = a μ := by
    have h : Matrix.vecMul (fun μ => (a μ : ℤ)) (kostkaMatrix n)
        = Matrix.vecMul (lrCoeff D n) (kostkaMatrix n) := by
      rw [lrCoeff_vecMul_kostkaMatrix]
      exact funext fun β => (mult β).symm
    have h2 := congrArg (fun v => Matrix.vecMul v (kostkaMatrix n)⁻¹) h
    simp only [Matrix.vecMul_vecMul,
      Matrix.mul_nonsing_inv (kostkaMatrix n) (by rw [det_kostkaMatrix]; exact isUnit_one),
      Matrix.vecMul_one] at h2
    exact fun μ => (congrFun h2 μ).symm
  refine ⟨fun μ => by rw [coeff]; exact Int.natCast_nonneg _, ⟨?_⟩⟩
  have card : ∀ μ, (lrCoeff D n μ).toNat = a μ := fun μ => by rw [coeff, Int.toNat_natCast]
  set σ : (Σ μ : n.Partition, Fin (lrCoeff D n μ).toNat) ≃ s :=
    (Equiv.sigmaCongrRight fun μ => (Fintype.equivFinOfCardEq (card μ).symm).symm).trans
      (Equiv.sigmaFiberEquiv ν) with hσ
  have type : ∀ j, ν (σ j) = j.1 := fun j =>
    ((Fintype.equivFinOfCardEq (card j.1).symm).symm j.2).2
  have change' : ∀ j : Σ μ : n.Partition, Fin (lrCoeff D n μ).toNat,
      Nonempty (SpechtMod K (straight (ν (σ j))) n ≃ₗ[K[Perm (Fin n)]]
        SpechtMod K (straight j.1) n) := by
    intro j
    rw [type j]
    exact ⟨LinearEquiv.refl _ _⟩
  exact e'.trans ((LinearEquiv.piCongrLeft' K[Perm (Fin n)]
    (fun m : s => SpechtMod K (straight (ν m)) n) σ.symm).trans
      (LinearEquiv.piCongrRight fun j => (change' j).some))

/-- **`thm:specht-descents`, modules**: over a field in which `n!` is invertible, two skew
diagrams of area `n` have the same skew Schur function if and only if their skew Specht modules
are isomorphic. -/
theorem cellSchur_eq_iff_spechtMod_equiv (hD : IsSkew D) (hE : IsSkew E) (hn : D.card = n)
    (hm : E.card = n) (hK : (n.factorial : K) ≠ 0) :
    cellSchur D = cellSchur E ↔
      Nonempty (SpechtMod K D n ≃ₗ[K[Perm (Fin n)]] SpechtMod K E n) := by
  constructor
  · intro h
    have e : lrCoeff D n = lrCoeff E n :=
      funext ((cellSchur_eq_iff_lrCoeff hD hE hn hm).1 h)
    obtain ⟨-, ⟨a⟩⟩ := spechtMod_equiv_sum_straight hD hn hK
    obtain ⟨-, ⟨b⟩⟩ := spechtMod_equiv_sum_straight hE hm hK
    rw [e] at a
    exact ⟨a.trans b.symm⟩
  · rintro ⟨e⟩
    set a := (spechtEquiv K D n) with ha
    set b := (spechtEquiv K E n) with hb
    refine cellSchur_eq_of_specht_equiv K hD hE hn hm hK
      ((a.symm.trans (e.restrictScalars K)).trans b) fun g v => ?_
    have h1 : a.symm (spechtRep K D n g v) = MonoidAlgebra.of K (Perm (Fin n)) g • a.symm v :=
      spechtEquiv_symm_rho g v
    change b (e (a.symm _)) = spechtRep K E n g (b (e (a.symm v)))
    rw [h1, e.map_smul, asModuleEquiv_of_smul]

/-- **`thm:specht-descents`, "over one, equivalently every, field"**: isomorphism of the skew
Specht modules does not depend on the field, among those in which `n!` is invertible. -/
theorem spechtMod_equiv_iff_of_field (L : Type*) [Field L] (hD : IsSkew D) (hE : IsSkew E)
    (hn : D.card = n) (hm : E.card = n) (hK : (n.factorial : K) ≠ 0)
    (hL : (n.factorial : L) ≠ 0) :
    Nonempty (SpechtMod K D n ≃ₗ[K[Perm (Fin n)]] SpechtMod K E n) ↔
      Nonempty (SpechtMod L D n ≃ₗ[L[Perm (Fin n)]] SpechtMod L E n) :=
  (cellSchur_eq_iff_spechtMod_equiv hD hE hn hm hK).symm.trans
    (cellSchur_eq_iff_spechtMod_equiv hD hE hn hm hL)

/-! ### Characters -/

theorem trace_one_eq {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    LinearMap.trace K V 1 = Module.finrank K V := LinearMap.trace_one K V

theorem trace_eq_of_intertwine {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (e : V ≃ₗ[K] W) (f : V →ₗ[K] V) (g : W →ₗ[K] W) (h : ∀ v, e (f v) = g (e v)) :
    LinearMap.trace K V f = LinearMap.trace K W g := by
  have : g = e.conj f := by
    refine LinearMap.ext fun w => ?_
    rw [LinearEquiv.conj_apply_apply, h, e.apply_symm_apply]
  rw [this, LinearMap.trace_conj']

/-- The character of the skew Specht module. -/
noncomputable def spechtChar (K : Type*) [Field K] (D : Diagram) (n : ℕ) (g : Perm (Fin n)) : K :=
  LinearMap.trace K _ (spechtRep K D n g)

theorem spechtChar_one (hD : IsSkew D) (hn : D.card = n) (hK : (n.factorial : K) ≠ 0) :
    spechtChar K D n 1 = (Nat.card (SYT D) : K) := by
  rw [spechtChar, map_one, ← finrank_spechtModule K hD hn hK]
  exact trace_one_eq (V := spechtModule K D n)

/-- The sum of the character over a Young subgroup counts tableaux. -/
theorem sum_spechtChar_young [CharZero K] (hD : IsSkew D) (hn : D.card = n) {m : ℕ}
    {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) [Fintype (youngSubgroup hγ)] :
    ∑ h : youngSubgroup hγ, spechtChar K D n h.1
      = (Nat.card (youngSubgroup hγ) : K) * kostka D γ := by
  have hK : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h0 : (Nat.card (youngSubgroup hγ) : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card (youngSubgroup hγ) : K) := invertibleOfNonzero h0
  have h := Representation.card_inv_mul_sum_char_eq_finrank
    (k := K) (G := youngSubgroup hγ) (V := spechtModule K D n)
    ((spechtRep K D n).comp (youngSubgroup hγ).subtype)
  have e : Representation.invariants (k := K) (G := youngSubgroup hγ) (V := spechtModule K D n)
      ((spechtRep K D n).comp (youngSubgroup hγ).subtype) = youngInvariants K D n hγ := by
    ext v
    exact ⟨fun hv g hg => hv ⟨g, hg⟩, fun hv g => hv g.1 g.2⟩
  rw [e, finrank_invariants_spechtRep K hD hn hK hγ, inv_mul_eq_iff_eq_mul₀ h0] at h
  exact h

/-- **`thm:specht-descents`, characters**: in characteristic zero the skew Schur functions agree
exactly when the characters of the skew Specht modules agree after division by dimension. -/
theorem cellSchur_eq_iff_spechtChar [CharZero K] (hD : IsSkew D) (hE : IsSkew E)
    (hn : D.card = n) (hm : E.card = n) :
    cellSchur D = cellSchur E ↔
      ∀ g, spechtChar K D n g / spechtChar K D n 1
        = spechtChar K E n g / spechtChar K E n 1 := by
  classical
  have hK : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have fD : (Nat.card (SYT D) : K) ≠ 0 := Nat.cast_ne_zero.2 (card_SYT_pos D).ne'
  have fE : (Nat.card (SYT E) : K) ≠ 0 := Nat.cast_ne_zero.2 (card_SYT_pos E).ne'
  simp only [spechtChar_one hD hn hK, spechtChar_one hE hm hK, div_eq_div_iff fD fE]
  constructor
  · intro h g
    obtain ⟨e⟩ := (cellSchur_eq_iff_spechtMod_equiv (K := K) hD hE hn hm hK).1 h
    set e' : spechtModule K D n ≃ₗ[K] spechtModule K E n :=
      ((spechtEquiv K D n).symm.trans (e.restrictScalars K)).trans (spechtEquiv K E n) with he'
    have inter : ∀ v, e' (spechtRep K D n g v) = spechtRep K E n g (e' v) := by
      intro v
      change spechtEquiv K E n (e ((spechtEquiv K D n).symm (spechtRep K D n g v)))
        = spechtRep K E n g (spechtEquiv K E n (e ((spechtEquiv K D n).symm v)))
      rw [spechtEquiv_symm_rho, e.map_smul, asModuleEquiv_of_smul]
    have hf : Nat.card (SYT D) = Nat.card (SYT E) := by
      rw [← finrank_spechtModule K hD hn hK, ← finrank_spechtModule K hE hm hK]
      exact e'.finrank_eq
    rw [spechtChar, spechtChar, hf]
    exact congrArg (· * _) (trace_eq_of_intertwine (V := spechtModule K D n)
      (W := spechtModule K E n) e' _ _ inter)
  · intro h
    refine cellSchur_eq_of_kostka_mul hD hE fun m γ => ?_
    by_cases hγ : ∑ j, γ j = n
    · have h0 : (Nat.card (youngSubgroup hγ) : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      have key : (Nat.card (youngSubgroup hγ) : K) * kostka D γ * Nat.card (SYT E)
          = (Nat.card (youngSubgroup hγ) : K) * kostka E γ * Nat.card (SYT D) := by
        rw [← sum_spechtChar_young hD hn hγ, ← sum_spechtChar_young hE hm hγ, sum_mul, sum_mul]
        exact sum_congr rfl fun g _ => h g.1
      rw [mul_assoc, mul_assoc] at key
      exact_mod_cast mul_left_cancel₀ h0 key
    · rw [kostka_eq_zero (hn ▸ hγ), kostka_eq_zero (hm ▸ hγ), zero_mul, zero_mul]

end SkewExistenceAyb.Components
