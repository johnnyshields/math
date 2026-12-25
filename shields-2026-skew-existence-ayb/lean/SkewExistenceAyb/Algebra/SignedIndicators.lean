/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Signed indicator bases from a maximal isotropic space

The linear algebra in the proofs of `lem:sign-installations` and of the mixed insertion.

* `exists_signed_basis`: a space of functions closed under triple products is spanned by signed
  indicators with disjoint supports.
* `mem_boardPairs_perp_iff`: the space `𝓘` of output pairs of a symmetric board is its own
  perpendicular.
* `quadratic_iff_preserves`: the weights whose quadratic vanishes on a maximal isotropic space are
  those whose twist `diag (Z, -Z)` preserves it, and they are closed under triple products.
* `affine_weights_mul_mem`: the same closure with an affine shift.
-/

namespace SkewExistenceAyb

open Finset Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

/-! ### Signed indicators -/

/-- A vector of a subspace over an infinite field avoiding every member of a finite family of
linear conditions which do not vanish on the whole subspace. -/
private theorem exists_avoiding [Infinite K] (V : Submodule K (ι → K)) {J : Type*} [Finite J]
    (φ : J → Module.Dual K V) : ∃ z : V, ∀ j, φ j ≠ 0 → φ j z ≠ 0 := by
  classical
  have := Fintype.ofFinite J
  by_contra h
  push Not at h
  have hcover : (⋃ j : {j : J // φ j ≠ 0}, (LinearMap.ker (φ j.1) : Set V)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨j, hj, h0⟩ := h z
    exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, h0⟩
  obtain ⟨j, hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
  exact j.2 (LinearMap.ker_eq_top.1 hj)

/-- **The signed indicator basis.**  A space of functions on a finite set closed under triple
products is spanned by members with values in `{-1, 0, 1}` and pairwise disjoint supports. -/
theorem exists_signed_basis [CharZero K] (V : Submodule K (ι → K))
    (hV : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a * b * c ∈ V) :
    ∃ s : Finset (ι → K), (∀ e ∈ s, e ∈ V ∧ ∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) ∧
      (∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ∀ i, e i = 0 ∨ e' i = 0) ∧
      Submodule.span K (s : Set (ι → K)) = V := by
  classical
  -- a generic member
  set ev : ι → Module.Dual K V := fun i => (LinearMap.proj i) ∘ₗ V.subtype with hev
  obtain ⟨z, hz⟩ := exists_avoiding V
    (Sum.elim ev (Sum.elim (fun p : ι × ι => ev p.1 - ev p.2) fun p : ι × ι => ev p.1 + ev p.2))
  set g : ι → K := (z : ι → K) with hg
  have gV : g ∈ V := z.2
  have gen0 : ∀ i, g i = 0 → ∀ w ∈ V, w i = 0 := by
    intro i h w hw
    by_contra hne
    exact hz (Sum.inl i) (fun c => hne (LinearMap.congr_fun c ⟨w, hw⟩)) h
  have genm : ∀ i j, g i = g j → ∀ w ∈ V, w i = w j := by
    intro i j h w hw
    by_contra hne
    exact hz (Sum.inr (Sum.inl (i, j)))
      (fun c => hne (sub_eq_zero.1 (LinearMap.congr_fun c ⟨w, hw⟩))) (sub_eq_zero.2 h)
  have genp : ∀ i j, g i = -g j → ∀ w ∈ V, w i = -w j := by
    intro i j h w hw
    by_contra hne
    exact hz (Sum.inr (Sum.inr (i, j)))
      (fun c => hne (eq_neg_of_add_eq_zero_left (LinearMap.congr_fun c ⟨w, hw⟩)))
      (by
        change g i + g j = 0
        rw [h, neg_add_cancel])
  -- odd polynomials of the generic member lie in the space
  have podd : ∀ n : ℕ, (fun i => g i * (g i ^ 2) ^ n) ∈ V := by
    intro n
    induction n with
    | zero => simpa using gV
    | succ n ih =>
      have := hV _ ih _ gV _ gV
      convert this using 1
      funext i
      simp only [Pi.mul_apply]
      ring
  have poly : ∀ P : Polynomial K, (fun i => g i * P.eval (g i ^ 2)) ∈ V := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      convert V.add_mem hp hq using 1
      funext i
      simp only [Polynomial.eval_add, Pi.add_apply]
      ring
    | monomial n a =>
      convert V.smul_mem a (podd n) using 1
      funext i
      simp only [Polynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
      ring
  -- the indicator of the class of `i`
  set T : Finset K := univ.image fun i => g i ^ 2 with hT
  set e : ι → ι → K := fun i j => if g j ^ 2 = g i ^ 2 then g j / g i else 0 with he
  have eV : ∀ i, g i ≠ 0 → e i ∈ V := by
    intro i hi
    have hiT : g i ^ 2 ∈ T := mem_image.2 ⟨i, mem_univ _, rfl⟩
    set P := Lagrange.basis T id (g i ^ 2) with hP
    have := V.smul_mem (g i)⁻¹ (poly P)
    convert this using 1
    funext j
    have hjT : g j ^ 2 ∈ T := mem_image.2 ⟨j, mem_univ _, rfl⟩
    simp only [he, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [h, hP, show Polynomial.eval (g i ^ 2) (Lagrange.basis T id (g i ^ 2)) = 1 from
        Lagrange.eval_basis_self (Set.injOn_id _) hiT]
      rw [mul_one, div_eq_inv_mul]
    · rw [hP, show Polynomial.eval (g j ^ 2) (Lagrange.basis T id (g i ^ 2)) = 0 from
        Lagrange.eval_basis_of_ne (v := id) (Ne.symm h) hjT, mul_zero, mul_zero]
  have eval : ∀ i, g i ≠ 0 → ∀ j, e i j = 0 ∨ e i j = 1 ∨ e i j = -1 := by
    intro i hi j
    simp only [he]
    split_ifs with h
    swap
    · exact Or.inl rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inr (Or.inl (by rw [h, div_self hi]))
    · exact Or.inr (Or.inr (by rw [h, neg_div, div_self hi]))
  -- one representative for each nonzero square
  set U : Finset K := T.erase 0 with hU
  have hrep : ∀ t ∈ U, ∃ i, g i ^ 2 = t := fun t ht => by
    obtain ⟨i, -, h⟩ := mem_image.1 (mem_of_mem_erase ht)
    exact ⟨i, h⟩
  choose r hr using hrep
  have gr : ∀ t (ht : t ∈ U), g (r t ht) ≠ 0 := fun t ht c => by
    have := hr t ht
    rw [c, zero_pow two_ne_zero] at this
    exact (mem_erase.1 ht).1 this.symm
  set s : Finset (ι → K) := U.attach.image fun t => e (r t.1 t.2) with hs
  refine ⟨s, fun x hx => ?_, fun x hx y hy hxy j => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    exact ⟨eV _ (gr _ t.2), eval _ (gr _ t.2)⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hx
    obtain ⟨t', -, rfl⟩ := mem_image.1 hy
    by_contra c
    rw [not_or] at c
    have h1 : g j ^ 2 = t.1 := by
      by_contra h
      exact c.1 (ite_eq_right (by rwa [hr]))
    have h2 : g j ^ 2 = t'.1 := by
      by_contra h
      exact c.2 (ite_eq_right (by rwa [hr]))
    exact hxy (by rw [Subtype.ext (h1.symm.trans h2)])
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact eV _ (gr _ t.2)
  · intro w hw
    have decomp : w = ∑ t ∈ U.attach, w (r t.1 t.2) • e (r t.1 t.2) := by
      funext j
      rw [Finset.sum_apply]
      by_cases hj : g j = 0
      · rw [gen0 j hj w hw]
        refine (sum_eq_zero fun t _ => ?_).symm
        have : ¬g j ^ 2 = g (r t.1 t.2) ^ 2 := fun c => by
          rw [hj, zero_pow two_ne_zero, hr] at c
          exact (mem_erase.1 t.2).1 c.symm
        rw [Pi.smul_apply, show e (r t.1 t.2) j = 0 from ite_eq_right this, smul_zero]
      have hjU : g j ^ 2 ∈ U :=
        mem_erase.2 ⟨pow_ne_zero 2 hj, mem_image.2 ⟨j, mem_univ _, rfl⟩⟩
      rw [sum_eq_single ⟨g j ^ 2, hjU⟩]
      · set i := r (g j ^ 2) hjU with hi
        have hsq : g j ^ 2 = g i ^ 2 := (hr _ hjU).symm
        have hgi : g i ≠ 0 := gr _ hjU
        rw [Pi.smul_apply, show e i j = g j / g i from ite_eq_left hsq, smul_eq_mul]
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
        · rw [genm j i h w hw, h, div_self hgi, mul_one]
        · rw [genp j i h w hw, h, neg_div, div_self hgi, mul_neg_one]
      · intro t _ ht
        have : ¬g j ^ 2 = g (r t.1 t.2) ^ 2 := fun c => by
          rw [hr] at c
          exact ht (Subtype.ext c.symm)
        rw [Pi.smul_apply, show e (r t.1 t.2) j = 0 from ite_eq_right this, smul_zero]
      · exact fun h => absurd (mem_attach _ _) h
    rw [decomp]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact mem_coe.2 (mem_image.2 ⟨t, mem_attach _ _, rfl⟩)

/-! ### Isotropic spaces -/

/-- The form `ω ((x, y), (x', y')) = x · y' - x' · y`. -/
def omegaForm (p q : (ι → K) × (ι → K)) : K := p.1 ⬝ᵥ q.2 - q.1 ⬝ᵥ p.2

/-- The twist `diag (Z, -Z)`. -/
def twist (Z : ι → K) (p : (ι → K) × (ι → K)) : (ι → K) × (ι → K) := (Z * p.1, -(Z * p.2))

/-- A space which is its own perpendicular for `omegaForm`. -/
def IsLagrangian (I : Submodule K ((ι → K) × (ι → K))) : Prop :=
  ∀ q, q ∈ I ↔ ∀ p ∈ I, omegaForm p q = 0

theorem twist_twist_twist (a b c : ι → K) (p : (ι → K) × (ι → K)) :
    twist a (twist b (twist c p)) = twist (a * b * c) p := by
  unfold twist
  refine Prod.ext ?_ ?_ <;> funext i <;> simp only [Pi.mul_apply, Pi.neg_apply] <;> ring

private theorem omegaForm_twist_self [CharZero K] (Z : ι → K) (p : (ι → K) × (ι → K)) :
    omegaForm (twist Z p) p = 2 * ∑ i, Z i * p.1 i * p.2 i := by
  unfold omegaForm twist dotProduct
  simp only [Pi.mul_apply, Pi.neg_apply, mul_neg, sum_neg_distrib, sub_neg_eq_add, two_mul]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- On a maximal isotropic space the quadratic `∑ Z x y` vanishes identically exactly when the
twist by `Z` preserves the space. -/
theorem quadratic_iff_preserves [CharZero K] {I : Submodule K ((ι → K) × (ι → K))}
    (hI : IsLagrangian I) (Z : ι → K) :
    (∀ p ∈ I, ∑ i, Z i * p.1 i * p.2 i = 0) ↔ ∀ p ∈ I, twist Z p ∈ I := by
  constructor
  · intro h q hq
    refine (hI _).2 fun p hp => ?_
    have h1 := h p hp
    have h2 := h q hq
    have h3 := h (p + q) (I.add_mem hp hq)
    have e : ∑ i, Z i * (p + q).1 i * (p + q).2 i = (∑ i, Z i * p.1 i * p.2 i)
        + (∑ i, Z i * q.1 i * q.2 i) + ∑ i, Z i * (p.1 i * q.2 i + q.1 i * p.2 i) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      ring
    rw [h1, h2, h3, zero_add, zero_add] at e
    have e' : omegaForm p (twist Z q) = -∑ i, Z i * (p.1 i * q.2 i + q.1 i * p.2 i) := by
      unfold omegaForm twist dotProduct
      rw [← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.mul_apply, Pi.neg_apply]
      ring
    rw [e', ← e, neg_zero]
  · intro h p hp
    have h1 := (hI p).1 hp _ (h p hp)
    rw [omegaForm_twist_self] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **The first insertion weights.**  The weights whose quadratic vanishes on a maximal
isotropic space are spanned by signed indicators with disjoint supports. -/
theorem exists_signed_basis_of_isLagrangian [CharZero K]
    {I : Submodule K ((ι → K) × (ι → K))} (hI : IsLagrangian I) (D : Submodule K (ι → K))
    (hD : ∀ Z, Z ∈ D ↔ ∀ p ∈ I, ∑ i, Z i * p.1 i * p.2 i = 0) :
    ∃ s : Finset (ι → K), (∀ e ∈ s, e ∈ D ∧ ∀ i, e i = 0 ∨ e i = 1 ∨ e i = -1) ∧
      (∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ∀ i, e i = 0 ∨ e' i = 0) ∧
      Submodule.span K (s : Set (ι → K)) = D := by
  refine exists_signed_basis D fun a ha b hb c hc => ?_
  have pres : ∀ Z ∈ D, ∀ p ∈ I, twist Z p ∈ I := fun Z hZ =>
    (quadratic_iff_preserves hI Z).1 ((hD Z).1 hZ)
  refine (hD _).2 ((quadratic_iff_preserves hI _).2 fun p hp => ?_)
  rw [← twist_twist_twist]
  exact pres a ha _ (pres b hb _ (pres c hc p hp))

/-- **The mixed insertion weights.**  The affine conditions `T I ⊆ I`, `T p₀ ∈ I`,
`ω (T p₀, p₀) = 0` are closed under triple products. -/
theorem affine_weights_mul_mem {I : Submodule K ((ι → K) × (ι → K))} (hI : IsLagrangian I)
    (p₀ : (ι → K) × (ι → K)) {a b c : ι → K}
    (ha : (∀ p ∈ I, twist a p ∈ I) ∧ twist a p₀ ∈ I)
    (hb : (∀ p ∈ I, twist b p ∈ I) ∧ twist b p₀ ∈ I)
    (hc : (∀ p ∈ I, twist c p ∈ I) ∧ twist c p₀ ∈ I) :
    (∀ p ∈ I, twist (a * b * c) p ∈ I) ∧ twist (a * b * c) p₀ ∈ I ∧
      omegaForm (twist (a * b * c) p₀) p₀ = 0 := by
  simp only [← twist_twist_twist]
  refine ⟨fun p hp => ha.1 _ (hb.1 _ (hc.1 p hp)), ha.1 _ (hb.1 _ hc.2), ?_⟩
  have h : omegaForm (twist a (twist b (twist c p₀))) p₀ =
      -omegaForm (twist b (twist c p₀)) (twist a p₀) := by
    unfold omegaForm twist dotProduct
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply, Pi.neg_apply]
    ring
  rw [h, (hI _).1 ha.2 _ (hb.1 _ hc.2), neg_zero]

/-! ### The output pairs of a symmetric board -/

section Board

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The inputs supported on `A ∪ S` whose outputs under `M` vanish on `A`. -/
def boardSpace (M : Matrix α α K) (A S : Finset α) : Submodule K (α → K) where
  carrier := {v | (∀ x, x ∉ A → x ∉ S → v x = 0) ∧ ∀ a ∈ A, (M *ᵥ v) a = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, fun a _ => by rw [mulVec_zero]; rfl⟩
  add_mem' := fun {v w} hv hw =>
    ⟨fun x h1 h2 => by rw [Pi.add_apply, hv.1 x h1 h2, hw.1 x h1 h2, add_zero],
      fun a ha => by rw [mulVec_add, Pi.add_apply, hv.2 a ha, hw.2 a ha, add_zero]⟩
  smul_mem' := fun r v hv =>
    ⟨fun x h1 h2 => by rw [Pi.smul_apply, hv.1 x h1 h2, smul_zero],
      fun a ha => by rw [mulVec_smul, Pi.smul_apply, hv.2 a ha, smul_zero]⟩

/-- The restriction `v ↦ (v_S, (M v)_S)`. -/
noncomputable def boardOutput (M : Matrix α α K) (S : Finset α) :
    (α → K) →ₗ[K] (S → K) × (S → K) :=
  (LinearMap.funLeft K K Subtype.val).prod
    (LinearMap.funLeft K K Subtype.val ∘ₗ M.mulVecLin)

/-- Vectors supported on `B` with vanishing outputs on `C` have dimension `|B|` minus the rank of
the block. -/
private theorem finrank_supported_kernel (M : Matrix α α K) (B C : Finset α)
    (V : Submodule K (α → K))
    (hV : ∀ v, v ∈ V ↔ (∀ x, x ∉ B → v x = 0) ∧ ∀ c ∈ C, (M *ᵥ v) c = 0) :
    Module.finrank K V +
      (M.submatrix (Subtype.val : C → α) (Subtype.val : B → α)).rank = B.card := by
  set N := M.submatrix (Subtype.val : C → α) (Subtype.val : B → α) with hN
  set ext : (B → K) →ₗ[K] (α → K) :=
    { toFun := fun y x => if h : x ∈ B then y ⟨x, h⟩ else 0
      map_add' := fun y z => by
        funext x
        simp only [Pi.add_apply]
        split_ifs
        exacts [rfl, (add_zero 0).symm]
      map_smul' := fun a y => by
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs
        exacts [rfl, (smul_zero a).symm] } with hext
  have ext_apply : ∀ y x, ext y x = if h : x ∈ B then y ⟨x, h⟩ else 0 := fun _ _ => rfl
  have hinj : Function.Injective ext := fun y z e => funext fun x => by
    have := congrFun e x
    rwa [ext_apply, ext_apply, dite_eq_left x.2, dite_eq_left x.2] at this
  have mul : ∀ (y : B → K) (c : C), (N *ᵥ y) c = (M *ᵥ ext y) c := by
    intro y c
    change ∑ b : B, M c b * y b = ∑ x, M c x * ext y x
    rw [← sum_subset (subset_univ B) fun x _ hx => by
        rw [ext_apply, dite_eq_right hx, mul_zero], ← sum_coe_sort B fun x => M c x * ext y x]
    exact sum_congr rfl fun b _ => by rw [ext_apply, dite_eq_left b.2]
  have hmap : V = (LinearMap.ker N.mulVecLin).map ext := by
    ext v
    rw [hV, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      have e : ext (fun b => v b) = v := funext fun x => by
        rw [ext_apply]
        split_ifs with hx
        exacts [rfl, (h1 x hx).symm]
      refine ⟨fun b => v b, LinearMap.mem_ker.2 (funext fun c => ?_), e⟩
      rw [mulVecLin_apply, mul, e]
      exact h2 c c.2
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun x hx => by rw [ext_apply, dite_eq_right hx], fun c hc => ?_⟩
      have := congrFun (LinearMap.mem_ker.1 hy) ⟨c, hc⟩
      rwa [mulVecLin_apply, mul] at this
  have h := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h
  rw [hmap, ← (Submodule.equivMapOfInjective ext hinj _).finrank_eq]
  unfold Matrix.rank
  omega

private theorem finrank_boardPairs (M : Matrix α α K) (hM : Mᵀ = M) (A S : Finset α)
    (hAS : Disjoint A S) :
    Module.finrank K ((boardSpace M A S).map (boardOutput M S)) = S.card := by
  set V := boardSpace M A S with hV
  set f := (boardOutput M S) ∘ₗ V.subtype with hf
  have hrange : LinearMap.range f = V.map (boardOutput M S) := by
    rw [hf, LinearMap.range_comp, Submodule.range_subtype]
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have dimV := finrank_supported_kernel M (A ∪ S) A V (fun v => by
    refine and_congr_left' ⟨fun h x hx => ?_, fun h x h1 h2 => h x ?_⟩
    · rw [mem_union, not_or] at hx
      exact h x hx.1 hx.2
    · rw [mem_union, not_or]
      exact ⟨h1, h2⟩)
  set W : Submodule K (α → K) := (LinearMap.ker f).map V.subtype with hW
  have dimW := finrank_supported_kernel M A (A ∪ S) W (fun v => by
    rw [hW, Submodule.mem_map]
    constructor
    · rintro ⟨⟨u, hu⟩, hk, rfl⟩
      have h0 := LinearMap.mem_ker.1 hk
      have h2 : boardOutput M S u = 0 := h0
      have hS1 : ∀ x ∈ S, u x = 0 := fun x hx => congrFun (congrArg Prod.fst h2) ⟨x, hx⟩
      have hS2 : ∀ x ∈ S, (M *ᵥ u) x = 0 := fun x hx => congrFun (congrArg Prod.snd h2) ⟨x, hx⟩
      refine ⟨fun x hx => ?_, fun c hc => ?_⟩
      · change u x = 0
        by_cases hxS : x ∈ S
        exacts [hS1 x hxS, hu.1 x hx hxS]
      · rcases mem_union.1 hc with hc | hc
        exacts [hu.2 c hc, hS2 c hc]
    · rintro ⟨h2, h3⟩
      have hu : v ∈ V := ⟨fun x hx _ => h2 x hx, fun a ha => h3 a (mem_union_left _ ha)⟩
      refine ⟨⟨v, hu⟩, LinearMap.mem_ker.2 (Prod.ext (funext fun x => ?_) (funext fun x => ?_)),
        rfl⟩
      · exact h2 x (disjoint_right.1 hAS x.2)
      · exact h3 x (mem_union_right _ x.2))
  have hWk : Module.finrank K W = Module.finrank K (LinearMap.ker f) :=
    Submodule.finrank_map_subtype_eq _ _
  have htr : (M.submatrix (Subtype.val : (A ∪ S : Finset α) → α) (Subtype.val : A → α)).rank =
      (M.submatrix (Subtype.val : A → α) (Subtype.val : (A ∪ S : Finset α) → α)).rank := by
    rw [← rank_transpose, transpose_submatrix, hM]
  have hcard := card_union_of_disjoint hAS
  rw [hrange] at h1
  omega

/-- **The maximal isotropic space of a symmetric board.**  The pairs `(v_S, (M v)_S)` over the
board space form their own perpendicular. -/
theorem isLagrangian_boardPairs (M : Matrix α α K) (hM : Mᵀ = M) (A S : Finset α)
    (hAS : Disjoint A S) : IsLagrangian ((boardSpace M A S).map (boardOutput M S)) := by
  set I := (boardSpace M A S).map (boardOutput M S) with hI
  -- isotropy
  have iso : ∀ p ∈ I, ∀ q ∈ I, omegaForm p q = 0 := by
    rintro p ⟨v, hv, rfl⟩ q ⟨w, hw, rfl⟩
    have restr : ∀ (a b : α → K), a ∈ boardSpace M A S → b ∈ boardSpace M A S →
        (fun s : S => a s) ⬝ᵥ (fun s : S => (M *ᵥ b) s) = a ⬝ᵥ (M *ᵥ b) := by
      intro a b ha hb
      change ∑ s : S, a s * (M *ᵥ b) s = ∑ x, a x * (M *ᵥ b) x
      rw [sum_coe_sort S fun x => a x * (M *ᵥ b) x]
      refine sum_subset (subset_univ S) fun x _ hx => ?_
      by_cases hxA : x ∈ A
      · rw [hb.2 x hxA, mul_zero]
      · rw [ha.1 x hxA hx, zero_mul]
    change (fun s : S => v s) ⬝ᵥ (fun s : S => (M *ᵥ w) s)
      - (fun s : S => w s) ⬝ᵥ (fun s : S => (M *ᵥ v) s) = 0
    rw [restr v w hv hw, restr w v hw hv, sub_eq_zero, dotProduct_mulVec, ← mulVec_transpose, hM,
      dotProduct_comm]
  intro q
  refine ⟨fun hq p hp => iso p hp q hq, fun hq => ?_⟩
  -- the perpendicular has dimension at most half
  have hdim : Module.finrank K I = S.card := finrank_boardPairs M hM A S hAS
  set J : Submodule K ((S → K) × (S → K)) := I ⊔ Submodule.span K {q} with hJ
  set Φ : ((S → K) × (S → K)) →ₗ[K] Module.Dual K J :=
    { toFun := fun w =>
        { toFun := fun z => omegaForm (z : (S → K) × (S → K)) w
          map_add' := fun x y => by
            simp only [omegaForm, Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_dotProduct,
              dotProduct_add]
            ring
          map_smul' := fun a x => by
            simp only [omegaForm, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun x y => by
        ext z
        change omegaForm (z : (S → K) × (S → K)) (x + y) = omegaForm _ x + omegaForm _ y
        simp only [omegaForm, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add]
        ring
      map_smul' := fun a x => by
        ext z
        change omegaForm (z : (S → K) × (S → K)) (a • x) = a * omegaForm _ x
        simp only [omegaForm, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring } with hΦ
  have selfq : omegaForm q q = 0 := sub_self _
  have flip : ∀ a b : (S → K) × (S → K), omegaForm a b = -omegaForm b a := fun a b => by
    simp only [omegaForm, neg_sub]
  -- `J` is isotropic, hence killed by `Φ` on itself
  have hker : J ≤ LinearMap.ker Φ := by
    intro w hw
    refine LinearMap.mem_ker.2 (LinearMap.ext fun z => ?_)
    change omegaForm (z : (S → K) × (S → K)) w = 0
    obtain ⟨p, hp, a, ha, hpa⟩ := Submodule.mem_sup.1 z.2
    obtain ⟨p', hp', b, hb, hpb⟩ := Submodule.mem_sup.1 hw
    obtain ⟨α', rfl⟩ := Submodule.mem_span_singleton.1 ha
    obtain ⟨β', rfl⟩ := Submodule.mem_span_singleton.1 hb
    rw [← hpa, ← hpb]
    have e : omegaForm (p + α' • q) (p' + β' • q) = omegaForm p p' + β' * omegaForm p q
        + α' * omegaForm q p' + α' * β' * omegaForm q q := by
      simp only [omegaForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [e, iso p hp p' hp', hq p hp, flip q p', hq p' hp', selfq]
    ring
  -- `Φ` is surjective, so its kernel has the complementary dimension
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend ψ
    refine ⟨(fun i => -ψ' (0, Pi.single i 1), fun i => ψ' (Pi.single i 1, 0)), ?_⟩
    ext z
    change omegaForm (z : (S → K) × (S → K))
      (fun i => -ψ' (0, Pi.single i 1), fun i => ψ' (Pi.single i 1, 0)) = ψ z
    have hz : ψ z = ψ' z := (LinearMap.congr_fun hψ' z).symm
    have expand : ∀ a b : S → K, ψ' (a, b) =
        (∑ i, a i * ψ' (Pi.single i 1, 0)) + ∑ i, b i * ψ' (0, Pi.single i 1) := by
      intro a b
      have h1 : (a, b) = LinearMap.inl K (S → K) (S → K) a + LinearMap.inr K (S → K) (S → K) b := by
        simp
      have h2 : ∀ (L : (S → K) →ₗ[K] K) (c : S → K), L c = ∑ i, c i * L (Pi.single i 1) := by
        intro L c
        conv_lhs => rw [pi_eq_sum_univ' c]
        simp [map_sum, map_smul]
      rw [h1, map_add]
      exact congrArg₂ (· + ·) (h2 (ψ' ∘ₗ LinearMap.inl K _ _) a)
        (h2 (ψ' ∘ₗ LinearMap.inr K _ _) b)
    rw [hz, show (z : (S → K) × (S → K)) = ((z : (S → K) × (S → K)).1,
      (z : (S → K) × (S → K)).2) from rfl, expand]
    unfold omegaForm dotProduct
    simp only [neg_mul, sum_neg_distrib, sub_neg_eq_add]
    refine congrArg₂ (fun a b : K => a + b) rfl (sum_congr rfl fun i _ => mul_comm _ _)
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Subspace.dual_finrank_eq,
    Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 := Submodule.finrank_mono hker
  have hle : I ≤ J := le_sup_left
  have h3 := Submodule.finrank_mono hle
  have e : I = J := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [e]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)

end Board

end SkewExistenceAyb
