/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import SkewExistenceAyb.Components.Ribbons
import SkewExistenceAyb.Components.ComponentClasses

/-!
# Sign invariance

`cor:sign-criteria`: a skew diagram `F` has `s_F = s_{F'}`, `F'` the transpose, exactly when the
multiplicities of each component class and of its transposed class agree, when the exact descent
counts are invariant under complementation, or when `S^F` is isomorphic to its twist by the sign
character.  Also the remarks following it: the parity of the number of standard tableaux, the
descent probabilities, and the odd and even characteristic statements.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv MvPolynomial
open scoped MonoidAlgebra

variable {K : Type*} [Field K] {n : ℕ} {D F : Diagram}

/-! ### Components -/

theorem componentFunctions_transpose (F : Diagram) :
    componentFunctions (SkewGluing.transpose F) = (componentFunctions F).map schurInvolution := by
  unfold componentFunctions
  rw [edgeComponents_transpose, image_val_of_injOn transpose_injective.injOn, Multiset.map_map,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun C _ => cellSchur_transpose C

/-- **`cor:sign-criteria`(i)**: `s_F = s_{F'}` if and only if every connected class occurs as
often as its transposed class. -/
theorem cellSchur_transpose_eq_iff_count (hF : IsSkew F) :
    cellSchur F = cellSchur (SkewGluing.transpose F)
      ↔ ∀ f, (componentFunctions F).count f
          = (componentFunctions F).count (schurInvolution f) := by
  classical
  have inv := schurInvolution_involutive
  have key : ∀ f, ((componentFunctions F).map schurInvolution).count f
      = (componentFunctions F).count (schurInvolution f) := fun f => by
    conv_lhs => rw [← inv f]
    exact Multiset.count_map_eq_count' _ _ inv.injective _
  rw [cellSchur_eq_iff_components hF (isSkew_transpose hF)]
  change componentFunctions F = componentFunctions (SkewGluing.transpose F) ↔ _
  rw [componentFunctions_transpose, Multiset.ext]
  exact forall_congr' fun f => by rw [key]

/-! ### Descent sets -/

/-- The cells of the transpose. -/
noncomputable def transposeCells (F : Diagram) : F ≃ SkewGluing.transpose F :=
  Equiv.ofBijective (fun x => ⟨x.1.swap, mem_image_of_mem _ x.2⟩)
    ⟨fun _ _ h => Subtype.ext (Prod.swap_injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, e⟩ := mem_image.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩

theorem card_transpose' (F : Diagram) : (SkewGluing.transpose F).card = F.card :=
  card_image_of_injective _ Prod.swap_injective

/-- Transposing a standard filling. -/
noncomputable def transposeSYT (F : Diagram) : SYT F ≃ SYT (SkewGluing.transpose F) := by
  set e := transposeCells F with he
  have mono : ∀ (A B : Diagram) (f : A ≃ B), (∀ x, (f x).1 = x.1.swap) →
      ∀ T : A → ℕ, Function.Injective T → IsSemistandard A T →
        IsSemistandard B (T ∘ f.symm) := by
    intro A B f hf T hT h a b h1 h2
    obtain ⟨x, rfl⟩ := f.surjective a
    obtain ⟨y, rfl⟩ := f.surjective b
    rw [hf, hf] at h1 h2
    simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2
    simp only [Function.comp_apply, symm_apply_apply]
    refine ⟨(h x y h2 h1).1, fun hc hr => lt_of_le_of_ne (h x y h2 h1).1 fun eq => ?_⟩
    rw [hT eq] at hr
    exact lt_irrefl _ hr
  have cast : Fin F.card ≃ Fin (SkewGluing.transpose F).card := finCongr (card_transpose' F).symm
  refine
    { toFun := fun T => ⟨finCongr (card_transpose' F).symm ∘ T.1 ∘ e.symm, ?_, ?_⟩
      invFun := fun T => ⟨finCongr (card_transpose' F) ∘ T.1 ∘ e, ?_, ?_⟩
      left_inv := fun T => Subtype.ext (funext fun x => Fin.ext (by simp))
      right_inv := fun T => Subtype.ext (funext fun x => Fin.ext (by simp)) }
  · exact mono F _ e (fun _ => rfl) (fun x => (T.1 x : ℕ))
      (Fin.val_injective.comp T.2.2) T.2.1
  · exact (finCongr _).injective.comp (T.2.2.comp e.symm.injective)
  · have := mono _ F e.symm (fun y => by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [symm_apply_apply]
      exact (Prod.swap_swap _).symm) (fun x => (T.1 x : ℕ))
      (Fin.val_injective.comp T.2.2) T.2.1
    exact this
  · exact (finCongr _).injective.comp (T.2.2.comp e.injective)

theorem desSet_transposeSYT (hF : IsSkew F) (T : SYT F) :
    desSet (transposeSYT F T).1 = Ico 1 F.card \ desSet T.1 := by
  set e := transposeCells F with he
  have val : ∀ x, ((transposeSYT F T).1 (e x) : ℕ) = (T.1 x : ℕ) := fun x => by
    change (T.1 (e.symm (e x)) : ℕ) = _
    rw [symm_apply_apply]
  have hbij : Function.Bijective T.1 :=
    (Fintype.bijective_iff_injective_and_card T.1).2
      ⟨T.2.2, by rw [Fintype.card_coe, Fintype.card_fin]⟩
  -- consecutive labels move to a lower row or a later column, and not both
  have xor : ∀ x y : F, (T.1 x : ℕ) + 1 = T.1 y → (x.1.1 < y.1.1 ↔ ¬ x.1.2 < y.1.2) := by
    intro x y hxy
    constructor
    · intro h1 h2
      have hz : (x.1.1, y.1.2) ∈ F :=
        hF x.1 x.2 y.1 y.2 h1.le h2.le x.1.1 (mem_Icc.2 ⟨le_rfl, h1.le⟩) y.1.2
          (mem_Icc.2 ⟨h2.le, le_rfl⟩)
      have a := Fin.lt_def.1 (SYT.lt_of_le T.2.1 T.2.2 (x := x) (y := ⟨_, hz⟩) le_rfl h2.le
        (fun h => by
          have := congrArg (fun z : F => z.1.2) h
          exact h2.ne this))
      have b := Fin.lt_def.1 (SYT.lt_of_le T.2.1 T.2.2 (x := ⟨_, hz⟩) (y := y) h1.le le_rfl
        (fun h => by
          have := congrArg (fun z : F => z.1.1) h
          exact h1.ne this))
      omega
    · intro h2
      by_contra h1
      have hne : y ≠ x := by
        rintro rfl
        omega
      have := Fin.lt_def.1 (SYT.lt_of_le T.2.1 T.2.2 (not_lt.1 h1) (not_lt.1 h2) hne)
      omega
  ext i
  rw [mem_sdiff]
  unfold desSet
  simp only [mem_filter, mem_Ico]
  rw [show (1 ≤ i ∧ i < (SkewGluing.transpose F).card) = (1 ≤ i ∧ i < F.card) by
    rw [card_transpose']]
  refine and_congr_right fun hI => ?_
  obtain ⟨x, hx⟩ := hbij.2 ⟨i - 1, by omega⟩
  obtain ⟨y, hy⟩ := hbij.2 ⟨i, hI.2⟩
  have vx : (T.1 x : ℕ) + 1 = i := by rw [hx]; simp; omega
  have vy : (T.1 y : ℕ) = i := by rw [hy]
  have ux : ∀ x' : F, (T.1 x' : ℕ) + 1 = i → x' = x := fun x' h =>
    T.2.2 (Fin.ext (by omega))
  have uy : ∀ y' : F, (T.1 y' : ℕ) = i → y' = y := fun y' h => T.2.2 (Fin.ext (by omega))
  have lhs : (∃ a b : SkewGluing.transpose F, ((transposeSYT F T).1 a : ℕ) + 1 = i ∧
      ((transposeSYT F T).1 b : ℕ) = i ∧ a.1.1 < b.1.1) ↔ x.1.2 < y.1.2 := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      obtain ⟨a', rfl⟩ := e.surjective a
      obtain ⟨b', rfl⟩ := e.surjective b
      rw [val] at ha hb
      rw [ux a' ha, uy b' hb] at h
      exact h
    · exact fun h => ⟨e x, e y, by rw [val]; exact vx, by rw [val]; exact vy, h⟩
  have rhs : (∃ a b : F, (T.1 a : ℕ) + 1 = i ∧ (T.1 b : ℕ) = i ∧ a.1.1 < b.1.1)
      ↔ x.1.1 < y.1.1 := by
    constructor
    · rintro ⟨a, b, ha, hb, h⟩
      rwa [ux a ha, uy b hb] at h
    · exact fun h => ⟨x, y, vx, vy, h⟩
  rw [lhs, and_iff_right hI, rhs, xor x y (by omega), not_not]

theorem descentCount_transpose (hF : IsSkew F) {S : Finset ℕ} (hS : S ⊆ Ico 1 F.card) :
    descentCount (SkewGluing.transpose F) S = descentCount F (Ico 1 F.card \ S) := by
  refine (Nat.card_congr (Equiv.subtypeEquiv (transposeSYT F) fun T => ?_)).symm
  rw [desSet_transposeSYT hF]
  constructor
  · intro h
    rw [h, Finset.sdiff_sdiff_eq_self hS]
  · intro h
    rw [← h, Finset.sdiff_sdiff_eq_self (desSet_subset _)]

/-- **`cor:sign-criteria`(ii)**: `s_F = s_{F'}` if and only if `d_F(S) = d_F(S^c)`. -/
theorem cellSchur_transpose_eq_iff_descentCount (hF : IsSkew F) :
    cellSchur F = cellSchur (SkewGluing.transpose F)
      ↔ ∀ S ⊆ Ico 1 F.card, descentCount F S = descentCount F (Ico 1 F.card \ S) := by
  rw [cellSchur_eq_iff_descentCount hF (isSkew_transpose hF) (card_transpose' F).symm]
  constructor
  · intro h S hS
    rw [h S, descentCount_transpose hF hS]
  · intro h S
    by_cases hS : S ⊆ Ico 1 F.card
    · rw [descentCount_transpose hF hS, h S hS]
    · rw [descentCount_eq_zero hS, descentCount_eq_zero (by rwa [card_transpose'])]

/-! ### The sign twist of a module -/

/-- The sign of a permutation in `K`. -/
def permSign (K : Type*) [Field K] (g : Perm (Fin n)) : K := ((Perm.sign g : ℤ) : K)

theorem permSign_mul (g h : Perm (Fin n)) : permSign K (g * h) = permSign K g * permSign K h := by
  simp [permSign]

theorem permSign_one : permSign K (1 : Perm (Fin n)) = 1 := by simp [permSign]

theorem permSign_mul_self (g : Perm (Fin n)) : permSign K g * permSign K g = 1 := by
  rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [permSign, h]

/-- The automorphism of the group algebra multiplying each group element by its sign. -/
noncomputable def signAut (K : Type*) [Field K] (n : ℕ) :
    K[Perm (Fin n)] →ₐ[K] K[Perm (Fin n)] :=
  MonoidAlgebra.lift K K[Perm (Fin n)] (Perm (Fin n))
    { toFun := fun g => permSign K g • MonoidAlgebra.of K (Perm (Fin n)) g
      map_one' := by rw [permSign_one, one_smul, map_one]
      map_mul' := fun g h => by
        rw [permSign_mul, map_mul, smul_mul_smul_comm] }

theorem signAut_of (g : Perm (Fin n)) :
    signAut K n (MonoidAlgebra.of K (Perm (Fin n)) g)
      = permSign K g • MonoidAlgebra.of K (Perm (Fin n)) g :=
  MonoidAlgebra.lift_of _ _

theorem signAut_signAut (r : K[Perm (Fin n)]) : signAut K n (signAut K n r) = r := by
  induction r using MonoidAlgebra.induction_on with
  | of g => rw [signAut_of, map_smul, signAut_of, smul_smul, permSign_mul_self, one_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul c a ha => rw [map_smul, map_smul, ha]

/-- The module `M ⊗ sgn`. -/
def Twist (K : Type*) [Field K] (n : ℕ) (M : Type*) : Type _ := M

section Twist

variable (M : Type*) [AddCommGroup M] [Module K M] [Module K[Perm (Fin n)] M]
  [IsScalarTower K K[Perm (Fin n)] M]

instance : AddCommGroup (Twist K n M) := inferInstanceAs (AddCommGroup M)

instance : Module K (Twist K n M) := inferInstanceAs (Module K M)

noncomputable instance : Module K[Perm (Fin n)] (Twist K n M) :=
  Module.compHom M (signAut K n).toRingHom

/-- The identity of the underlying vector space. -/
def untwist : Twist K n M ≃ₗ[K] M where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem untwist_smul (r : K[Perm (Fin n)]) (x : Twist K n M) :
    untwist M (r • x) = signAut K n r • untwist M x := rfl

theorem untwist_symm_smul (r : K[Perm (Fin n)]) (x : M) :
    (untwist (K := K) (n := n) M).symm (signAut K n r • x) = r • (untwist M).symm x := rfl

instance : IsScalarTower K K[Perm (Fin n)] (Twist K n M) :=
  ⟨fun c r x => (untwist M).injective (by
    rw [untwist_smul, map_smul (untwist M), untwist_smul, map_smul, smul_assoc])⟩

instance [FiniteDimensional K M] : FiniteDimensional K (Twist K n M) :=
  inferInstanceAs (FiniteDimensional K M)

end Twist

/-- Twisting is functorial. -/
noncomputable def twistCongr {M N : Type*} [AddCommGroup M] [Module K M]
    [Module K[Perm (Fin n)] M] [IsScalarTower K K[Perm (Fin n)] M] [AddCommGroup N] [Module K N]
    [Module K[Perm (Fin n)] N] [IsScalarTower K K[Perm (Fin n)] N]
    (f : M ≃ₗ[K[Perm (Fin n)]] N) : Twist K n M ≃ₗ[K[Perm (Fin n)]] Twist K n N where
  toFun x := (untwist N).symm (f (untwist M x))
  invFun y := (untwist M).symm (f.symm (untwist N y))
  map_add' x y := by simp
  map_smul' r x := by
    change (untwist N).symm (f (signAut K n r • untwist M x)) = _
    rw [f.map_smul, untwist_symm_smul]
    rfl
  left_inv x := by simp
  right_inv y := by simp

theorem isSimpleModule_twist (M : Type*) [AddCommGroup M] [Module K M] [Module K[Perm (Fin n)] M]
    [IsScalarTower K K[Perm (Fin n)] M] [IsSimpleModule K[Perm (Fin n)] M] :
    IsSimpleModule K[Perm (Fin n)] (Twist K n M) := by
  have := IsSimpleModule.nontrivial K[Perm (Fin n)] M
  have : Nontrivial (Twist K n M) := inferInstanceAs (Nontrivial M)
  have : Nontrivial (Submodule K[Perm (Fin n)] (Twist K n M)) :=
    (Submodule.nontrivial_iff _).2 ‹_›
  refine { eq_bot_or_eq_top := fun N => ?_ }
  let N' : Submodule K[Perm (Fin n)] M :=
    { carrier := {x | (untwist (K := K) (n := n) M).symm x ∈ N}
      add_mem' := fun ha hb => N.add_mem ha hb
      zero_mem' := N.zero_mem
      smul_mem' := fun r x hx => by
        have h := N.smul_mem (signAut K n r) hx
        have e := untwist_symm_smul (K := K) (n := n) M (signAut K n r) x
        rw [signAut_signAut] at e
        change (untwist M).symm (r • x) ∈ N
        rw [e]
        exact h }
  rcases IsSimpleOrder.eq_bot_or_eq_top N' with h | h
  · refine .inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have : untwist M x ∈ N' := hx
    rw [h, Submodule.mem_bot] at this
    exact (untwist M).injective (this.trans (map_zero _).symm)
  · refine .inr (eq_top_iff.2 fun x _ => ?_)
    have : untwist M x ∈ N' := h ▸ Submodule.mem_top
    exact this

/-! ### Straight modules -/

/-- `S^{ν'}_K ≃ S^ν_K ⊗ sgn` for a straight shape `ν`. -/
theorem transpose_straight_equiv (hK : (n.factorial : K) ≠ 0) {ν μ : n.Partition}
    (hμ : cellSchur (SkewGluing.transpose (straight ν)) = cellSchur (straight μ)) :
    Nonempty (SpechtMod K (SkewGluing.transpose (straight ν)) n ≃ₗ[K[Perm (Fin n)]]
      Twist K n (SpechtMod K (straight ν) n)) := by
  classical
  set D := straight ν with hD
  set D' := SkewGluing.transpose D with hD'
  have hDs : IsSkew D := isSkew_straight ν
  have hD's : IsSkew D' := isSkew_transpose hDs
  have hn : D.card = n := card_straight ν
  have hn' : D'.card = n := (card_transpose' D).trans hn
  set cells := transposeCells D with hcells
  set T0 : D ≃ Fin n := D.equivFinOfCardEq hn with hT0
  set T0' : D' ≃ Fin n := cells.symm.trans T0 with hT0'
  set t0 := tabloid T0' with ht0
  set E0 := polytabloid K T0 with hE0
  -- the map on the column tabloids of `D`
  set Φ : ((Fin n → ℤ) →₀ K) →ₗ[K] ((Fin n → ℤ) →₀ K) := Finsupp.linearCombination K fun t =>
    if h : ∃ g : Perm (Fin n), t0 ∘ ⇑g.symm = t
      then permSign K h.choose • tabloidRep K n h.choose E0 else 0 with hΦ
  have stab : ∀ g : Perm (Fin n), t0 ∘ ⇑g.symm = t0 →
      tabloidRep K n g E0 = permSign K g • E0 := by
    intro g hg
    set τ : Perm D := (T0.trans g).trans T0.symm with hτ
    have hτc : τ ∈ colGroup D := by
      intro x
      have h := congrFun hg (g (T0 x))
      simp only [Function.comp_apply, symm_apply_apply] at h
      simp [ht0, tabloid, hT0', hcells, transposeCells] at h
      first
        | exact h
        | exact h.symm
    have e1 : labelPerm T0 τ = g := by
      ext l
      simp [labelPerm, hτ]
    have e2 : sgn K τ = permSign K g := by
      have : τ = T0.symm.permCongr g := Equiv.ext fun x => rfl
      rw [sgn, permSign, this, Perm.sign_permCongr]
    rw [← e1, hE0, tabloidRep_labelPerm_polytabloid T0 hτc, e1, e2]
  have Φsingle : ∀ g : Perm (Fin n), Φ (Finsupp.single (t0 ∘ ⇑g.symm) 1)
      = permSign K g • tabloidRep K n g E0 := by
    intro g
    have h : ∃ g' : Perm (Fin n), t0 ∘ ⇑g'.symm = t0 ∘ ⇑g.symm := ⟨g, rfl⟩
    rw [hΦ, Finsupp.linearCombination_single, one_smul, dite_eq_left h]
    set g' := h.choose with hg'
    have hk : t0 ∘ ⇑(g'⁻¹ * g).symm = t0 := by
      funext l
      have := congrFun h.choose_spec (g' l)
      simp only [Function.comp_apply] at this
      change t0 (g.symm (g' l)) = t0 l
      rw [symm_apply_apply] at this
      first
        | exact this
        | exact this.symm
    have split : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
    conv_rhs => rw [split]
    rw [map_mul, Module.End.mul_apply, stab _ hk, map_smul, smul_smul, permSign_mul, mul_assoc,
      permSign_mul_self, mul_one]
  have Φequiv : ∀ (g h : Perm (Fin n)),
      Φ (tabloidRep K n g (Finsupp.single (t0 ∘ ⇑h.symm) 1))
        = permSign K g • tabloidRep K n g (Φ (Finsupp.single (t0 ∘ ⇑h.symm) 1)) := by
    intro g h
    rw [tabloidRep_single, show (t0 ∘ ⇑h.symm) ∘ ⇑g.symm = t0 ∘ ⇑(g * h).symm from rfl,
      Φsingle, Φsingle, map_smul, smul_smul, permSign_mul, map_mul, Module.End.mul_apply]
  -- its image lies in the Specht module
  have Φmem : ∀ v, v ∈ Finsupp.supported K K (Set.range fun g : Perm (Fin n) => t0 ∘ ⇑g.symm) →
      Φ v ∈ spechtModule K D n := by
    intro v hv
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := hx
      rw [Φsingle]
      exact Submodule.smul_mem _ _
        (spechtModule_invariant K D n g _ (polytabloid_mem K D n T0))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have numbering : ∀ T : D' ≃ Fin n, tabloid T = t0 ∘ ⇑(T0'.symm.trans T).symm := by
    intro T
    funext l
    simp [ht0, tabloid]
  have supp : ∀ v ∈ spechtModule K D' n,
      v ∈ Finsupp.supported K K (Set.range fun g : Perm (Fin n) => t0 ∘ ⇑g.symm) := by
    intro v hv
    refine (Submodule.span_le.2 ?_ : spechtModule K D' n ≤ _) hv
    rintro _ ⟨T, rfl⟩
    refine sum_mem fun σ _ => Submodule.smul_mem _ _ (Finsupp.single_mem_supported K _ ?_)
    exact ⟨_, (numbering _).symm⟩
  have agree : ∀ (g : Perm (Fin n)) v, v ∈ spechtModule K D' n →
      Φ (tabloidRep K n g v) = permSign K g • tabloidRep K n g (Φ v) := by
    intro g v hv
    have h := supp v hv
    clear hv
    rw [Finsupp.supported_eq_span_single] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := hx
      exact Φequiv g h
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]
      rw [hx, hy, smul_add]
    | smul c x _ hx =>
      simp only [map_smul]
      rw [hx, smul_comm]
  -- the equivariant map
  set e' := spechtEquiv K D' n with he'
  set e := spechtEquiv K D n with he
  set φ0 : SpechtMod K D' n →ₗ[K] spechtModule K D n :=
    (Φ ∘ₗ (spechtModule K D' n).subtype ∘ₗ e'.toLinearMap).codRestrict _
      (fun x => Φmem _ (supp _ (e' x).2)) with hφ0
  set φ1 : SpechtMod K D' n →ₗ[K] Twist K n (SpechtMod K D n) :=
    (untwist (SpechtMod K D n)).symm.toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ φ0 with hφ1
  have equiv : ∀ (g : Perm (Fin n)) (x : SpechtMod K D' n),
      φ1 (MonoidAlgebra.of K (Perm (Fin n)) g • x)
        = MonoidAlgebra.of K (Perm (Fin n)) g • φ1 x := by
    intro g x
    refine (untwist (SpechtMod K D n)).injective (e.injective (Subtype.ext ?_))
    rw [untwist_smul, signAut_of, smul_assoc, map_smul e, he, asModuleEquiv_of_smul]
    change Φ ((e' (MonoidAlgebra.of K (Perm (Fin n)) g • x)).1)
      = permSign K g • tabloidRep K n g (Φ (e' x).1)
    rw [he', asModuleEquiv_of_smul]
    exact agree g _ (spechtEquiv K D' n x).2
  set φ : SpechtMod K D' n →ₗ[K[Perm (Fin n)]] Twist K n (SpechtMod K D n) :=
    MonoidAlgebra.equivariantOfLinearOfComm φ1 equiv with hφ
  -- it does not vanish
  have nz : φ ≠ 0 := by
    intro h0
    set x0 : SpechtMod K D' n := e'.symm ⟨_, polytabloid_mem K D' n T0'⟩ with hx0
    have h1 : Φ (polytabloid K T0') = 0 := by
      have h2 : φ1 x0 = 0 := LinearMap.congr_fun h0 x0
      have h3 := congrArg (fun y => (e (untwist (SpechtMod K D n) y)).1) h2
      simp only [map_zero, ZeroMemClass.coe_zero] at h3
      change Φ ((e' x0).1) = 0 at h3
      rwa [hx0, LinearEquiv.apply_symm_apply] at h3
    -- the coefficient of the base tabloid is the order of a row group
    have term : ∀ ρ : colGroup D', (sgn K ρ.1 • Φ (Finsupp.single
        (tabloid (ρ.1.symm.trans T0')) 1)) (tabloid T0) = 1 := by
      intro ρ
      set g := T0'.symm.trans (ρ.1.symm.trans T0') with hg
      have e1 : tabloid (ρ.1.symm.trans T0') = t0 ∘ ⇑g.symm := numbering _
      set ρ0 : Perm D := (cells.trans ρ.1).trans cells.symm with hρ0
      have hrow : ∀ x : D, (ρ0 x).1.1 = x.1.1 := by
        intro x
        have inv : ∀ y : D', (cells.symm y).1.1 = y.1.2 := fun y => by
          have : (cells (cells.symm y)).1 = y.1 := by rw [apply_symm_apply]
          exact congrArg Prod.snd this
        exact (inv _).trans (ρ.2 (cells x))
      have e2 : T0.trans g = ρ0.symm.trans T0 := by
        ext x
        simp [hg, hρ0, hT0']
      have e3 : permSign K g = sgn K ρ.1 := by
        have : g = T0'.permCongr ρ.1⁻¹ := by
          ext l
          rfl
        rw [permSign, sgn, this, Perm.sign_permCongr, Perm.sign_inv]
      rw [e1, Φsingle, hE0, tabloidRep_polytabloid, e2, e3, smul_smul]
      have s : sgn K ρ.1 * sgn K ρ.1 = 1 := sgn_mul_self ρ.1
      rw [s, one_smul, polytabloid, Finsupp.finsetSum_apply,
        sum_eq_single (1 : colGroup D)]
      · have : tabloid ((1 : colGroup D).1.symm.trans (ρ0.symm.trans T0)) = tabloid T0 := by
          funext l
          change (ρ0 (T0.symm l)).1.1 = (T0.symm l).1.1
          exact hrow _
        rw [this, Finsupp.smul_apply, Finsupp.single_eq_same]
        simp [sgn]
      · intro σ _ hσ
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro h
        refine hσ (Subtype.ext (Equiv.ext fun x => ?_))
        have h' := congrFun h (T0 (ρ0.symm (σ.1.symm x)))
        have r : (tabloid (σ.1.symm.trans (ρ0.symm.trans T0))) (T0 (ρ0.symm (σ.1.symm x)))
            = x.1.1 := by
          change (σ.1 (ρ0 (T0.symm (T0 (ρ0.symm (σ.1.symm x)))))).1.1 = x.1.1
          simp
        have l : tabloid T0 (T0 (ρ0.symm (σ.1.symm x))) = (σ.1.symm x).1.1 := by
          change (T0.symm (T0 (ρ0.symm (σ.1.symm x)))).1.1 = _
          rw [symm_apply_apply]
          have := hrow (ρ0.symm (σ.1.symm x))
          rwa [apply_symm_apply, eq_comm] at this
        rw [l, r] at h'
        have hc := σ.2 (σ.1.symm x)
        rw [apply_symm_apply] at hc
        have : σ.1.symm x = x := Subtype.ext (Prod.ext h' hc.symm)
        change σ.1 x = x
        conv_lhs => rw [← this]
        rw [apply_symm_apply]
      · exact fun h => absurd (mem_univ _) h
    have h4 := congrArg (fun v => v (tabloid T0)) h1
    simp only [polytabloid, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.zero_apply] at h4
    rw [sum_congr rfl fun ρ _ => term ρ, sum_const, card_univ, nsmul_eq_mul, mul_one] at h4
    exact cells_factorial_ne_zero (by rwa [hn']) (colGroup D') h4
  -- both are simple
  have s1 : IsSimpleModule K[Perm (Fin n)] (SpechtMod K D' n) := by
    have := isSimpleModule_straight hK μ
    obtain ⟨a⟩ := (cellSchur_eq_iff_spechtMod_equiv (K := K) hD's (isSkew_straight μ) hn'
      (card_straight μ) hK).1 hμ
    exact IsSimpleModule.congr a
  have := isSimpleModule_straight hK ν
  have := isSimpleModule_twist (K := K) (n := n) (SpechtMod K D n)
  exact ⟨LinearEquiv.ofBijective φ (φ.bijective_of_ne_zero nz)⟩

theorem exists_partition_of_antitone {δ : Fin n → ℕ} (hanti : Antitone δ)
    (hsum : ∑ j, δ j = n) : ∃ μ : n.Partition, ∀ i : Fin n, part μ i = δ i := by
  set l : List ℕ := (List.ofFn δ).filter (fun x => decide (0 < x)) with hl
  have sumf : ∀ l : List ℕ, (l.filter fun x => decide (0 < x)).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using ih
      · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]
  set μ : n.Partition :=
    { parts := (l : Multiset ℕ)
      parts_pos := fun h => by simpa using (List.mem_filter.1 (Multiset.mem_coe.1 h)).2
      parts_sum := by rw [Multiset.sum_coe, hl, sumf, List.sum_ofFn, hsum] } with hμ
  have sorted : (List.ofFn δ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    exact fun i j h => hanti h.le
  have hsorted : μ.parts.sort (· ≥ ·) = l := by
    change Multiset.sort (l : Multiset ℕ) (· ≥ ·) = l
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (List.Pairwise.filter _ sorted)
  have getD : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ i,
      (l.filter fun x => decide (0 < x)).getD i 0 = l.getD i 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h i
      rw [List.pairwise_cons] at h
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h0 : ∀ x ∈ l, x = 0 := fun x hx => Nat.le_zero.1 (h.1 x hx)
        have e1 : ((0 :: l).filter fun x => decide (0 < x)) = [] := by
          refine List.filter_eq_nil_iff.2 fun x hx => ?_
          rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · simp [h0 x hx]
        have e2 : (0 :: l).getD i 0 = 0 := by
          by_cases hi : i < (0 :: l).length
          · rw [List.getD_eq_getElem _ _ hi]
            rcases List.mem_cons.1 (List.getElem_mem hi) with h | h
            · exact h
            · exact h0 _ h
          · exact List.getD_eq_default _ _ (not_lt.1 hi)
        rw [e1, e2, List.getD_nil]
      · rw [List.filter_cons_of_pos (by simpa using ha)]
        cases i with
        | zero => simp
        | succ i => simpa using ih h.2 i
  refine ⟨μ, fun i => ?_⟩
  rw [part, hsorted, hl, getD _ sorted, List.getD_eq_getElem _ _ (by simp [i.2]),
    List.getElem_ofFn]

/-- The transpose of a straight shape is a straight shape. -/
theorem exists_transpose_straight (ν : n.Partition) :
    ∃ μ : n.Partition, SkewGluing.transpose (straight ν) = straight μ := by
  set δ : Fin n → ℕ := fun j => #{r ∈ range n | (j : ℕ) < part ν r} with hδ
  have mem : ∀ j r : ℕ, j < part ν r ↔ r < #{r ∈ range n | j < part ν r} := by
    intro j r
    have down : IsLowerSet (↑({r ∈ range n | j < part ν r} : Finset ℕ) : Set ℕ) := by
      intro a b hab ha
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha ⊢
      exact ⟨hab.trans_lt ha.1, ha.2.trans_le (part_antitone ν hab)⟩
    have eq : ({r ∈ range n | j < part ν r} : Finset ℕ)
        = range #{r ∈ range n | j < part ν r} := by
      refine eq_of_subset_of_card_le (fun a ha => mem_range.2 ?_) (card_range _).le
      have : range (a + 1) ⊆ {r ∈ range n | j < part ν r} := fun b hb =>
        down (Nat.lt_succ_iff.1 (mem_range.1 hb)) ha
      simpa using card_le_card this
    constructor
    · intro h
      have hr : r < n := by
        by_contra hc
        rw [part_of_le ν (not_lt.1 hc)] at h
        omega
      exact mem_range.1 (eq ▸ mem_filter.2 ⟨mem_range.2 hr, h⟩)
    · intro h
      exact (mem_filter.1 (eq.symm ▸ mem_range.2 h :
        r ∈ ({r ∈ range n | j < part ν r} : Finset ℕ))).2
  have hanti : Antitone δ := fun a b h => card_le_card fun r hr => by
    rw [mem_filter] at hr ⊢
    exact ⟨hr.1, lt_of_le_of_lt (Fin.le_def.1 h) hr.2⟩
  have hsum : ∑ j, δ j = n := by
    have h : ∑ r ∈ range n, #{j ∈ range n | j < part ν r} = ∑ j ∈ range n,
        #{r ∈ range n | j < part ν r} := by
      simp only [card_filter]
      exact sum_comm
    rw [Fin.sum_univ_eq_sum_range (fun j => #{r ∈ range n | j < part ν r}), ← h]
    conv_rhs => rw [← sum_range_part ν]
    refine sum_congr rfl fun r _ => ?_
    have : ({j ∈ range n | j < part ν r} : Finset ℕ) = range (part ν r) := by
      ext j
      rw [mem_filter, mem_range, mem_range]
      exact ⟨And.right, fun h => ⟨h.trans_le (part_le ν r), h⟩⟩
    rw [this, card_range]
  obtain ⟨μ, hμ⟩ := exists_partition_of_antitone hanti hsum
  refine ⟨μ, ?_⟩
  ext x
  have key : x ∈ SkewGluing.transpose (straight ν) ↔ x.swap ∈ straight ν := by
    constructor
    · intro h
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h
      rwa [Prod.swap_swap]
    · intro h
      exact mem_image.2 ⟨_, h, Prod.swap_swap x⟩
  rw [key, mem_straight, mem_straight, Prod.fst_swap, Prod.snd_swap]
  have col : ∀ i j : ℕ, i < part ν j ↔ j < part μ i := by
    intro i j
    rcases lt_or_ge i n with h | h
    · rw [hμ ⟨i, h⟩]
      exact mem i j
    · rw [part_of_le μ h]
      have := part_le ν j
      omega
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, (col _ _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, (col _ _).2 h3⟩

/-! ### The sign twist of a skew module -/

theorem lrCoeff_transpose (hD : IsSkew D) (hn : D.card = n) {σ : n.Partition ≃ n.Partition}
    (hσ : ∀ ν, SkewGluing.transpose (straight ν) = straight (σ ν)) (ν : n.Partition) :
    lrCoeff (SkewGluing.transpose D) n (σ ν) = lrCoeff D n ν := by
  have hn' : (SkewGluing.transpose D).card = n := (card_transpose' D).trans hn
  have h : cellSchur (SkewGluing.transpose D)
      = ∑ μ, (lrCoeff D n (σ.symm μ) : ℚ) • cellSchur (straight μ) := by
    rw [cellSchur_transpose, cellSchur_eq_sum_lrCoeff hD hn, map_sum,
      ← Equiv.sum_comp σ fun μ => (lrCoeff D n (σ.symm μ) : ℚ) • cellSchur (straight μ)]
    refine sum_congr rfl fun μ _ => ?_
    rw [map_smul, symm_apply_apply, ← hσ, cellSchur_transpose]
  rw [cellSchur_eq_sum_lrCoeff (isSkew_transpose hD) hn'] at h
  have li := Fintype.linearIndependent_iff.1 (linearIndependent_straight (n := n))
    (fun μ => (lrCoeff (SkewGluing.transpose D) n μ : ℚ) - lrCoeff D n (σ.symm μ))
    (by simp only [sub_smul, sum_sub_distrib, h, sub_self])
  have := li (σ ν)
  rw [symm_apply_apply, sub_eq_zero] at this
  exact_mod_cast this

/-- **`S^{F'}_K ≃ S^F_K ⊗ sgn`** for every skew diagram, when `n!` is invertible. -/
theorem spechtMod_transpose_equiv (hD : IsSkew D) (hn : D.card = n)
    (hK : (n.factorial : K) ≠ 0) :
    Nonempty (SpechtMod K (SkewGluing.transpose D) n ≃ₗ[K[Perm (Fin n)]]
      Twist K n (SpechtMod K D n)) := by
  classical
  choose σ hσ using fun ν : n.Partition => exists_transpose_straight ν
  have inj : Function.Injective σ := fun a b h => by
    have e : SkewGluing.transpose (straight a) = SkewGluing.transpose (straight b) := by
      rw [hσ, hσ, h]
    have e' := transpose_injective e
    have : cellSchur (straight a) = cellSchur (straight b) := by rw [e']
    by_contra hne
    refine one_ne_zero (α := ℤ) ((det_kostkaMatrix (n := n)).symm.trans
      (Matrix.det_zero_of_row_eq hne (funext fun β => ?_)))
    exact congrArg _ ((cellSchur_eq_iff_kostka (isSkew_straight a) (isSkew_straight b)).1 this n
      (comp β))
  set s := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj) with hs
  have hn' : (SkewGluing.transpose D).card = n := (card_transpose' D).trans hn
  obtain ⟨-, ⟨a⟩⟩ := spechtMod_equiv_sum_straight (K := K) hD hn hK
  obtain ⟨-, ⟨b⟩⟩ := spechtMod_equiv_sum_straight (K := K) (isSkew_transpose hD) hn' hK
  have card : ∀ ν, (lrCoeff D n ν).toNat = (lrCoeff (SkewGluing.transpose D) n (s ν)).toNat :=
    fun ν => by
      rw [lrCoeff_transpose hD hn (σ := s) (fun μ => hσ μ)]
  set r : (Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat)
      ≃ Σ ν : n.Partition, Fin (lrCoeff (SkewGluing.transpose D) n ν).toNat :=
    Equiv.sigmaCongr s fun ν => finCongr (card ν) with hr
  have step : ∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
      Nonempty (SpechtMod K (straight (r j).1) n ≃ₗ[K[Perm (Fin n)]]
        Twist K n (SpechtMod K (straight j.1) n)) := by
    intro j
    have e : (r j).1 = σ j.1 := rfl
    rw [e, ← hσ]
    exact transpose_straight_equiv hK (μ := σ j.1) (by rw [hσ])
  set t := fun j => (step j).some with ht
  have twistPi : Nonempty ((∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
        Twist K n (SpechtMod K (straight j.1) n)) ≃ₗ[K[Perm (Fin n)]]
      Twist K n (∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
        SpechtMod K (straight j.1) n)) :=
    ⟨{ toFun := fun x => (untwist _).symm fun j => untwist _ (x j)
       invFun := fun y j => (untwist _).symm (untwist _ y j)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }⟩
  obtain ⟨c⟩ := twistPi
  have d := LinearEquiv.piCongrLeft' K[Perm (Fin n)]
    (fun j : Σ ν : n.Partition, Fin (lrCoeff (SkewGluing.transpose D) n ν).toNat =>
      SpechtMod K (straight j.1) n) r.symm
  have t' : (∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
        SpechtMod K (straight (r j).1) n)
      ≃ₗ[K[Perm (Fin n)]] ∀ j : Σ ν : n.Partition, Fin (lrCoeff D n ν).toNat,
        Twist K n (SpechtMod K (straight j.1) n) := LinearEquiv.piCongrRight t
  exact ⟨b.trans (d.trans (t'.trans (c.trans (twistCongr a.symm))))⟩

/-- **`cor:sign-criteria`(iii)**: `s_F = s_{F'}` if and only if `S^F_K ≃ S^F_K ⊗ sgn`, when
`n!` is invertible. -/
theorem cellSchur_transpose_eq_iff_twist (hF : IsSkew F) (hn : F.card = n)
    (hK : (n.factorial : K) ≠ 0) :
    cellSchur F = cellSchur (SkewGluing.transpose F)
      ↔ Nonempty (SpechtMod K F n ≃ₗ[K[Perm (Fin n)]] Twist K n (SpechtMod K F n)) := by
  obtain ⟨e⟩ := spechtMod_transpose_equiv (K := K) hF hn hK
  rw [cellSchur_eq_iff_spechtMod_equiv (K := K) hF (isSkew_transpose hF) hn
    ((card_transpose' F).trans hn) hK]
  exact ⟨fun ⟨a⟩ => ⟨a.trans e⟩, fun ⟨a⟩ => ⟨a.trans e.symm⟩⟩

end SkewExistenceAyb.Components
