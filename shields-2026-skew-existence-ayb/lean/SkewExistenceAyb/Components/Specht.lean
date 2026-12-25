/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import SkewExistenceAyb.Components.Evaluation
import SkewExistenceAyb.Components.Straightening

/-!
# Skew Specht modules and the rank of the Young subgroup invariants

The skew Specht module `S^D_K` with the row-tabloid convention (`sec:modules-descents`,
`subsec:color-tableaux`): a tabloid is the function sending a label to its row, and the module
is spanned by the polytabloids, the column alternations of the tabloids of the numberings of `D`.

`lem:color-rank`: when `n!` is invertible in `K` (characteristic zero or greater than `n`), the
dimension of the invariants of the Young subgroup of a composition `γ` of `n` is the number
`K_{D,γ}` of semistandard tableaux of content `γ`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv

variable (K : Type*) [Field K] (D : Diagram) (n : ℕ)

/-- The action of the symmetric group on the tabloids. -/
noncomputable def tabloidRep : Representation K (Perm (Fin n)) ((Fin n → ℤ) →₀ K) where
  toFun g := Finsupp.lmapDomain K K fun t => t ∘ ⇑g.symm
  map_one' := by
    refine Finsupp.lhom_ext fun t a => ?_
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.one_apply]
    rfl
  map_mul' g h := by
    refine Finsupp.lhom_ext fun t a => ?_
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Module.End.mul_apply]
    rfl

theorem tabloidRep_single (g : Perm (Fin n)) (t : Fin n → ℤ) (a : K) :
    tabloidRep K n g (Finsupp.single t a) = Finsupp.single (t ∘ ⇑g.symm) a :=
  Finsupp.mapDomain_single

variable {D n}

/-- The tabloid of a numbering of the cells: each label is sent to its row. -/
def tabloid (T : D ≃ Fin n) (l : Fin n) : ℤ := (T.symm l).1.1

/-- The polytabloid of a numbering: the column alternation of its tabloid. -/
noncomputable def polytabloid (T : D ≃ Fin n) : (Fin n → ℤ) →₀ K :=
  ∑ σ : colGroup D, sgn K σ.1 • Finsupp.single (tabloid (σ.1.symm.trans T)) 1

theorem tabloidRep_polytabloid (g : Perm (Fin n)) (T : D ≃ Fin n) :
    tabloidRep K n g (polytabloid K T) = polytabloid K (T.trans g) := by
  unfold polytabloid
  rw [map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_smul, tabloidRep_single]
  rfl

variable (D n)

/-- The **skew Specht module** of `D`. -/
noncomputable def spechtModule : Submodule K ((Fin n → ℤ) →₀ K) :=
  Submodule.span K (Set.range fun T : D ≃ Fin n => polytabloid K T)

theorem polytabloid_mem (T : D ≃ Fin n) : polytabloid K T ∈ spechtModule K D n :=
  Submodule.subset_span ⟨T, rfl⟩

theorem spechtModule_invariant (g : Perm (Fin n)) :
    ∀ v ∈ spechtModule K D n, tabloidRep K n g v ∈ spechtModule K D n := by
  intro v hv
  have : spechtModule K D n ≤ (spechtModule K D n).comap (tabloidRep K n g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, tabloidRep_polytabloid]
    exact polytabloid_mem K D n _
  exact this hv

/-- The representation of the symmetric group on the skew Specht module. -/
noncomputable def spechtRep : Representation K (Perm (Fin n)) (spechtModule K D n) where
  toFun g := (tabloidRep K n g).restrict (spechtModule_invariant K D n g)
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp [LinearMap.restrict_apply]

instance : FiniteDimensional K (spechtModule K D n) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

variable {D n}

/-! ### Young subgroups -/

section Young

variable {m : ℕ} {γ : Fin m → ℕ}

/-- The block of each label. -/
def blockColor (hγ : ∑ j, γ j = n) (l : Fin n) : Fin m :=
  ⟨blk γ l, blk_lt γ (l.2.trans_eq hγ.symm)⟩

/-- The Young subgroup `H_γ` permuting the labels inside consecutive blocks. -/
def youngSubgroup (hγ : ∑ j, γ j = n) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ l, blockColor hγ (g l) = blockColor hγ l}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb l := (ha (b l)).trans (hb l)
  inv_mem' {a} ha l := by
    have := ha (a⁻¹ l)
    rw [Perm.coe_inv, apply_symm_apply] at this
    exact this.symm

theorem card_blockColor (hγ : ∑ j, γ j = n) (i : Fin m) :
    #{l | blockColor hγ l = i} = γ i := by
  have h : ({l ∈ range n | blk γ l = i} : Finset ℕ) = Ico (psum γ i) (psum γ (i + 1)) := by
    ext l
    rw [mem_filter, mem_range, mem_Ico, blk_eq_iff γ i, and_iff_right_iff_imp]
    intro h
    have := psum_mono γ (show (i : ℕ) + 1 ≤ m by have := i.2; omega)
    rw [psum_top] at this
    omega
  have e : #{l | blockColor hγ l = i} = #{l ∈ range n | blk γ l = i} := by
    refine card_bij (fun l _ => (l : ℕ)) (fun l hl => ?_) (fun a _ b _ h => Fin.ext h)
      fun l hl => ?_
    · simp only [mem_filter, mem_univ, true_and, mem_range, blockColor, Fin.ext_iff] at hl ⊢
      exact ⟨l.2, hl⟩
    · rw [mem_filter, mem_range] at hl
      exact ⟨⟨l, hl.1⟩, by simp [blockColor, Fin.ext_iff, hl.2], rfl⟩
  rw [e, h, Nat.card_Ico, psum_succ]
  omega

/-- The table of the numbers of labels of each row and each block. -/
def labelColor (hγ : ∑ j, γ j = n) (t : Fin n → ℤ) : ℤ × Fin m → ℕ :=
  fun p => #{l | t l = p.1 ∧ blockColor hγ l = p.2}

theorem labelColor_comp (hγ : ∑ j, γ j = n) {g : Perm (Fin n)} (hg : g ∈ youngSubgroup hγ)
    (t : Fin n → ℤ) : labelColor hγ (t ∘ g) = labelColor hγ t := by
  funext p
  refine card_bij (fun l _ => g l) (fun l hl => ?_) (fun a _ b _ h => g.injective h)
    fun l hl => ⟨g⁻¹ l, ?_, by simp⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hl ⊢
    exact ⟨hl.1, (hg l).trans hl.2⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hl ⊢
    have := (youngSubgroup hγ).inv_mem hg l
    exact ⟨by simpa using hl.1, this.trans hl.2⟩

/-- Tabloids with the same table lie in one orbit of the Young subgroup. -/
theorem exists_young_of_labelColor_eq (hγ : ∑ j, γ j = n) {t t' : Fin n → ℤ}
    (h : labelColor hγ t = labelColor hγ t') :
    ∃ g ∈ youngSubgroup hγ, t' ∘ g = t := by
  have e : ∀ p : ℤ × Fin m, {l // (t l, blockColor hγ l) = p} ≃
      {l // (t' l, blockColor hγ l) = p} := fun p =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [Prod.ext_iff]
      exact congrFun h p)
  refine ⟨Equiv.ofFiberEquiv e, fun l => ?_, funext fun l => ?_⟩
  · exact (Prod.ext_iff.1 (Equiv.ofFiberEquiv_map e l)).2
  · exact (Prod.ext_iff.1 (Equiv.ofFiberEquiv_map e l)).1

theorem labelColor_tabloid (hγ : ∑ j, γ j = n) (T : D ≃ Fin n) (σ : Perm D) :
    labelColor hγ (tabloid (σ.symm.trans T))
      = rowColor ((fun x => blockColor hγ (T x)) ∘ ⇑σ⁻¹) := by
  funext p
  refine (card_bij (fun x _ => T (σ⁻¹ x)) (fun x hx => ?_)
    (fun a _ b _ h => σ⁻¹.injective (T.injective h)) fun l hl => ⟨σ (T.symm l), ?_, by simp⟩).symm
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hx ⊢
    exact ⟨by simpa [tabloid] using hx.1, hx.2⟩
  · simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hl ⊢
    exact ⟨hl.1, by simpa using hl.2⟩

variable (D n) in
/-- The invariants of the Young subgroup `H_γ` in the skew Specht module. -/
noncomputable def youngInvariants (hγ : ∑ j, γ j = n) : Submodule K (spechtModule K D n) where
  carrier := {v | ∀ g ∈ youngSubgroup hγ, spechtRep K D n g v = v}
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ h g hg := by rw [map_smul, h g hg]

/-- **`lem:color-rank`**: the invariants of `H_γ` in the skew Specht module have dimension
`K_{D,γ}`, when `n!` is invertible in `K`. -/
theorem finrank_invariants_spechtRep (hD : IsSkew D) (hn : D.card = n)
    (hK : (n.factorial : K) ≠ 0) (hγ : ∑ j, γ j = n) :
    Module.finrank K (youngInvariants K D n hγ)
      = kostka D γ := by
  classical
  have hK' : (D.card.factorial : K) ≠ 0 := by rwa [hn]
  set H := youngSubgroup hγ with hH
  set π : ((Fin n → ℤ) →₀ K) →ₗ[K] ((ℤ × Fin m → ℕ) →₀ K) :=
    Finsupp.lmapDomain K K (labelColor hγ) with hπ
  have hHK : (Fintype.card H : K) ≠ 0 := by
    have h : Fintype.card H ∣ n.factorial := by
      have := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm,
        Fintype.card_fin] at this
    intro h0
    obtain ⟨k, hk⟩ := h
    exact hK (by rw [hk, Nat.cast_mul, h0, zero_mul])
  -- the image of the Specht module in the colored tabloids
  have πpoly : ∀ T : D ≃ Fin n,
      π (polytabloid K T) = colAlt K fun x => blockColor hγ (T x) := by
    intro T
    unfold polytabloid colAlt
    rw [map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_smul, hπ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, labelColor_tabloid]
  have πS : (spechtModule K D n).map π = semistandardSpan D K γ := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rw [spechtModule, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, πpoly]
      refine colAlt_mem_semistandardSpan hD hK' _ fun i => ?_
      rw [← card_blockColor hγ i]
      refine card_bij (fun x _ => T x) (fun x hx => ?_) (fun a _ b _ h => T.injective h)
        fun l hl => ⟨T.symm l, ?_, by simp⟩
      · simpa using hx
      · simpa using hl
    · rintro _ ⟨U, rfl⟩
      have e : ∀ i : Fin m, {x : D // U.1.1 x = i} ≃ {l : Fin n // blockColor hγ l = i} :=
        fun i => Fintype.equivOfCardEq (by
          rw [Fintype.card_subtype, Fintype.card_subtype, card_blockColor]
          exact U.2 i)
      set T := Equiv.ofFiberEquiv e with hT
      have : (fun x => blockColor hγ (T x)) = U.1.1 :=
        funext fun x => Equiv.ofFiberEquiv_map e x
      refine ⟨polytabloid K T, polytabloid_mem K D n T, ?_⟩
      rw [πpoly, this]
  -- averaging over the Young subgroup
  set A : ((Fin n → ℤ) →₀ K) →ₗ[K] ((Fin n → ℤ) →₀ K) := ∑ h : H, tabloidRep K n h.1 with hA
  have Aπ : ∀ v, π (A v) = (Fintype.card H : K) • π v := by
    intro v
    have inv : ∀ h : H, ∀ v, π (tabloidRep K n h.1 v) = π v := by
      intro h
      have : π ∘ₗ tabloidRep K n h.1 = π := by
        refine Finsupp.lhom_ext fun t a => ?_
        rw [LinearMap.comp_apply, tabloidRep_single, hπ, Finsupp.lmapDomain_apply,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
          labelColor_comp hγ (show h.1.symm ∈ H from H.inv_mem h.2)]
      exact fun v => LinearMap.congr_fun this v
    have e : A v = ∑ h : H, tabloidRep K n h.1 v := by rw [hA, LinearMap.sum_apply]
    rw [e, map_sum, sum_congr rfl fun h _ => inv h v, sum_const, card_univ,
      Nat.cast_smul_eq_nsmul]
  have Asame : ∀ t t', labelColor hγ t = labelColor hγ t' →
      A (Finsupp.single t 1) = A (Finsupp.single t' 1) := by
    intro t t' h
    obtain ⟨g, hg, rfl⟩ := exists_young_of_labelColor_eq hγ h
    simp only [hA, LinearMap.sum_apply, tabloidRep_single]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : H)⁻¹) _ _ fun h => rfl
  have Afactor : ∃ α : ((ℤ × Fin m → ℕ) →₀ K) →ₗ[K] ((Fin n → ℤ) →₀ K), α ∘ₗ π = A := by
    refine ⟨Finsupp.linearCombination K fun c =>
      if h : ∃ t, labelColor hγ t = c then A (Finsupp.single h.choose 1) else 0, ?_⟩
    refine Finsupp.lhom_ext fun t a => ?_
    have h : ∃ t', labelColor hγ t' = labelColor hγ t := ⟨t, rfl⟩
    rw [LinearMap.comp_apply, hπ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, dite_eq_left h, Asame _ _ h.choose_spec, ← map_smul,
      Finsupp.smul_single_one]
  have invmem : ∀ v ∈ spechtModule K D n, ∃ w : youngInvariants K D n hγ, (w.1 : (Fin n → ℤ) →₀ K) = A v := by
    intro v hv
    have hAv : A v ∈ spechtModule K D n := by
      rw [hA, LinearMap.sum_apply]
      exact sum_mem fun h _ => spechtModule_invariant K D n _ v hv
    refine ⟨⟨⟨A v, hAv⟩, fun g hg => Subtype.ext ?_⟩, rfl⟩
    change tabloidRep K n g (A v) = A v
    rw [hA, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun h => ?_
    rw [← Module.End.mul_apply, ← map_mul]
    rfl
  -- the invariants inject into the colored tabloids with the image of the module
  set f : youngInvariants K D n hγ →ₗ[K] ((ℤ × Fin m → ℕ) →₀ K) :=
    π ∘ₗ (spechtModule K D n).subtype ∘ₗ (youngInvariants K D n hγ).subtype with hf
  have finj : Function.Injective f := by
    have recover : ∀ w : youngInvariants K D n hγ,
        A w.1.1 = (Fintype.card H : K) • w.1.1 := by
      intro w
      have fixed : ∀ g : H, tabloidRep K n g.1 w.1.1 = w.1.1 := fun g =>
        congrArg Subtype.val (w.2 g.1 g.2)
      rw [hA, LinearMap.sum_apply, sum_congr rfl fun g _ => fixed g, sum_const, card_univ,
        Nat.cast_smul_eq_nsmul]
    obtain ⟨α, hα⟩ := Afactor
    intro w₁ w₂ h12
    have h : A w₁.1.1 = A w₂.1.1 := by
      rw [← hα, LinearMap.comp_apply, LinearMap.comp_apply]
      exact congrArg α h12
    rw [recover, recover] at h
    have := congrArg (fun v => (Fintype.card H : K)⁻¹ • v) h
    simp only [inv_smul_smul₀ hHK] at this
    exact Subtype.ext (Subtype.ext this)
  have frange : LinearMap.range f = (spechtModule K D n).map π := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨w.1.1, w.1.2, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hw⟩ := invmem v hv
      refine ⟨(Fintype.card H : K)⁻¹ • w, ?_⟩
      have : f w = (Fintype.card H : K) • π v := by
        rw [← Aπ, ← hw]
        rfl
      rw [map_smul, this, inv_smul_smul₀ hHK]
  rw [← LinearMap.finrank_range_of_inj finj, frange, πS, finrank_semistandardSpan]

end Young

/-! ### Consequences -/

/-- The content `1, …, 1`. -/
theorem kostka_ones (hn : D.card = n) : kostka D (fun _ : Fin n => 1) = Nat.card (SYT D) := by
  subst hn
  refine Nat.card_congr
    { toFun := fun T => ⟨T.1.1, T.1.2, fun x y h => ?_⟩
      invFun := fun T => ⟨⟨T.1, T.2.1⟩, fun i => ?_⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · obtain ⟨a, ha⟩ := card_eq_one.1 (T.2 (T.1.1 x))
    have h1 : x ∈ ({z | T.1.1 z = T.1.1 x} : Finset D) := by simp
    have h2 : y ∈ ({z | T.1.1 z = T.1.1 x} : Finset D) := by simp [h]
    rw [show ({z | T.1.1 z = T.1.1 x} : Finset D) = {a} from ha, mem_singleton] at h1 h2
    rw [h1, h2]
  · have hbij : Function.Bijective T.1 :=
      (Fintype.bijective_iff_injective_and_card T.1).2
        ⟨T.2.2, by rw [Fintype.card_coe, Fintype.card_fin]⟩
    obtain ⟨x, hx⟩ := hbij.2 i
    refine card_eq_one.2 ⟨x, ?_⟩
    ext y
    rw [mem_filter, mem_singleton, ← hx]
    simp [T.2.2.eq_iff]

/-- The dimension of the skew Specht module is the number of standard tableaux. -/
theorem finrank_spechtModule (hD : IsSkew D) (hn : D.card = n) (hK : (n.factorial : K) ≠ 0) :
    Module.finrank K (spechtModule K D n) = Nat.card (SYT D) := by
  have hγ : ∑ _j : Fin n, 1 = n := by simp
  have h := finrank_invariants_spechtRep K hD hn hK hγ
  have htriv : youngSubgroup hγ = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => Equiv.ext fun l => ?_
    have h1 := card_blockColor hγ (blockColor hγ l)
    obtain ⟨a, ha⟩ := card_eq_one.1 h1
    have e1 : l ∈ ({x | blockColor hγ x = blockColor hγ l} : Finset (Fin n)) := by simp
    have e2 : g l ∈ ({x | blockColor hγ x = blockColor hγ l} : Finset (Fin n)) := by
      rw [mem_filter]
      exact ⟨mem_univ _, hg l⟩
    rw [ha, mem_singleton] at e1 e2
    rw [Perm.one_apply, e2, ← e1]
  have htop : (youngInvariants K D n hγ) = ⊤ := by
    refine eq_top_iff.2 fun v _ g hg => ?_
    have : g = 1 := (Subgroup.eq_bot_iff_forall _).1 htriv g hg
    rw [this, map_one, Module.End.one_apply]
  rw [htop, finrank_top, kostka_ones hn] at h
  exact h

/-- **`thm:specht-descents`, modules determine the function**: over a field in which `n!` is
invertible, isomorphic skew Specht modules come from diagrams with equal skew Schur functions. -/
theorem cellSchur_eq_of_specht_equiv {E : Diagram} (hD : IsSkew D) (hE : IsSkew E)
    (hn : D.card = n) (hm : E.card = n) (hK : (n.factorial : K) ≠ 0)
    (e : spechtModule K D n ≃ₗ[K] spechtModule K E n)
    (he : ∀ g v, e (spechtRep K D n g v) = spechtRep K E n g (e v)) :
    cellSchur D = cellSchur E := by
  refine (cellSchur_eq_iff_kostka hD hE).2 fun m γ => ?_
  by_cases hγ : ∑ j, γ j = n
  · rw [← finrank_invariants_spechtRep K hD hn hK hγ,
      ← finrank_invariants_spechtRep K hE hm hK hγ]
    have : (youngInvariants K D n hγ).map
        (e : spechtModule K D n →ₗ[K] spechtModule K E n)
        = (youngInvariants K E n hγ) := by
      refine le_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨v, hv, rfl⟩ g hg
        change spechtRep K E n g (e v) = e v
        rw [← he]
        exact congrArg e (hv g hg)
      · refine ⟨e.symm w, fun g hg => e.injective ?_, e.apply_symm_apply w⟩
        rw [he, e.apply_symm_apply]
        exact hw g hg
    rw [← this]
    exact (e.finrank_map_eq _).symm
  · rw [kostka_eq_zero (hn ▸ hγ), kostka_eq_zero (hm ▸ hγ)]

end SkewExistenceAyb.Components
