/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.HallPairing

/-!
# Partition and ribbon probes

`prop:partition-probes`, second half: `d_D(B(γ)) = ⟨s_{R(γ)}, s_D⟩ = dim Hom(S^{R(γ)}, S^D)`,
and the `p(n)` partition probes are minimal in number among linear probes of degree `n`.

A cut set `S ⊆ {1, …, n-1}` is the set `B(γ)` of a composition read from the bottom row of its
ribbon; the diagram rotated by a half turn, which has the same skew Schur function, lists the
same rows from the top.

**Differs from the paper's route.**  The ribbon identity comes from sorting the fillings of the
disjoint rows by their descent sets, without the Jacobi--Trudi determinant of the ribbon.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing Equiv MvPolynomial
open scoped MonoidAlgebra

variable {K : Type*} [Field K] {n m : ℕ} {D : Diagram} {S : Finset ℕ}

/-! ### Disjoint rows are sums of ribbons -/

theorem kostka_line_eq_sum_ribbon (hS : S ⊆ Ico 1 n) (δ : Fin m → ℕ) :
    kostka (lineDiagram n S) δ = ∑ T ∈ S.powerset, kostka (ribbonDiagram n T) δ := by
  classical
  have line : kostka (lineDiagram n S) δ
      = #{w : Fin n → Fin m | desWord w ⊆ S ∧ ∀ i, content' w i = δ i} := by
    rw [lineDiagram, kostka_eq_card_words (linePos_injective S) δ (fun w => desWord w ⊆ S)
      (semistandard_line_iff hS), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have rib : ∀ T ∈ S.powerset, kostka (ribbonDiagram n T) δ
      = #{w : Fin n → Fin m | desWord w = T ∧ ∀ i, content' w i = δ i} := by
    intro T hT
    rw [ribbonDiagram, kostka_eq_card_words (ribbonPos_injective T) δ (fun w => desWord w = T)
      (semistandard_ribbon_iff ((mem_powerset.1 hT).trans hS)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [line, sum_congr rfl rib,
    card_eq_sum_card_fiberwise (f := desWord) (t := S.powerset)
      (fun w hw => mem_powerset.2 (mem_filter.1 hw).2.1)]
  refine sum_congr rfl fun T hT => ?_
  rw [filter_filter]
  congr 1
  refine filter_congr fun w _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
  rw [h.1]
  exact mem_powerset.1 hT

theorem lrCoeff_line_eq_sum_ribbon (hS : S ⊆ Ico 1 n) (ν : n.Partition) :
    lrCoeff (lineDiagram n S) n ν = ∑ T ∈ S.powerset, lrCoeff (ribbonDiagram n T) n ν := by
  have : (fun β : n.Partition => (kostka (lineDiagram n S) (comp β) : ℤ))
      = ∑ T ∈ S.powerset, fun β => (kostka (ribbonDiagram n T) (comp β) : ℤ) := by
    funext β
    rw [Finset.sum_apply, kostka_line_eq_sum_ribbon hS]
    push_cast
    rfl
  unfold lrCoeff
  rw [this, Matrix.sum_vecMul, Finset.sum_apply]

/-! ### Disjoint rows are complete homogeneous functions -/

theorem cellSchur_row (k : ℕ) : cellSchur (skewDiagram (Shields.rect 1 k) ⊥) = hPos k := by
  refine eq_of_evalComplete_eq fun N => ?_
  rw [evalComplete_hPos]
  exact aeval_cellSchur_skewDiagram_all bot_le N (varAlphabet N)

/-- The labels of the block `k`. -/
theorem exists_block_interval (S : Finset ℕ) (k : ℕ) :
    ∃ a : ℕ, ∀ l : Fin n, rk S l = k ↔ a ≤ (l : ℕ) ∧ (l : ℕ) < a + #{l : Fin n | rk S l = k} := by
  rcases (univ.filter fun l : Fin n => rk S l = k).eq_empty_or_nonempty with h | h
  · refine ⟨0, fun l => ?_⟩
    rw [h, card_empty]
    exact ⟨fun e => absurd (h ▸ mem_filter.2 ⟨mem_univ l, e⟩) (notMem_empty l), by omega⟩
  set F := univ.filter fun l : Fin n => rk S l = k with hF
  have mem : ∀ l, l ∈ F ↔ rk S l = k := fun l => by simp [hF]
  have hF' : F = Icc (F.min' h) (F.max' h) := by
    ext l
    rw [mem_Icc]
    refine ⟨fun hl => ⟨min'_le _ _ hl, le_max' _ _ hl⟩, fun ⟨h1, h2⟩ => (mem l).2 ?_⟩
    have a := (mem _).1 (min'_mem F h)
    have b := (mem _).1 (max'_mem F h)
    have c := rk_mono S (Fin.le_def.1 h1)
    have d := rk_mono S (Fin.le_def.1 h2)
    omega
  have hle : F.min' h ≤ F.max' h := min'_le _ _ (max'_mem _ _)
  have hcard : F.card = (F.max' h : ℕ) + 1 - (F.min' h : ℕ) := by
    conv_lhs => rw [hF']
    rw [Fin.card_Icc]
  refine ⟨F.min' h, fun l => ?_⟩
  rw [← mem l]
  conv_lhs => rw [hF']
  rw [mem_Icc, hcard, Fin.le_def, Fin.le_def]
  have := Fin.le_def.1 hle
  omega

/-- **The line diagram of a cut set has skew Schur function `h_γ`**, the product over its
blocks. -/
theorem cellSchur_lineDiagram (S : Finset ℕ) :
    cellSchur (lineDiagram n S)
      = ∏ k ∈ range (n + S.card + 1), hPos #{l : Fin n | rk S l = k} := by
  have bound : ∀ l : Fin n, rk S l < n + S.card + 1 := fun l => by
    have : rk S l ≤ S.card := card_filter_le _ _
    omega
  have part : ∀ j, cellSchur ((univ.filter fun l : Fin n => rk S l < j).image (linePos S))
      = ∏ k ∈ range j, hPos #{l : Fin n | rk S l = k} := by
    intro j
    induction j with
    | zero => simp [cellSchur_empty]
    | succ j ih =>
      set A := (univ.filter fun l : Fin n => rk S l < j).image (linePos S) with hA
      set B := (univ.filter fun l : Fin n => rk S l = j).image (linePos S) with hB
      have split : (univ.filter fun l : Fin n => rk S l < j + 1).image (linePos S) = A ∪ B := by
        rw [hA, hB, ← image_union, ← filter_or]
        congr 1
        exact filter_congr fun l _ => Nat.lt_succ_iff_lt_or_eq
      have memA : ∀ x ∈ A, ∃ l : Fin n, rk S l < j ∧ linePos S l = x := fun x hx => by
        obtain ⟨l, hl, e⟩ := mem_image.1 hx
        exact ⟨l, (mem_filter.1 hl).2, e⟩
      have memB : ∀ x ∈ B, ∃ l : Fin n, rk S l = j ∧ linePos S l = x := fun x hx => by
        obtain ⟨l, hl, e⟩ := mem_image.1 hx
        exact ⟨l, (mem_filter.1 hl).2, e⟩
      have disj : Disjoint A B := disjoint_left.2 fun x ha hb => by
        obtain ⟨a, ha', rfl⟩ := memA x ha
        obtain ⟨b, hb', e⟩ := memB _ hb
        rw [linePos_injective S e] at hb'
        omega
      have nadj : ∀ a ∈ A, ∀ b ∈ B, ¬ CellAdj a b := by
        intro x hx y hy h
        obtain ⟨a, ha, rfl⟩ := memA x hx
        obtain ⟨b, hb, rfl⟩ := memB y hy
        rw [cellAdj_iff] at h
        simp only [linePos] at h
        have hab : (a : ℕ) < b := by
          by_contra hc
          have := rk_mono S (not_lt.1 hc)
          omega
        omega
      have row : cellSchur B = hPos #{l : Fin n | rk S l = j} := by
        obtain ⟨a, ha⟩ := exists_block_interval (n := n) S j
        set c := #{l : Fin n | rk S l = j} with hc
        have : B = SkewGluing.translate (-(j : ℤ), (a : ℤ)) (skewDiagram (Shields.rect 1 c) ⊥) := by
          have sub : B ⊆ SkewGluing.translate (-(j : ℤ), (a : ℤ))
              (skewDiagram (Shields.rect 1 c) ⊥) := by
            intro x hx
            obtain ⟨l, hl, rfl⟩ := memB x hx
            have h := (ha l).1 hl
            rw [mem_translate]
            have e : linePos S l - (-(j : ℤ), (a : ℤ))
                = (((0 : ℕ) : ℤ), (((l : ℕ) - a : ℕ) : ℤ)) := by
              simp only [linePos, hl]
              ext <;> simp; omega
            rw [e, mem_skewDiagram_nat]
            exact Shields.mem_skewCells.2
              ⟨Shields.mem_rect.2 ⟨by omega, by omega⟩, YoungDiagram.notMem_bot _⟩
          refine eq_of_subset_of_card_le sub ?_
          rw [hB, card_image_of_injective _ (linePos_injective S), ← hc]
          refine (card_image_of_injective _ (add_left_injective _)).le.trans ?_
          rw [skewDiagram, Shields.skewCells_bot]
          exact card_image_le.trans_eq (by rw [Shields.cells_rect]; simp)
        rw [this, cellSchur_translate, cellSchur_row]
      rw [split, cellSchur_union disj nadj, ih, row, prod_range_succ]
  have := part (n + S.card + 1)
  rwa [filter_true_of_mem fun l _ => bound l] at this

/-! ### The Young module of disjoint rows -/

/-- The numbering of the line diagram by the labels. -/
noncomputable def lineNumbering (n : ℕ) (S : Finset ℕ) : lineDiagram n S ≃ Fin n :=
  (wordEquiv (linePos_injective S)).symm

theorem tabloid_lineNumbering (l : Fin n) :
    tabloid (lineNumbering n S) l = -(rk S l : ℤ) := rfl

theorem colGroup_lineDiagram (σ : colGroup (lineDiagram n S)) : σ = 1 := by
  refine Subtype.ext (Equiv.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := (wordEquiv (linePos_injective (n := n) S)).surjective x
  obtain ⟨b, hb⟩ := (wordEquiv (linePos_injective (n := n) S)).surjective
    (σ.1 (wordEquiv (linePos_injective S) a))
  have h := σ.2 (wordEquiv (linePos_injective S) a)
  rw [← hb] at h
  have : b = a := Fin.ext (by
    change (((b : ℕ) : ℤ)) = ((a : ℕ) : ℤ) at h
    exact_mod_cast h)
  rw [← hb, this]
  rfl

theorem polytabloid_lineDiagram (T : lineDiagram n S ≃ Fin n) :
    polytabloid K T = Finsupp.single (tabloid T) 1 := by
  unfold polytabloid
  rw [sum_eq_single (1 : colGroup (lineDiagram n S))]
  · have : ((1 : colGroup (lineDiagram n S)).1.symm.trans T) = T := by
      ext x
      rfl
    rw [this]
    simp [sgn]
  · exact fun σ _ h => absurd (colGroup_lineDiagram σ) h
  · exact fun h => absurd (mem_univ _) h

theorem blk_eq_iff_rk_eq {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) (hc : cutSet γ = S) {a b : ℕ}
    (ha : a < n) (hb : b < n) : blk γ a = blk γ b ↔ rk S a = rk S b := by
  suffices H : ∀ a b : ℕ, a ≤ b → b < n → (blk γ a = blk γ b ↔ rk S a = rk S b) by
    rcases le_total a b with h | h
    · exact H a b h hb
    · rw [eq_comm, H b a h ha, eq_comm]
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have step : blk γ b = blk γ (b + 1) ↔ rk S b = rk S (b + 1) := by
      have hmem : blk γ b = blk γ (b + 1) ↔ b + 1 ∉ S := by
        rw [← hc]
        constructor
        · intro h h'
          exact blk_ne_of_mem_cutSet γ h' (by rwa [Nat.add_sub_cancel])
        · intro h
          by_contra h'
          exact h (mem_cutSet_of_blk_ne γ (by omega) (hγ ▸ hb) (by rwa [Nat.add_sub_cancel]))
      rw [hmem, rk_succ]
      split_ifs with h <;> simp [h]
    have h1 := blk_mono γ hab
    have h2 := blk_mono γ (Nat.le_succ b)
    have h3 := rk_mono S hab
    have h4 := rk_mono S (Nat.le_succ b)
    have ih' := ih (by omega)
    simp only [Nat.succ_eq_add_one] at h2 h4
    omega

theorem mem_youngSubgroup_iff_tabloid {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) (hc : cutSet γ = S)
    (g : Perm (Fin n)) :
    g ∈ youngSubgroup hγ
      ↔ tabloid (lineNumbering n S) ∘ ⇑g = tabloid (lineNumbering n S) := by
  rw [funext_iff]
  refine forall_congr' fun l => ?_
  rw [Function.comp_apply, tabloid_lineNumbering, tabloid_lineNumbering, neg_inj, Nat.cast_inj,
    ← blk_eq_iff_rk_eq hγ hc (g l).2 l.2, blockColor, blockColor, Fin.ext_iff]

/-- Maps out of the module of disjoint rows are the invariants of the Young subgroup. -/
theorem finrank_hom_line {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) (hc : cutSet γ = S)
    (V : Type*) [AddCommGroup V] [Module K V] [Module K[Perm (Fin n)] V]
    [IsScalarTower K K[Perm (Fin n)] V] [SMulCommClass K[Perm (Fin n)] K V] :
    Module.finrank K (SpechtMod K (lineDiagram n S) n →ₗ[K[Perm (Fin n)]] V)
      = Module.finrank K (invariantsOf (K := K) (youngSubgroup hγ) V) := by
  classical
  set T0 := lineNumbering n S with hT0
  set t0 := tabloid T0 with ht0
  set e := spechtEquiv K (lineDiagram n S) n with he
  set of' := MonoidAlgebra.of K (Perm (Fin n)) with hof
  have mem0 : Finsupp.single t0 (1 : K) ∈ spechtModule K (lineDiagram n S) n := by
    rw [ht0, ← polytabloid_lineDiagram]
    exact polytabloid_mem K _ n _
  set x0 : SpechtMod K (lineDiagram n S) n := e.symm ⟨_, mem0⟩ with hx0
  have tab : ∀ g : Perm (Fin n), tabloid (T0.trans g) = t0 ∘ ⇑g.symm := fun _ => rfl
  have coe : ∀ g : Perm (Fin n), (e (of' g • x0) : (Fin n → ℤ) →₀ K)
      = Finsupp.single (t0 ∘ ⇑g.symm) 1 := by
    intro g
    rw [hof, he, asModuleEquiv_of_smul, hx0, he, LinearEquiv.apply_symm_apply]
    change tabloidRep K n g (Finsupp.single t0 1) = _
    rw [tabloidRep_single]
  have numbering : ∀ T : lineDiagram n S ≃ Fin n, T0.trans (T0.symm.trans T) = T := by
    intro T
    ext x
    simp
  have gen : ∀ g : Perm (Fin n), g ∈ youngSubgroup hγ → of' g • x0 = x0 := by
    intro g hg
    refine e.injective (Subtype.ext ?_)
    rw [coe, hx0, LinearEquiv.apply_symm_apply]
    have := (mem_youngSubgroup_iff_tabloid hγ hc g⁻¹).1 (inv_mem hg)
    rw [← hT0, ← ht0, Perm.inv_def] at this
    rw [this]
  -- the images of the base tabloid
  set ev : (SpechtMod K (lineDiagram n S) n →ₗ[K[Perm (Fin n)]] V)
      →ₗ[K] invariantsOf (K := K) (youngSubgroup hγ) V :=
    { toFun := fun φ => ⟨φ x0, fun g hg => by rw [← hof, ← φ.map_smul, gen g hg]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } with hev
  have span : ∀ x : SpechtMod K (lineDiagram n S) n,
      x ∈ Submodule.span K (Set.range fun g : Perm (Fin n) => of' g • x0) := by
    intro x
    have key : ∀ v : spechtModule K (lineDiagram n S) n,
        v ∈ Submodule.span K (Set.range fun g : Perm (Fin n) => e (of' g • x0)) := by
      rintro ⟨v, hv⟩
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨T, rfl⟩ := hy
        refine Submodule.subset_span ⟨T0.symm.trans T, Subtype.ext ?_⟩
        change (e (of' (T0.symm.trans T) • x0) : (Fin n → ℤ) →₀ K) = polytabloid K T
        rw [coe, polytabloid_lineDiagram, ← tab, numbering]
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul c a _ ha => exact Submodule.smul_mem _ c ha
    have h := key (e x)
    have : Set.range (fun g : Perm (Fin n) => e (of' g • x0))
        = e '' Set.range fun g : Perm (Fin n) => of' g • x0 := by
      rw [← Set.range_comp]
      rfl
    rw [this] at h
    have h2 : e x ∈ (Submodule.span K (Set.range fun g : Perm (Fin n) => of' g • x0)).map
        e.toLinearMap := by
      rw [Submodule.map_span]
      exact h
    obtain ⟨y, hy, hxy⟩ := h2
    rwa [e.injective hxy] at hy
  have inj : Function.Injective ev := by
    intro φ ψ h
    have h0 : φ x0 = ψ x0 := congrArg Subtype.val h
    refine LinearMap.ext fun x => ?_
    have : Set.EqOn (φ.restrictScalars K) (ψ.restrictScalars K)
        (Set.range fun g : Perm (Fin n) => of' g • x0) := by
      rintro _ ⟨g, rfl⟩
      change φ (of' g • x0) = ψ (of' g • x0)
      rw [φ.map_smul, ψ.map_smul, h0]
    exact LinearMap.eqOn_span this (span x)
  have surj : Function.Surjective ev := by
    rintro ⟨v, hv⟩
    -- the map on tabloids
    set F : ((Fin n → ℤ) →₀ K) →ₗ[K] V := Finsupp.linearCombination K fun t =>
      if h : ∃ g : Perm (Fin n), t0 ∘ ⇑g.symm = t then of' h.choose • v else 0 with hF
    have Fsingle : ∀ g : Perm (Fin n), F (Finsupp.single (t0 ∘ ⇑g.symm) 1) = of' g • v := by
      intro g
      have h : ∃ g' : Perm (Fin n), t0 ∘ ⇑g'.symm = t0 ∘ ⇑g.symm := ⟨g, rfl⟩
      rw [hF, Finsupp.linearCombination_single, one_smul, dite_eq_left h]
      have hmem : h.choose⁻¹ * g ∈ youngSubgroup hγ := by
        refine (mem_youngSubgroup_iff_tabloid hγ hc _).2 ?_
        rw [← hT0, ← ht0]
        funext l
        have := congrFun h.choose_spec (g l)
        simp only [Function.comp_apply, symm_apply_apply] at this
        exact this
      have h1 := hv _ hmem
      have : of' g = of' h.choose * of' (h.choose⁻¹ * g) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [this, mul_smul, h1]
    set φ0 : SpechtMod K (lineDiagram n S) n →ₗ[K] V :=
      F ∘ₗ (spechtModule K (lineDiagram n S) n).subtype ∘ₗ e.toLinearMap with hφ0
    have φ0g : ∀ g : Perm (Fin n), φ0 (of' g • x0) = of' g • v := by
      intro g
      change F (e (of' g • x0) : (Fin n → ℤ) →₀ K) = _
      rw [coe, Fsingle]
    have equiv : ∀ (g : Perm (Fin n)) x, φ0 (of' g • x) = of' g • φ0 x := by
      intro g x
      induction span x using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨h, rfl⟩ := hy
        change φ0 (of' g • of' h • x0) = of' g • φ0 (of' h • x0)
        rw [← mul_smul, ← map_mul, φ0g, φ0g, map_mul, mul_smul]
      | zero => simp
      | add a b _ _ ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]
      | smul c a _ ha => rw [smul_comm, map_smul, ha, map_smul, smul_comm]
    set φ : SpechtMod K (lineDiagram n S) n →ₗ[K[Perm (Fin n)]] V :=
      MonoidAlgebra.equivariantOfLinearOfComm φ0 equiv with hφ
    refine ⟨φ, Subtype.ext ?_⟩
    change φ x0 = v
    have h1 := φ0g 1
    rw [map_one, one_smul, one_smul] at h1
    exact h1
  exact (LinearEquiv.ofBijective ev ⟨inj, surj⟩).finrank_eq

/-! ### The probes -/

/-- The multiplicities of the disjoint rows are the Kostka numbers: `h_γ = ∑_ν K_{ν,γ} s_ν`. -/
theorem lrCoeff_line (hS : S ⊆ Ico 1 n) {γ : Fin m → ℕ} (hγ : ∑ j, γ j = n) (hc : cutSet γ = S)
    (ν : n.Partition) : lrCoeff (lineDiagram n S) n ν = kostka (straight ν) γ := by
  classical
  have hK : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h1 := hall_eq_finrank_hom (K := ℚ) (isSkew_lineDiagram (n := n) S) (isSkew_straight ν)
    (card_lineDiagram S) (card_straight ν) hK
  rw [finrank_hom_line hγ hc,
    finrank_invariantsOf_spechtMod (isSkew_straight ν) (card_straight ν) hK hγ] at h1
  rw [← h1]
  have self : ∀ μ, lrCoeff (straight ν) n μ = if ν = μ then 1 else 0 := by
    intro μ
    have h : Matrix.vecMul (Pi.single ν 1) (kostkaMatrix n)
        = fun β => (kostka (straight ν) (comp β) : ℤ) := by
      rw [Matrix.single_one_vecMul]
      rfl
    have h2 : lrCoeff (straight ν) n = Pi.single ν 1 := by
      unfold lrCoeff
      rw [← h, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ (by rw [det_kostkaMatrix]; exact isUnit_one), Matrix.vecMul_one]
    rw [h2, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  unfold hall
  simp only [self, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq univ ν, ite_eq_left (mem_univ _)]

/-- **The defining property of the Hall pairing**: `⟨h_γ, s_D⟩` is the number of semistandard
tableaux of shape `D` and content `γ`. -/
theorem hall_line (hD : IsSkew D) (hn : D.card = n) (hS : S ⊆ Ico 1 n) {γ : Fin m → ℕ}
    (hγ : ∑ j, γ j = n) (hc : cutSet γ = S) :
    hall n (lineDiagram n S) D = kostka D γ := by
  obtain ⟨β, -, hβ⟩ := exists_partition_of_composition γ hγ
  unfold hall
  simp only [lrCoeff_line hS hγ hc]
  rw [hβ D hD hn, kostka_eq_sum_lrCoeff D β]
  exact sum_congr rfl fun ν _ => by
    rw [hβ (straight ν) (isSkew_straight ν) (card_straight ν), mul_comm]

/-- **`prop:partition-probes`, the ribbon probe**: `d_D(S) = ⟨s_R, s_D⟩`. -/
theorem hall_ribbon (hD : IsSkew D) (hn : D.card = n) (hS : S ⊆ Ico 1 n) :
    hall n (ribbonDiagram n S) D = descentCount D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  obtain ⟨m, γ, hγ, hc⟩ := exists_composition hS
  have h1 := hall_line hD hn hS hγ hc
  have h2 : hall n (lineDiagram n S) D = ∑ T ∈ S.powerset, hall n (ribbonDiagram n T) D := by
    unfold hall
    simp only [lrCoeff_line_eq_sum_ribbon hS, sum_mul]
    exact sum_comm
  have h3 := kostka_eq_sum_descentCount hD (hγ.trans hn.symm)
  rw [hc] at h3
  rw [h2, h3, Nat.cast_sum, ← add_sum_erase _ _ (mem_powerset_self S),
    ← add_sum_erase _ _ (mem_powerset_self S), ← ssubsets] at h1
  rw [sum_congr rfl fun T hT => ih T (mem_ssubsets.1 hT) ((mem_ssubsets.1 hT).subset.trans hS)]
    at h1
  exact add_right_cancel h1

/-- **`prop:partition-probes`, the module form**: `d_D(S) = dim Hom(S^R, S^D)` when `n!` is
invertible. -/
theorem descentCount_eq_finrank_hom (hD : IsSkew D) (hn : D.card = n) (hS : S ⊆ Ico 1 n)
    (hK : (n.factorial : K) ≠ 0) :
    descentCount D S = Module.finrank K
      (SpechtMod K (ribbonDiagram n S) n →ₗ[K[Perm (Fin n)]] SpechtMod K D n) := by
  have h := hall_eq_finrank_hom (K := K) (isSkew_ribbonDiagram hS) hD (card_ribbonDiagram S) hn
    hK
  rw [hall_ribbon hD hn hS] at h
  exact_mod_cast h

/-- The half turn of the ribbon, with the rows listed from the top, has the same pairing. -/
theorem cellSchur_rotate_ribbon (n : ℕ) (S : Finset ℕ) :
    cellSchur (rotate (ribbonDiagram n S)) = cellSchur (ribbonDiagram n S) :=
  cellSchur_rotate _

/-! ### Minimality -/

/-- The straight skew Schur functions of degree `n` are linearly independent. -/
theorem linearIndependent_straight :
    LinearIndependent ℚ fun ν : n.Partition => cellSchur (straight ν) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have key : Matrix.vecMul a ((kostkaMatrix n).map (Int.cast : ℤ → ℚ)) = 0 := by
    funext β
    have := congrArg (fun p => (evalComplete n (varAlphabet n) p).coeff (expOf (comp β))) ha
    simp only [map_sum, map_smul, map_zero, coeff_sum, coeff_smul,
      coeff_evalComplete (isSkew_straight _), smul_eq_mul, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_zero, Pi.zero_apply] at this
    simpa [Matrix.vecMul, dotProduct, kostkaMatrix] using this
  have det : ((kostkaMatrix n).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    have := (Int.castRingHom ℚ).map_det (kostkaMatrix n)
    rw [det_kostkaMatrix, map_one, RingHom.mapMatrix_apply] at this
    change (1 : ℚ) = ((kostkaMatrix n).map (Int.cast : ℤ → ℚ)).det at this
    rw [← this]
    exact one_ne_zero
  have := Matrix.eq_zero_of_vecMul_eq_zero det key
  exact fun ν => congrFun this ν

/-- The space of symmetric functions of degree `n` spanned by the skew Schur functions. -/
noncomputable def degreeSpace (n : ℕ) : Submodule ℚ Lambda :=
  Submodule.span ℚ (Set.range fun ν : n.Partition => cellSchur (straight ν))

theorem cellSchur_mem_degreeSpace (hD : IsSkew D) (hn : D.card = n) :
    cellSchur D ∈ degreeSpace n := by
  rw [cellSchur_eq_sum_lrCoeff hD hn]
  exact sum_mem fun ν _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, rfl⟩)

theorem finrank_degreeSpace (n : ℕ) :
    Module.finrank ℚ (degreeSpace n) = Fintype.card n.Partition :=
  finrank_span_eq_card linearIndependent_straight

/-- **`prop:partition-probes`, minimality**: a family of linear probes separating the symmetric
functions of degree `n` has at least `p(n)` members. -/
theorem card_partition_le_of_separating {ι : Type*} [Fintype ι]
    (probe : ι → degreeSpace n →ₗ[ℚ] ℚ)
    (sep : ∀ f : degreeSpace n, (∀ i, probe i f = 0) → f = 0) :
    Fintype.card n.Partition ≤ Fintype.card ι := by
  have : FiniteDimensional ℚ (degreeSpace n) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have inj : Function.Injective (LinearMap.pi probe) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun f hf => sep f fun i => congrFun hf i
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_degreeSpace, Module.finrank_fintype_fun_eq_card] at this

end SkewExistenceAyb.Components
