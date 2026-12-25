/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Order.Antidiag.Finsupp
import SkewExistenceAyb.Components.GapCount

/-!
# The series of skew Schur functions by area and number of components

`subsec:component-counts`: if `a_n` is the number of connected skew Schur functions of area `n`,
the skew Schur functions of area `N` with `k` components are counted by the coefficient of
`x^N z^k` in `∏_{n ≥ 1} (1 - z x^n)^{-a_n}`.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {D : Diagram} {N k n : ℕ}

/-- The skew Schur functions of connected diagrams of area `n`. -/
def connectedClasses (n : ℕ) : Set Lambda := cellSchur '' {C | IsShape C ∧ C.card = n}

theorem finite_connectedClasses (n : ℕ) : (connectedClasses n).Finite :=
  ((finite_reduced n).subset fun _ h => ⟨h.1.2, h.2.le⟩).image _

/-- The number `a_n` of connected classes of area `n`. -/
noncomputable def areaCount (n : ℕ) : ℕ := (connectedClasses n).ncard

/-- The connected classes of area `n`, as a finset. -/
noncomputable def classesOf (n : ℕ) : Finset Lambda := (finite_connectedClasses n).toFinset

/-- The skew Schur functions of area `N` with `k` components. -/
def functionsOf (N k : ℕ) : Set Lambda :=
  cellSchur '' {D | IsSkew D ∧ D.card = N ∧ (edgeComponents D).card = k}

/-- The areas determine disjoint families of connected classes. -/
theorem classes_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (classesOf m) (classesOf n) := by
  refine disjoint_left.2 fun f hm hn => h ?_
  rw [classesOf, Set.Finite.mem_toFinset] at hm hn
  obtain ⟨A, ⟨hA, rfl⟩, e⟩ := hm
  obtain ⟨B, ⟨hB, rfl⟩, e'⟩ := hn
  exact card_eq_of_cellSchur_eq hA.1.1 hB.1.1 (e.trans e'.symm)

/-- The multisets of connected classes, `m n` of them of area `n`. -/
noncomputable def classMultisets (N : ℕ) (m : ℕ → ℕ) : Finset (Multiset Lambda) :=
  ((Icc 1 N).pi fun n => (classesOf n).sym (m n)).image fun g =>
    ∑ n ∈ (Icc 1 N).attach, ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda)

theorem filter_classMultiset {m : ℕ → ℕ} {g : ∀ n ∈ Icc 1 N, Sym Lambda (m n)}
    (hg : g ∈ (Icc 1 N).pi fun n => (classesOf n).sym (m n)) {j : ℕ} (hj : j ∈ Icc 1 N) :
    (∑ n ∈ (Icc 1 N).attach, ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda)).filter
        (fun f => f ∈ classesOf j) = (g j hj : Multiset Lambda) := by
  classical
  have mem : ∀ n (hn : n ∈ Icc 1 N), ∀ f ∈ (g n hn : Multiset Lambda), f ∈ classesOf n :=
    fun n hn f hf => mem_sym_iff.1 (mem_pi.1 hg n hn) f hf
  have fs : ∀ (u : Finset (Icc 1 N)) (F : Icc 1 N → Multiset Lambda),
      (∑ c ∈ u, F c).filter (fun f => f ∈ classesOf j)
        = ∑ c ∈ u, (F c).filter fun f => f ∈ classesOf j := by
    intro u F
    induction u using Finset.cons_induction with
    | empty => simp
    | cons c u hc ih => rw [sum_cons, sum_cons, Multiset.filter_add, ih]
  rw [fs, sum_eq_single_of_mem ⟨j, hj⟩ (mem_attach _ _)]
  · exact Multiset.filter_eq_self.2 fun f hf => mem j hj f hf
  · intro c _ hc
    refine Multiset.filter_eq_nil.2 fun f hf h => hc (Subtype.ext ?_)
    by_contra hne
    exact disjoint_left.1 (classes_disjoint hne) (mem c.1 c.2 f hf) h

theorem card_classMultisets (N : ℕ) (m : ℕ → ℕ) :
    (classMultisets N m).card = ∏ n ∈ Icc 1 N, (areaCount n).multichoose (m n) := by
  unfold classMultisets
  rw [card_image_of_injOn, card_pi]
  · refine prod_congr rfl fun n _ => ?_
    rw [card_finsetSym, classesOf, ← Set.ncard_eq_toFinset_card _ (finite_connectedClasses n)]
    rfl
  · intro g hg g' hg' h
    funext j hj
    refine Sym.coe_injective ?_
    simp only at h
    rw [← filter_classMultiset hg hj, ← filter_classMultiset hg' hj, h]

/-- The data of a multiset of connected classes of total area `N` with `k` members. -/
def areaData (N k : ℕ) (M : Multiset Lambda) : Prop :=
  ∃ m : ℕ → ℕ, ∑ n ∈ Icc 1 N, n * m n = N ∧ ∑ n ∈ Icc 1 N, m n = k ∧ M ∈ classMultisets N m

/-- Component functions of a skew diagram of area `N` with `k` components. -/
theorem areaData_componentFunctions (hD : IsSkew D) (hN : D.card = N)
    (hk : (edgeComponents D).card = k) : areaData N k (componentFunctions D) := by
  classical
  set M := componentFunctions D with hM
  set m : ℕ → ℕ := fun n => #((edgeComponents D).filter fun C => C.card = n) with hm
  have area : ∀ C ∈ edgeComponents D, C.card ∈ Icc 1 N := by
    intro C hC
    refine mem_Icc.2 ⟨card_pos.2 (component_nonempty hC), ?_⟩
    exact (card_le_card (component_subset hC)).trans_eq hN
  have mem : ∀ C ∈ edgeComponents D, cellSchur C ∈ classesOf C.card := by
    intro C hC
    have c := isConnectedSkew_component hD hC
    obtain ⟨v, hv⟩ := compress_eq_translate c
    rw [classesOf, Set.Finite.mem_toFinset]
    exact ⟨compress C, ⟨isShape_compress c, by rw [hv, card_translate]⟩, cellSchur_compress c.1⟩
  have total : ∑ n ∈ Icc 1 N, n * m n = N := by
    conv_rhs => rw [← hN, card_eq_sum_edgeComponents (D := D),
      ← sum_fiberwise_of_maps_to area (fun C => C.card)]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_congr rfl (g := fun _ => n) fun C hC => (mem_filter.1 hC).2, sum_const, smul_eq_mul,
      mul_comm]
  have count : ∑ n ∈ Icc 1 N, m n = k := by
    rw [← hk, card_eq_sum_card_fiberwise area]
  set part : ℕ → Multiset Lambda := fun n =>
    ((edgeComponents D).filter fun C => C.card = n).val.map cellSchur with hpart
  have pc : ∀ n, Multiset.card (part n) = m n := fun n => by
    rw [hpart]
    simp only [Multiset.card_map]
    rfl
  have sumpart : M = ∑ n ∈ Icc 1 N, part n := by
    have h := Finset.sum_fiberwise_of_maps_to area (fun C => ({cellSchur C} : Multiset Lambda))
    have e : ∀ s : Finset Diagram, ∑ C ∈ s, ({cellSchur C} : Multiset Lambda)
        = s.val.map cellSchur := fun s => by
      rw [Finset.sum_eq_multiset_sum,
        show (s.val.map fun C => ({cellSchur C} : Multiset Lambda))
          = (s.val.map cellSchur).map fun f => {f} from (Multiset.map_map _ _ _).symm,
        Multiset.sum_map_singleton]
    simp only [e] at h
    exact h.symm
  refine ⟨m, total, count, mem_image.2 ⟨fun n _ => ⟨part n, pc n⟩, ?_, ?_⟩⟩
  · refine mem_pi.2 fun n _ => mem_sym_iff.2 fun f hf => ?_
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.1 hf
    have h := mem_filter.1 hC
    exact h.2 ▸ mem C h.1
  · change (∑ n ∈ (Icc 1 N).attach, part n.1) = M
    rw [sum_attach (Icc 1 N) part, sumpart]

/-- Every such multiset is the component multiset of a skew diagram. -/
theorem exists_diagram_of_areaData {M : Multiset Lambda} (h : areaData N k M) :
    ∃ D : Diagram, IsSkew D ∧ D.card = N ∧ (edgeComponents D).card = k
      ∧ componentFunctions D = M := by
  classical
  obtain ⟨m, total, count, hM⟩ := h
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hM
  set M := ∑ n ∈ (Icc 1 N).attach, ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda) with hMdef
  have shape : ∀ f ∈ M, ∃ C, IsShape C ∧ cellSchur C = f := by
    intro f hf
    obtain ⟨n, -, hn⟩ := Multiset.mem_sum.1 hf
    have := mem_sym_iff.1 (mem_pi.1 hg n.1 n.2) f hn
    rw [classesOf, Set.Finite.mem_toFinset] at this
    obtain ⟨C, ⟨hC, -⟩, e⟩ := this
    exact ⟨C, hC, e⟩
  choose! s hs using shape
  set L := M.toList.map s with hL
  have hLs : ∀ C ∈ L, IsShape C := by
    intro C hC
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hC
    exact (hs f (Multiset.mem_toList.1 hf)).1
  have spec := glueList_spec hLs
  have fns : componentFunctions (glueList L) = M := by
    rw [componentFunctions_glueList hLs, hL, List.map_map]
    conv_rhs => rw [← M.coe_toList]
    congr 1
    conv_rhs => rw [← List.map_id M.toList]
    exact List.map_congr_left fun f hf => (hs f (Multiset.mem_toList.1 hf)).2
  have ncomp : (edgeComponents (glueList L)).card = k := by
    have := congrArg Multiset.card fns
    rw [componentFunctions, Multiset.card_map] at this
    change (edgeComponents (glueList L)).card = _ at this
    rw [this, hMdef, Multiset.card_sum, sum_congr rfl (g := fun n => m n.1)
      fun n _ => (g n.1 n.2).2, sum_attach (Icc 1 N) m, count]
  refine ⟨glueList L, spec.2.1, ?_, ncomp, fns⟩
  have areas : ∀ f ∈ M, ∀ n, f ∈ classesOf n → (s f).card = n := by
    intro f hf n hn
    rw [classesOf, Set.Finite.mem_toFinset] at hn
    obtain ⟨C, ⟨hC, rfl⟩, e⟩ := hn
    exact card_eq_of_cellSchur_eq (hs f hf).1.1.1 hC.1.1 ((hs f hf).2.trans e.symm)
  have sizes : (glueList L).card = (M.map fun f => (s f).card).sum := by
    rw [card_eq_sum_edgeComponents (D := glueList L)]
    have key : ∀ C ∈ edgeComponents (glueList L), C.card = (s (cellSchur C)).card := by
      intro C hC
      have hf : cellSchur C ∈ M := fns ▸ Multiset.mem_map_of_mem _ hC
      exact card_eq_of_cellSchur_eq (isConnectedSkew_component spec.2.1 hC).1
        (hs _ hf).1.1.1 (hs _ hf).2.symm
    rw [sum_congr rfl key, ← fns, componentFunctions, Multiset.map_map]
    rfl
  rw [sizes, hMdef]
  have : ∀ u : Finset (Icc 1 N),
      (Multiset.map (fun f => (s f).card)
        (∑ n ∈ u, ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda))).sum
        = ∑ n ∈ u, (Multiset.map (fun f => (s f).card)
          ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda)).sum := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simp
    | cons c u hc ih => rw [sum_cons, sum_cons, Multiset.map_add, Multiset.sum_add, ih]
  rw [this]
  conv_rhs => rw [← total, ← sum_attach (Icc 1 N) fun n => n * m n]
  refine sum_congr rfl fun n _ => ?_
  have each : ∀ f ∈ ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda), (s f).card = n.1 := by
    intro f hf
    refine areas f ?_ n.1 (mem_sym_iff.1 (mem_pi.1 hg n.1 n.2) f hf)
    exact Multiset.mem_sum.2 ⟨n, mem_attach _ _, hf⟩
  rw [Multiset.map_congr rfl each, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    show Multiset.card ((g n.1 n.2 : Sym Lambda (m n.1)) : Multiset Lambda) = m n.1 from
      (g n.1 n.2).2, mul_comm]

/-- The factor `(1 - z x^n)^{-a}`, a series in `x` with polynomial coefficients in `z`. -/
noncomputable def areaFactor (a n : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun d =>
    if n ∣ d then Polynomial.monomial (d / n) (a.multichoose (d / n) : ℤ) else 0

theorem mk_mul_one_sub_pow {S : Type*} [CommRing S] (z : S) (a n : ℕ) (hn : n ≠ 0) :
    (PowerSeries.mk fun d => if n ∣ d then z ^ (d / n) * (a.multichoose (d / n) : S) else 0)
      * (1 - PowerSeries.C z * PowerSeries.X ^ n) ^ a = 1 := by
  set φ : PowerSeries ℤ →+* PowerSeries S :=
    (PowerSeries.expand (R := S) n hn).toRingHom.comp
      ((PowerSeries.rescale z).comp (PowerSeries.map (Int.castRingHom S))) with hφ
  have eX : φ (1 - PowerSeries.X) = 1 - PowerSeries.C z * PowerSeries.X ^ n := by
    rw [map_sub, map_one, hφ]
    congr 1
    change PowerSeries.expand n hn (PowerSeries.rescale z
      (PowerSeries.map (Int.castRingHom S) PowerSeries.X)) = _
    rw [PowerSeries.map_X, PowerSeries.rescale_X, map_mul, PowerSeries.expand_C,
      PowerSeries.expand_X]
  have eF : φ (PowerSeries.invOneSubPow ℤ a : PowerSeries ℤ)
      = PowerSeries.mk fun d =>
        if n ∣ d then z ^ (d / n) * (a.multichoose (d / n) : S) else 0 := by
    ext d
    change PowerSeries.coeff d (PowerSeries.expand n hn (PowerSeries.rescale z
      (PowerSeries.map (Int.castRingHom S)
        (PowerSeries.invOneSubPow ℤ a : PowerSeries ℤ)))) = _
    rw [PowerSeries.coeff_mk]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
        coeff_invOneSubPow, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn)]
      simp
    · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]
  have inv : (PowerSeries.invOneSubPow ℤ a : PowerSeries ℤ) * (1 - PowerSeries.X) ^ a = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact Units.val_inv _
  have := congrArg φ inv
  rwa [map_mul, map_pow, eF, eX, map_one] at this

/-- `areaFactor a n` is the inverse of `(1 - z x^n)^a`. -/
theorem areaFactor_mul_one_sub (a n : ℕ) (hn : n ≠ 0) :
    areaFactor a n * (1 - PowerSeries.C Polynomial.X * PowerSeries.X ^ n) ^ a = 1 := by
  have : areaFactor a n = PowerSeries.mk fun d =>
      if n ∣ d then Polynomial.X ^ (d / n) * (a.multichoose (d / n) : Polynomial ℤ) else 0 := by
    unfold areaFactor
    congr 1
    funext d
    split_ifs
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, map_natCast]
    · rfl
  rw [this]
  exact mk_mul_one_sub_pow Polynomial.X a n hn

theorem prod_monomial (u : Finset ℕ) (e : ℕ → ℕ) (c : ℕ → ℤ) :
    ∏ n ∈ u, Polynomial.monomial (e n) (c n)
      = Polynomial.monomial (∑ n ∈ u, e n) (∏ n ∈ u, c n) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a u ha ih =>
    rw [prod_cons, sum_cons, prod_cons, ih, Polynomial.monomial_mul_monomial]

/-- **The series by area and number of components**: the number of skew Schur functions of area
`N` with `k` components is the coefficient of `x^N z^k` in `∏_{n ≥ 1} (1 - z x^n)^{-a_n}`. -/
theorem ncard_functionsOf (N k : ℕ) :
    ((functionsOf N k).ncard : ℤ)
      = ((PowerSeries.coeff N) (∏ n ∈ Icc 1 N, areaFactor (areaCount n) n)).coeff k := by
  classical
  set S := Icc 1 N with hS
  -- the multiplicity vectors
  set V : Finset (ℕ →₀ ℕ) := (finsuppAntidiag S N).filter fun d => ∀ n ∈ S, n ∣ d n with hV
  set m : (ℕ →₀ ℕ) → ℕ → ℕ := fun d n => d n / n with hm
  set W := V.filter fun d => ∑ n ∈ S, m d n = k with hW
  have coeff : ((PowerSeries.coeff N) (∏ n ∈ S, areaFactor (areaCount n) n)).coeff k
      = ∑ d ∈ W, ∏ n ∈ S, ((areaCount n).multichoose (m d n) : ℤ) := by
    rw [PowerSeries.coeff_prod, Polynomial.finsetSum_coeff, hW, sum_filter, hV, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    simp only [areaFactor, PowerSeries.coeff_mk]
    split_ifs with h h'
    · rw [prod_congr rfl (g := fun n => Polynomial.monomial (m d n)
        ((areaCount n).multichoose (m d n) : ℤ)) fun n hn => ite_eq_left (h n hn),
        prod_monomial, Polynomial.coeff_monomial, ite_eq_left h']
    · rw [prod_congr rfl (g := fun n => Polynomial.monomial (m d n)
        ((areaCount n).multichoose (m d n) : ℤ)) fun n hn => ite_eq_left (h n hn),
        prod_monomial, Polynomial.coeff_monomial, ite_eq_right h']
    · push Not at h
      obtain ⟨n, hn, hdvd⟩ := h
      rw [prod_eq_zero hn (ite_eq_right hdvd), Polynomial.coeff_zero]
  have image : functionsOf N k
      = (fun M : Multiset Lambda => M.prod) '' (W.biUnion fun d => classMultisets N (m d)) := by
    ext f
    constructor
    · rintro ⟨D, ⟨hD, hN, hk⟩, rfl⟩
      obtain ⟨c, total, count, mem⟩ := areaData_componentFunctions hD hN hk
      refine ⟨componentFunctions D, ?_, (cellSchur_eq_prod_map D).symm⟩
      set d : ℕ →₀ ℕ := Finsupp.onFinset S (fun n => if n ∈ S then n * c n else 0)
        (fun n hn => by
          by_contra h
          exact hn (ite_eq_right h)) with hd
      have dv : ∀ n ∈ S, d n = n * c n := fun n hn => by
        rw [hd, Finsupp.onFinset_apply, ite_eq_left hn]
      have md : ∀ n ∈ S, m d n = c n := fun n hn => by
        simp only [hm, dv n hn]
        exact Nat.mul_div_cancel_left _ (mem_Icc.1 hn).1
      have dW : d ∈ W := by
        rw [hW, mem_filter, hV, mem_filter, mem_finsuppAntidiag]
        refine ⟨⟨⟨(sum_congr rfl dv).trans total, Finsupp.support_onFinset_subset⟩,
          fun n hn => dv n hn ▸ dvd_mul_right _ _⟩, (sum_congr rfl md).trans count⟩
      refine mem_coe.2 (mem_biUnion.2 ⟨d, dW, ?_⟩)
      have : classMultisets N (m d) = classMultisets N c := by
        unfold classMultisets
        have e : ∀ n ∈ Icc 1 N, m d n = c n := md
        have key : ∀ (m₁ m₂ : ℕ → ℕ), (∀ n ∈ Icc 1 N, m₁ n = m₂ n) →
            ((Icc 1 N).pi fun n => (classesOf n).sym (m₁ n)).image (fun g =>
              ∑ n ∈ (Icc 1 N).attach, ((g n.1 n.2 : Sym Lambda (m₁ n.1)) : Multiset Lambda))
            ⊆ ((Icc 1 N).pi fun n => (classesOf n).sym (m₂ n)).image (fun g =>
              ∑ n ∈ (Icc 1 N).attach, ((g n.1 n.2 : Sym Lambda (m₂ n.1)) : Multiset Lambda)) := by
          intro m₁ m₂ h M hM
          obtain ⟨g, hg, rfl⟩ := mem_image.1 hM
          refine mem_image.2 ⟨fun n hn => Sym.cast (h n hn) (g n hn), mem_pi.2 fun n hn => ?_,
            sum_congr rfl fun n _ => Sym.coe_cast ..⟩
          refine mem_sym_iff.2 fun x hx => mem_sym_iff.1 (mem_pi.1 hg n hn) x ?_
          exact (Sym.mem_cast _).1 hx
        exact Finset.Subset.antisymm (key _ _ e) (key _ _ fun n hn => (e n hn).symm)
      rw [this]
      exact mem
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨d, hd, hM'⟩ := mem_biUnion.1 (mem_coe.1 hM)
      rw [hW, mem_filter, hV, mem_filter, mem_finsuppAntidiag] at hd
      obtain ⟨⟨⟨sum, -⟩, dvd⟩, count⟩ := hd
      have total : ∑ n ∈ S, n * m d n = N := by
        rw [← sum]
        exact sum_congr rfl fun n hn => Nat.mul_div_cancel' (dvd n hn)
      obtain ⟨D, hD, hN, hk, e⟩ := exists_diagram_of_areaData
        (N := N) (k := k) ⟨m d, total, count, hM'⟩
      exact ⟨D, ⟨hD, hN, hk⟩, by rw [cellSchur_eq_prod_map]; exact congrArg _ e⟩
  -- distinct multisets give distinct functions
  have data : ∀ M ∈ W.biUnion fun d => classMultisets N (m d),
      ∃ D : Diagram, IsSkew D ∧ componentFunctions D = M := by
    intro M hM
    obtain ⟨d, hd, hM'⟩ := mem_biUnion.1 hM
    rw [hW, mem_filter, hV, mem_filter, mem_finsuppAntidiag] at hd
    obtain ⟨⟨⟨sum, -⟩, dvd⟩, count⟩ := hd
    have total : ∑ n ∈ S, n * m d n = N := by
      rw [← sum]
      exact sum_congr rfl fun n hn => Nat.mul_div_cancel' (dvd n hn)
    obtain ⟨D, hD, -, -, e⟩ := exists_diagram_of_areaData
      (N := N) (k := k) ⟨m d, total, count, hM'⟩
    exact ⟨D, hD, e⟩
  have inj : Set.InjOn (fun M : Multiset Lambda => M.prod)
      (W.biUnion fun d => classMultisets N (m d) : Set (Multiset Lambda)) := by
    intro A hA B hB h
    obtain ⟨D, hD, rfl⟩ := data A (mem_coe.1 hA)
    obtain ⟨E, hE, rfl⟩ := data B (mem_coe.1 hB)
    refine (cellSchur_eq_iff_components hD hE).1 ?_
    rw [cellSchur_eq_prod_map D, cellSchur_eq_prod_map E]
    exact h
  rw [image, inj.ncard_image, Set.ncard_coe_finset, coeff, card_biUnion]
  · push_cast
    exact sum_congr rfl fun d _ => by rw [card_classMultisets N (m d), Nat.cast_prod]
  · intro a ha b hb hab
    refine disjoint_left.2 fun M hMa hMb => hab ?_
    rw [mem_coe, hW, mem_filter, hV, mem_filter, mem_finsuppAntidiag] at ha hb
    have size : ∀ (d : ℕ →₀ ℕ), M ∈ classMultisets N (m d) → ∀ j ∈ S,
        m d j = (M.filter fun f => f ∈ classesOf j).card := by
      intro d hM j hj
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hM
      rw [filter_classMultiset hg hj]
      exact (g j hj).2.symm
    ext n
    by_cases hn : n ∈ S
    · have e := (size a hMa n hn).trans (size b hMb n hn).symm
      have h1 := Nat.mul_div_cancel' (ha.1.2 n hn)
      have h2 := Nat.mul_div_cancel' (hb.1.2 n hn)
      simp only [hm] at e
      rw [← h1, ← h2, e]
    · rw [Finsupp.notMem_support_iff.1 fun h => hn (ha.1.1.2 h),
        Finsupp.notMem_support_iff.1 fun h => hn (hb.1.1.2 h)]

end SkewExistenceAyb.Components
