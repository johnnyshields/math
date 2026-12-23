/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/Cuts.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonCoarsenings.RibbonExpansion
import SkewRibbonCoarsenings.Unsigned

/-!
# Cuts, coarsenings and substitution

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:cuts`
(`eq:inventory`, `eq:cut-product`, `lem:cut-product`, `prop:substitution`).

A ribbon is carried by its weight `n` and cut set `S` (`SkewRibbonCoarsenings.IsCutSet`), or by
its list of parts.  `orderCount S M` is the count `U_F(M)` of distinct orders of the multiset `M`
all of whose proper partial sums lie in `S`.  The inventory formula expresses `G` and the ribbon
Schur function through these counts, summed over the partitions of `n`.  The cut-product formula,
the divisor criterion and the uniqueness of both factors are stated for compositions as lists
and as cut sets.  The list-of-factors layer (`IsFactorList`, `compProd`, `reverseFactors`) carries
products of several factors with individually reversed factors.  Sorry-free.
-/

namespace SkewRibbonAYB

open SkewRibbonCoarsenings Finset

/-! ### Orders of a multiset with proper partial sums among the cuts -/

/-- All proper partial sums of the list `l` lie in `S`. -/
def PartialSumsIn (S : Finset ℕ) (l : List ℕ) : Prop :=
  ∀ j, 0 < j → j < l.length → (l.take j).sum ∈ S

open scoped Classical in
/-- `U_F(M)` of `eq:inventory`: the number of distinct orders of the multiset `M` for which all
proper partial sums lie in the cut set `S`. -/
noncomputable def orderCount (S : Finset ℕ) (M : Multiset ℕ) : ℕ :=
  ((Multiset.lists M).toFinset.filter (PartialSumsIn S)).card

/-- The monomial `h_M = ∏_{j ∈ M} h_j`, with multiplicity. -/
noncomputable def hMon (M : Multiset ℕ) : Lam := (M.map hgen).prod

lemma mem_partsCuts_iff (l : List ℕ) (x : ℕ) :
    x ∈ partsCuts l ↔ ∃ j, 0 < j ∧ j < l.length ∧ (l.take j).sum = x :=
  match l, x with
  | [], x => by simp
  | [a], x => by
    simp only [partsCuts_singleton, Finset.notMem_empty, List.length_singleton, false_iff]
    rintro ⟨j, h1, h2, _⟩; omega
  | a :: b :: l, x => by
    have ih := mem_partsCuts_iff (b :: l)
    rw [partsCuts, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨1, by omega, by simp, by simp⟩
      · obtain ⟨j, hj1, hj2, hj3⟩ := (ih y).mp hy
        exact ⟨j + 1, by omega, by simp at hj2 ⊢; omega, by simp [List.take_succ_cons, hj3]⟩
    · rintro ⟨j, hj1, hj2, hj3⟩
      rcases Nat.lt_or_ge j 2 with h | h
      · have : j = 1 := by omega
        subst this; left; simpa using hj3.symm
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        right
        refine ⟨(b :: l).take k |>.sum, (ih _).mpr ⟨k, by omega, by simp at hj2 ⊢; omega, rfl⟩, ?_⟩
        simpa [List.take_succ_cons] using hj3

/-- The block lengths of the coarsening retaining all cuts of a nonempty list are its entries. -/
lemma gaps_partsCuts (l : List ℕ) (hl : IsParts l) (hne : l ≠ []) :
    gaps l.sum (partsCuts l) = (l : Multiset ℕ) :=
  match l, hl, hne with
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [gaps_empty]
  | a :: b :: l, hl, _ => by
    have hb : IsParts (b :: l) := isParts_tail hl
    have ha : 0 < a := head_pos hl
    have ih := gaps_partsCuts (b :: l) hb (by simp)
    have hc := partsCuts_isCutSet hb
    have hset : partsCuts (a :: b :: l) = ∅ ∪ (partsCuts (b :: l)).image (a + ·) ∪ {a} := by
      rw [partsCuts]; ext x; simp
    have := gaps_glue a (b :: l).sum ∅ (partsCuts (b :: l)) (by simp)
      (sum_pos_of_ne_nil hb (by simp)) (fun x hx => Finset.mem_Ioo.mp (hc hx))
    rw [← hset, gaps_empty, ih] at this
    rw [List.sum_cons (a := a) (l := b :: l), this]
    simp

lemma partialSumsIn_iff {S : Finset ℕ} {l : List ℕ} : PartialSumsIn S l ↔ partsCuts l ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨j, h1, h2, rfl⟩ := (mem_partsCuts_iff l x).mp hx
    exact h j h1 h2
  · intro h j h1 h2
    exact h ((mem_partsCuts_iff l _).mpr ⟨j, h1, h2, rfl⟩)

open scoped Classical in
/-- The partition of `n` given by the block lengths of the coarsening retaining `T`. -/
noncomputable def gapsPartition {n : ℕ} (hn : 0 < n) (T : Finset ℕ) : Nat.Partition n :=
  if h : IsCutSet n T then ⟨gaps n T, fun {i} hi => gaps_pos hn h i hi, sum_gaps h⟩
  else Nat.Partition.indiscrete n

lemma gapsPartition_parts {n : ℕ} (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) :
    (gapsPartition hn T).parts = gaps n T := by
  simp [gapsPartition, hT]

/-- The coarsening multiplicity `m_F(M)` is the order count `U_F(M)`. -/
theorem mult_eq_orderCount {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S)
    (p : Nat.Partition n) : mult n S p.parts = orderCount S p.parts := by
  classical
  unfold mult orderCount
  apply Finset.card_nbij' (fun T => cutsParts n T) (fun l => partsCuts l)
  · intro T hT
    have hT' : IsCutSet n T :=
      fun x hx => hS ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hx)
    obtain ⟨h1, h2, h3⟩ := cutsParts_spec hT'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Multiset.mem_toFinset,
      Multiset.mem_lists_iff]
    refine ⟨?_, ?_⟩
    · have := gaps_partsCuts _ h1 (by
        intro h; rw [h] at h2; simp at h2; omega)
      rw [h2, h3] at this
      rw [← (Finset.mem_filter.mp hT).2, this]; rfl
    · rw [partialSumsIn_iff, h3]
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  · intro l hl
    rw [Finset.mem_coe] at hl
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff] at hl
    obtain ⟨hl1, hl2⟩ := hl
    have hpos : IsParts l := fun a ha => p.parts_pos (by rw [hl1]; simpa using ha)
    have hsum : l.sum = n := by rw [← p.parts_sum, hl1]; rfl
    have hne : l ≠ [] := by rintro rfl; simp at hsum; omega
    rw [Finset.mem_coe]
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨partialSumsIn_iff.mp hl2, ?_⟩
    have := gaps_partsCuts l hpos hne
    rw [hsum] at this
    rw [this, hl1]; rfl
  · intro T hT
    have hT' : IsCutSet n T :=
      fun x hx => hS ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hx)
    exact (cutsParts_spec hT').2.2
  · intro l hl
    rw [Finset.mem_coe] at hl
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_lists_iff] at hl
    have hpos : IsParts l := fun a ha => p.parts_pos (by rw [hl.1]; simpa using ha)
    have hsum : l.sum = n := by rw [← p.parts_sum, hl.1]; rfl
    have hc : IsCutSet n (partsCuts l) := by rw [← hsum]; exact partsCuts_isCutSet hpos
    obtain ⟨h1, h2, h3⟩ := cutsParts_spec hc
    exact partsCuts_injective h1 hpos (by rw [h2, hsum]) h3

/-- Summing a function of the coarsening block lengths over all retained-cut sets, grouped by the
resulting partition of `n`. -/
theorem sum_powerset_gaps {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S)
    {R : Type*} [AddCommMonoid R] (f : Multiset ℕ → R) :
    ∑ T ∈ S.powerset, f (gaps n T)
      = ∑ p : Nat.Partition n, orderCount S p.parts • f p.parts := by
  classical
  have hT' : ∀ T ∈ S.powerset, IsCutSet n T := fun T hT x hx =>
    hS ((Finset.mem_powerset.mp hT) hx)
  have hmaps : ∀ T ∈ S.powerset, gapsPartition hn T ∈ (Finset.univ : Finset (Nat.Partition n)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hfib : ∀ T ∈ S.powerset.filter (fun T => gapsPartition hn T = p),
      f (gaps n T) = f p.parts := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
    rw [← gapsPartition_parts hn (hT' T hT1), hT2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, ← mult_eq_orderCount hn hS p, mult]
  congr 2
  apply Finset.filter_congr
  intro T hT
  constructor
  · intro h; rw [← gapsPartition_parts hn (hT' T hT), h]
  · intro h
    apply Nat.Partition.ext
    rw [gapsPartition_parts hn (hT' T hT), h]

/-- `eq:inventory`, second formula: `G_F = ∑_M U_F(M) h_M`, the sum over the multisets `M` of
positive integers of total `N` (the partitions of `N`). -/
theorem G_eq_sum_orderCount {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S) :
    G n S = ∑ p : Nat.Partition n, (orderCount S p.parts : Lam) * hMon p.parts := by
  have := sum_powerset_gaps hn hS hMon
  rw [G]
  simp only [hMon] at this ⊢
  rw [this]
  simp [nsmul_eq_mul]

lemma orderCount_ne_zero_card_le {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S)
    (p : Nat.Partition n) (h : orderCount S p.parts ≠ 0) : Multiset.card p.parts ≤ S.card + 1 := by
  rw [← mult_eq_orderCount hn hS p] at h
  unfold mult at h
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hT1, hT2⟩ := Finset.mem_filter.mp hT
  have hTS := Finset.mem_powerset.mp hT1
  have := card_gaps (n := n) (T := T) (fun x hx => hS (hTS hx))
  rw [hT2] at this
  have := Finset.card_le_card hTS
  omega

/-- `eq:inventory`, first formula: `s_F = ∑_M (-1)^{k+1-|M|} U_F(M) h_M`, where `k = |C_F|` is the
number of cuts and `|M|` the number of parts. -/
theorem ribbon_eq_sum_orderCount {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S) :
    ribbon n S = ∑ p : Nat.Partition n,
      (-1 : Lam) ^ (S.card + 1 - Multiset.card p.parts) *
        ((orderCount S p.parts : Lam) * hMon p.parts) := by
  rw [ribbon_expansion hn hS, G_eq_sum_orderCount hn hS, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : orderCount S p.parts = 0
  · simp [h0]
  have hle := orderCount_ne_zero_card_le hn hS p h0
  have hp : ∀ x ∈ p.parts, 0 < x := fun x hx => p.parts_pos hx
  have hneg : negH (hMon p.parts) = (-1 : Lam) ^ (Multiset.card p.parts) * hMon p.parts :=
    negH_prod_hgen _ hp
  rw [map_mul, map_natCast, hneg]
  have : (-1 : Lam) ^ (S.card + 1 - Multiset.card p.parts) * (-1) ^ (Multiset.card p.parts)
      = (-1) ^ (S.card + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [← this]
  have h2 : ((-1 : Lam) ^ (Multiset.card p.parts)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  calc (-1 : Lam) ^ (S.card + 1 - Multiset.card p.parts) * (-1) ^ Multiset.card p.parts *
        ((orderCount S p.parts : Lam) * ((-1) ^ Multiset.card p.parts * hMon p.parts))
      = (-1 : Lam) ^ (S.card + 1 - Multiset.card p.parts) *
        (((-1) ^ Multiset.card p.parts) ^ 2) *
          ((orderCount S p.parts : Lam) * hMon p.parts) := by ring
    _ = _ := by rw [h2]; ring

/-- Equality of ribbon Schur functions is equivalent to equality of the unsigned inventories
(the `h_j` are algebraically independent; `eq:inventory`). -/
theorem schur_eq_iff_G_eq {n : ℕ} (hn : 0 < n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') : ribbon n S = ribbon n S' ↔ G n S = G n S' :=
  ribbon_eq_iff hn hS hS'

/-- Reversing all orders proves `G_{F*} = G_F` (`eq:inventory`). -/
theorem G_rev (n : ℕ) {S : Finset ℕ} (hS : IsCutSet n S) : G n (revCuts n S) = G n S :=
  G_revCuts n S hS

/-! ### `lem:cut-product` -/

/-- `eq:cut-product` as a statement about the cut set of a product of lists of parts:
`C_{δ∘ε} = d C_δ ∪ ⋃_{0 ≤ j < |δ|} (j d + C_ε)` with `d = |ε|`. -/
theorem cut_product {δ ε : List ℕ} (hδ : IsParts δ) (hε : ε ≠ []) :
    partsCuts (compose δ ε) = (partsCuts δ).image (ε.sum * ·) ∪
      (Finset.range δ.sum).biUnion fun j => (partsCuts ε).image (j * ε.sum + ·) :=
  composition_cuts hδ hε

/-- `eq:cut-product` in cut-set form (the definition of `compCuts`). -/
theorem cut_product_cuts (m : ℕ) (A : Finset ℕ) (p : ℕ) (E : Finset ℕ) :
    compCuts m A p E = A.image (p * ·) ∪ (Finset.range m).biUnion fun j => E.image (j * p + ·) :=
  rfl

/-- `lem:cut-product`, associativity of `∘` (cut-set form). -/
theorem compCuts_assoc' (m : ℕ) (A : Finset ℕ) (p : ℕ) (E : Finset ℕ) (q : ℕ) (F : Finset ℕ) :
    compCuts (m * p) (compCuts m A p E) q F = compCuts m A (p * q) (compCuts p E q F) :=
  compCuts_assoc m A p E q F

/-- `lem:cut-product`, associativity of `∘` (list form). -/
theorem compose_assoc' {α β γ : List ℕ} (hα : IsParts α) (hβ : IsParts β) (hγ : IsParts γ) :
    compose (compose α β) γ = compose α (compose β γ) :=
  compose_assoc hα hβ hγ

/-- `lem:cut-product`, `(δ∘ε)* = δ* ∘ ε*` (cut-set form). -/
theorem revCuts_compCuts' (m : ℕ) (A : Finset ℕ) (p : ℕ) (E : Finset ℕ)
    (hA : IsCutSet m A) (hE : IsCutSet p E) :
    revCuts (m * p) (compCuts m A p E) = compCuts m (revCuts m A) p (revCuts p E) :=
  revCuts_compCuts m A p E hA hE

/-- `lem:cut-product`, `(δ∘ε)* = δ* ∘ ε*` (list form). -/
theorem compose_reverse' {δ ε : List ℕ} (hδ : IsParts δ) (hε : IsParts ε) :
    (compose δ ε).reverse = compose δ.reverse ε.reverse :=
  compose_reverse hδ hε

/-- The cuts of a cut word are constant on each nonzero residue class modulo `d`: two interior
positions congruent modulo `d`, not divisible by `d`, are both cuts or both not. -/
def ConstantOnClasses (n : ℕ) (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x y, 0 < x → x < n → 0 < y → y < n → x % d = y % d → x % d ≠ 0 → (x ∈ S ↔ y ∈ S)

/-- Constant on nonzero residue classes is the off-grid periodicity of the sibling library. -/
theorem constantOnClasses_iff {n : ℕ} {S : Finset ℕ} {d : ℕ} (hd : 0 < d) :
    ConstantOnClasses n S d ↔ OffGridPeriodic n S d := by
  constructor
  · intro h x hx hnd
    have hxd : ¬ d ∣ x := hnd
    refine h x (x + d) ?_ (by omega) (by omega) hx ?_ ?_
    · rcases Nat.eq_zero_or_pos x with rfl | hpos
      · exact absurd (dvd_zero d) hxd
      · exact hpos
    · simp
    · exact fun h0 => hxd (Nat.dvd_of_mod_eq_zero h0)
  · intro hper x y hx0 hxn hy0 hyn hxy hne
    have hx' : ¬ d ∣ x := fun h => hne (Nat.mod_eq_zero_of_dvd h)
    have hy' : ¬ d ∣ y := fun h => hne (hxy ▸ Nat.mod_eq_zero_of_dvd h)
    rw [mem_iff_mod_of_periodic hd hper x hxn hx', mem_iff_mod_of_periodic hd hper y hyn hy', hxy]

/-- `lem:cut-product`, divisor criterion (cut-set form): a divisor `d` of `N` is an inner weight
of the cut word `S` of weight `N` (`S = C_δ ∘ C_ε` with `|ε| = d`) precisely when its cuts are
constant on each nonzero residue class modulo `d`. -/
theorem inner_weight_iff {n d : ℕ} {S : Finset ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hS : IsCutSet n S) :
    (∃ A E, IsCutSet (n / d) A ∧ IsCutSet d E ∧ S = compCuts (n / d) A d E) ↔
      ConstantOnClasses n S d := by
  rw [constantOnClasses_iff hd]
  exact literal_factor_iff hd hdn hS

/-- `lem:cut-product`, divisor criterion (list form). -/
theorem inner_weight_parts_iff {β : List ℕ} {d : ℕ} (hβ : IsParts β) (hd : 0 < d)
    (hdn : d ∣ β.sum) :
    (∃ δ ε : List ℕ, IsParts δ ∧ IsParts ε ∧ ε.sum = d ∧ β = compose δ ε) ↔
      ConstantOnClasses β.sum (partsCuts β) d := by
  rw [constantOnClasses_iff hd]
  exact literal_factor_parts_iff hβ hd hdn

/-- `lem:cut-product`, uniqueness of both factors at weight `d` (cut-set form). -/
theorem inner_weight_unique {m p : ℕ} {S A E A' E' : Finset ℕ} (hp : 0 < p) (hm : 0 < m)
    (hA : IsCutSet m A) (hE : IsCutSet p E) (hA' : IsCutSet m A') (hE' : IsCutSet p E')
    (hS : S = compCuts m A p E) (hS' : S = compCuts m A' p E') : A = A' ∧ E = E' := by
  obtain ⟨h1, h2⟩ := literal_factor_unique hp hm hA hE hS
  obtain ⟨h1', h2'⟩ := literal_factor_unique hp hm hA' hE' hS'
  exact ⟨h2.trans h2'.symm, h1.trans h1'.symm⟩

/-- `lem:cut-product`, uniqueness of both factors at weight `d` (list form). -/
theorem inner_weight_parts_unique {δ ε δ' ε' : List ℕ} (hδ : IsParts δ) (hε : IsParts ε)
    (hδ' : IsParts δ') (hε' : IsParts ε') (hδne : δ ≠ []) (hεne : ε ≠ [])
    (hp : ε.sum = ε'.sum) (h : compose δ ε = compose δ' ε') : δ = δ' ∧ ε = ε' :=
  literal_factor_parts_unique hδ hε hδ' hε' hδne hεne hp h

/-! ### `prop:substitution` -/

/-- `prop:substitution`, `G_{δ∘ε} = Ψ_ε(G_δ)` (cut-set form). -/
theorem G_compCuts {m p : ℕ} {A E : Finset ℕ} (hp : 0 < p) (hA : IsCutSet m A) (hE : IsCutSet p E) :
    G (m * p) (compCuts m A p E) = Psi p E (G m A) :=
  (Psi_G p E hp hE m A hA).symm

/-- `prop:substitution`, `Ψ_{δ∘ε} = Ψ_ε Ψ_δ` (cut-set form). -/
theorem Psi_compCuts' {m p : ℕ} {A E : Finset ℕ} (hp : 0 < p) (hA : IsCutSet m A)
    (hE : IsCutSet p E) : Psi (m * p) (compCuts m A p E) = (Psi p E).comp (Psi m A) :=
  Psi_compCuts hp hA hE

/-- `prop:substitution`, `Ψ_{ε*} = Ψ_ε` (cut-set form). -/
theorem Psi_revCuts' {n : ℕ} {E : Finset ℕ} (hE : IsCutSet n E) :
    Psi n (revCuts n E) = Psi n E :=
  Psi_revCuts hE

/-- `prop:substitution`, `G_{δ∘ε} = Ψ_ε(G_δ)` (list form). -/
theorem Gparts_compose {δ ε : List ℕ} (hδ : IsParts δ) (hε : IsParts ε) (hε0 : ε ≠ []) :
    Gparts (compose δ ε) = PsiParts ε (Gparts δ) :=
  (PsiParts_Gparts hδ hε hε0).symm

/-- `prop:substitution`, `Ψ_{δ∘ε} = Ψ_ε Ψ_δ` (list form). -/
theorem PsiParts_compose' {δ ε : List ℕ} (hδ : IsParts δ) (hε : IsParts ε) (hε0 : ε ≠ []) :
    PsiParts (compose δ ε) = (PsiParts ε).comp (PsiParts δ) :=
  PsiParts_compose hδ hε hε0

/-- `prop:substitution`, `Ψ_{ε*} = Ψ_ε` (list form). -/
theorem PsiParts_reverse' {ε : List ℕ} (hε : IsParts ε) : PsiParts ε.reverse = PsiParts ε :=
  PsiParts_reverse hε

/-! ### Lists of factors -/

/-- A list of factors: every factor is a nonempty list of positive parts. -/
def IsFactorList (αs : List (List ℕ)) : Prop := ∀ α ∈ αs, IsParts α ∧ α ≠ []

/-- Reverse the factors flagged `true` (`α₁^{s₁}, …, α_r^{s_r}`). -/
def reverseFactors (fl : List Bool) (αs : List (List ℕ)) : List (List ℕ) :=
  List.zipWith revIf fl αs

lemma isFactorList_nil : IsFactorList [] := fun _ h => by simp at h

lemma isFactorList_cons {α : List ℕ} {αs : List (List ℕ)} :
    IsFactorList (α :: αs) ↔ (IsParts α ∧ α ≠ []) ∧ IsFactorList αs := by
  constructor
  · intro h; exact ⟨h α (by simp), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

lemma isFactorList_reverseFactors {fl : List Bool} {αs : List (List ℕ)} (h : IsFactorList αs) :
    IsFactorList (reverseFactors fl αs) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [reverseFactors, List.getElem_zipWith]
  have hi' : i < αs.length := by simp [reverseFactors] at hi; omega
  have := h (αs[i]) (List.getElem_mem _)
  exact ⟨isParts_revIf this.1, revIf_ne_nil this.2⟩

lemma isParts_compProd' {αs : List (List ℕ)} (h : IsFactorList αs) :
    IsParts (compProd αs) ∧ compProd αs ≠ [] :=
  isParts_compProd αs h

/-- The weight of a product is the product of the weights. -/
theorem sum_compProd (αs : List (List ℕ)) : (compProd αs).sum = (αs.map List.sum).prod := by
  induction αs with
  | nil => simp [compProd]
  | cons α αs ih => rw [compProd, sum_compose, ih]; simp

theorem sum_compProd_reverseFactors {fl : List Bool} {αs : List (List ℕ)}
    (hlen : fl.length = αs.length) :
    (compProd (reverseFactors fl αs)).sum = (compProd αs).sum := by
  rw [sum_compProd, sum_compProd]
  congr 1
  induction fl generalizing αs with
  | nil =>
    have : αs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst this; rfl
  | cons b fl ih =>
    cases αs with
    | nil => simp at hlen
    | cons α αs =>
      simp only [reverseFactors, List.zipWith_cons_cons, List.map_cons] at ih ⊢
      rw [ih (by simpa using hlen)]
      cases b <;> simp [revIf]

/-- `prop:substitution`, last assertion: reversing individual factors in a product preserves the
ribbon Schur function. -/
theorem ribbonParts_compProd_reverseFactors {αs : List (List ℕ)} (hα : IsFactorList αs)
    {fl : List Bool} (hlen : fl.length = αs.length) :
    ribbonParts (compProd (reverseFactors fl αs)) = ribbonParts (compProd αs) := by
  obtain ⟨h1, h2⟩ := isParts_compProd' hα
  obtain ⟨h3, h4⟩ := isParts_compProd' (isFactorList_reverseFactors (fl := fl) hα)
  rw [ribbonParts_eq_iff h3 h1 h4 (sum_compProd_reverseFactors hlen)]
  exact reversal_suffices αs hα fl hlen

/-- `prop:substitution`, last assertion, unsigned form: `G` of a product is unchanged under
reversal of individual factors. -/
theorem Gparts_compProd_reverseFactors {αs : List (List ℕ)} (hα : IsFactorList αs)
    {fl : List Bool} (hlen : fl.length = αs.length) :
    Gparts (compProd (reverseFactors fl αs)) = Gparts (compProd αs) :=
  reversal_suffices αs hα fl hlen

/-- Reversing individual factors in a product of two ribbons with the same factor list preserves
the ribbon Schur function, together with the substitution map. -/
theorem PsiParts_compProd_reverseFactors {αs : List (List ℕ)} (hα : IsFactorList αs)
    {fl : List Bool} (hlen : fl.length = αs.length) :
    PsiParts (compProd (reverseFactors fl αs)) = PsiParts (compProd αs) :=
  PsiParts_compProd_revIf αs hα fl hlen

end SkewRibbonAYB
