/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SkewExistenceAyb.Components.Factorization

/-!
# Littlewood--Richardson multiplicities and partition probes

The straight skew Schur functions `s_ν`, `ν ⊢ n`, have a unitriangular Kostka matrix, and every
skew Schur function of area `n` is an integer combination of them in exactly one way.  The
coefficients `lrCoeff D ν` are the Littlewood--Richardson multiplicities of
`thm:specht-descents`.  The exact descent-set counts at the cut sets of partitions already
determine `s_D` (`prop:partition-probes`).
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing MvPolynomial

variable {D E : Diagram} {n : ℕ}

/-! ### Symmetry and independence of empty letters -/

/-- The content counts are symmetric in the letters. -/
theorem kostka_comp_perm (hD : IsSkew D) {N : ℕ} (γ : Fin N → ℕ) (σ : Equiv.Perm (Fin N)) :
    kostka D (γ ∘ σ) = kostka D γ := by
  have hrename : ∀ p : Lambda, rename σ.symm (evalComplete N (varAlphabet N) p)
      = evalComplete N (varAlphabet N) p := by
    have : (rename σ.symm).comp (evalComplete N (varAlphabet N))
        = evalComplete N (varAlphabet N) := by
      refine MvPolynomial.algHom_ext fun k => ?_
      have e : evalComplete N (varAlphabet N) (X k) = hsymm (Fin N) ℚ k := by
        rw [← hPos_pnat, evalComplete_hPos, completeHom_varAlphabet]
      rw [AlgHom.comp_apply, e, rename_hsymm]
    exact fun p => AlgHom.congr_fun this p
  have h := hrename (cellSchur D)
  rw [evalComplete_cellSchur hD] at h
  have h2 := congrArg (fun p => p.coeff (Finsupp.mapDomain σ.symm (expOf γ))) h
  rw [coeff_rename_mapDomain _ σ.symm.injective, coeff_genPoly] at h2
  have : Finsupp.mapDomain σ.symm (expOf γ) = expOf (γ ∘ σ) := by
    ext i
    have := Finsupp.mapDomain_apply_of_injective σ.symm.injective (expOf γ) (σ i)
    rw [Equiv.symm_apply_apply] at this
    rw [this]
    rfl
  rw [this, coeff_genPoly] at h2
  exact_mod_cast h2.symm

/-- The content counts of compositions with the same partial sums agree. -/
theorem kostka_congr_cutSet (hD : IsSkew D) {m m' : ℕ} {γ : Fin m → ℕ} {γ' : Fin m' → ℕ}
    (h : ∑ j, γ j = D.card) (h' : ∑ j, γ' j = D.card) (hc : cutSet γ = cutSet γ') :
    kostka D γ = kostka D γ' := by
  rw [kostka_eq_sum_descentCount hD h, kostka_eq_sum_descentCount hD h', hc]

/-! ### Partitions -/

/-- The `i`-th part of a partition, the parts in decreasing order. -/
def part (β : n.Partition) (i : ℕ) : ℕ := (β.parts.sort (· ≥ ·)).getD i 0

/-- The composition of `n` letters listing the parts of `β`. -/
def comp (β : n.Partition) : Fin n → ℕ := fun i => part β i

theorem length_sort_le (β : n.Partition) : (β.parts.sort (· ≥ ·)).length ≤ n := by
  have h : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have := h a List.mem_cons_self
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.sum_cons]
      omega
  refine (h _ fun x hx => β.parts_pos (by simpa using hx)).trans_eq ?_
  rw [← Multiset.sum_coe, Multiset.sort_eq, β.parts_sum]

theorem part_of_le (β : n.Partition) {i : ℕ} (hi : n ≤ i) : part β i = 0 :=
  List.getD_eq_default _ _ ((length_sort_le β).trans hi)

theorem part_antitone (β : n.Partition) : Antitone (part β) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  by_cases hj : j < (β.parts.sort (· ≥ ·)).length
  · rw [part, part, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hij.trans hj)]
    exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort β.parts (· ≥ ·)) i j
      (hij.trans hj) hj hij
  · rw [part, List.getD_eq_default _ _ (not_lt.1 hj)]
    exact Nat.zero_le _

theorem sum_range_part (β : n.Partition) : ∑ i ∈ range n, part β i = n := by
  have h : ∀ (l : List ℕ) (k : ℕ), l.length ≤ k → ∑ i ∈ range k, l.getD i 0 = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      rw [sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
      rw [ih k (by simpa using hk), add_comm]
  unfold part
  rw [h _ _ (length_sort_le β), ← Multiset.sum_coe, Multiset.sort_eq, β.parts_sum]

theorem sum_comp (β : n.Partition) : ∑ i, comp β i = n := by
  unfold comp
  rw [Fin.sum_univ_eq_sum_range (part β), sum_range_part]

/-- A partition is determined by its parts. -/
theorem part_injective : Function.Injective (part (n := n)) := by
  intro β β' h
  have key : ∀ β : n.Partition,
      β.parts = ((List.ofFn (comp β) : List ℕ) : Multiset ℕ).filter (0 < ·) := by
    intro β
    have e : ∀ (l : List ℕ) (k : ℕ), l.length ≤ k → (∀ x ∈ l, 0 < x) →
        (List.ofFn fun i : Fin k => l.getD i 0).filter (fun x => decide (0 < x)) = l := by
      intro l
      induction l with
      | nil =>
        intro k _ _
        exact List.filter_eq_nil_iff.2 fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          simp
      | cons a l ih =>
        intro k hk hpos
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
        rw [List.ofFn_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [List.filter_cons_of_pos (by simpa using hpos a List.mem_cons_self),
          ih k (by simpa using hk) fun x hx => hpos x (List.mem_cons_of_mem _ hx)]
    have := e (β.parts.sort (· ≥ ·)) n (length_sort_le β)
      (fun x hx => β.parts_pos (by simpa using hx))
    rw [Multiset.filter_coe]
    change β.parts = ((List.filter (fun x => decide (0 < x))
      (List.ofFn fun i : Fin n => (β.parts.sort (· ≥ ·)).getD i 0) : List ℕ) : Multiset ℕ)
    rw [this, Multiset.sort_eq]
  have : comp β = comp β' := funext fun i => congrFun h i
  exact Nat.Partition.ext (by rw [key β, key β', this])

/-- The partial sums of `comp β`. -/
theorem psum_comp (β : n.Partition) (k : ℕ) : psum (comp β) k = ∑ i ∈ range k, part β i := by
  have h : ∀ k, ∑ i ∈ range k, part β i = ∑ i ∈ range (min k n), part β i := by
    intro k
    refine (sum_subset (range_mono (min_le_left _ _)) fun i hi h => part_of_le β ?_).symm
    simp only [mem_range] at hi h
    omega
  rw [h, psum]
  refine sum_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun a _ b _ e => Fin.ext e)
    (fun b hb => ?_) fun _ _ => rfl
  · simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_range]
    have := i.2
    omega
  · simp only [mem_range] at hb
    exact ⟨⟨b, by omega⟩, by simp only [mem_filter, mem_univ, true_and]; omega, rfl⟩

/-- A composition with `p` nonzero parts has `p - 1` proper partial sums. -/
theorem card_cutSet {m : ℕ} (γ : Fin m → ℕ) : (cutSet γ).card = #{j | 0 < γ j} - 1 := by
  set P : Finset (Fin m) := {j | 0 < γ j} with hP
  have le_top : ∀ j : Fin m, psum γ (j + 1) ≤ ∑ j, γ j := fun j =>
    psum_top γ ▸ psum_mono γ (by have := j.2; omega)
  have inj : Set.InjOn (fun j : Fin m => psum γ j) P := by
    have key : ∀ a ∈ P, ∀ b : Fin m, (a : ℕ) < b → psum γ a < psum γ b := by
      intro a ha b h
      have h1 := psum_succ γ a
      have h2 := psum_mono γ (show (a : ℕ) + 1 ≤ b by omega)
      have h3 : 0 < γ a := (mem_filter.1 ha).2
      omega
    intro a ha b hb h
    simp only at h
    rcases lt_trichotomy (a : ℕ) b with c | c | c
    · exact absurd h (key a ha b c).ne
    · exact Fin.ext c
    · exact absurd h (key b hb a c).ne'
  have e : cutSet γ = (P.image fun j : Fin m => psum γ j).erase 0 := by
    ext c
    rw [mem_erase, mem_image]
    constructor
    · intro hc
      obtain ⟨hmem, h0, h1⟩ := mem_filter.1 hc
      obtain ⟨k, -, hk⟩ := mem_image.1 hmem
      obtain ⟨j, hj⟩ : ∃ j : Fin m, blk γ c = j := ⟨⟨_, blk_lt γ h1⟩, rfl⟩
      obtain ⟨a, b⟩ := (blk_eq_iff γ j).1 hj
      have hs := psum_succ γ j
      refine ⟨by omega, j, mem_filter.2 ⟨mem_univ _, by omega⟩, le_antisymm a ?_⟩
      have : k ≤ (j : ℕ) := by
        by_contra h
        have := psum_mono γ (show (j : ℕ) + 1 ≤ k by omega)
        omega
      exact hk ▸ psum_mono γ this
    · rintro ⟨h0, j, hj, rfl⟩
      have h1 := psum_succ γ j
      have h2 := le_top j
      have h3 : 0 < γ j := (mem_filter.1 hj).2
      refine mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by have := j.2; omega), rfl⟩,
        Nat.pos_of_ne_zero h0, by omega⟩
  rw [e]
  rcases P.eq_empty_or_nonempty with h | h
  · simp [h]
  have h0 : 0 ∈ P.image fun j : Fin m => psum γ j := by
    refine mem_image.2 ⟨P.min' h, min'_mem _ _, ?_⟩
    unfold psum
    refine sum_eq_zero fun j hj => ?_
    rw [mem_filter] at hj
    by_contra hc
    have : P.min' h ≤ j :=
      P.min'_le j (by rw [hP, mem_filter]; exact ⟨mem_univ _, Nat.pos_of_ne_zero hc⟩)
    exact absurd hj.2 (not_lt.2 (Fin.le_def.1 this))
  rw [card_erase_of_mem h0, card_image_of_injOn inj]

/-- Every composition of `n` rearranges, without changing content counts or the number of cuts,
to a partition. -/
theorem exists_partition_of_composition {N : ℕ} (γ : Fin N → ℕ) (hγ : ∑ j, γ j = n) :
    ∃ β : n.Partition, (cutSet (comp β)).card = (cutSet γ).card ∧
      ∀ F : Diagram, IsSkew F → F.card = n → kostka F γ = kostka F (comp β) := by
  set σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort γ) with hσ
  set δ := γ ∘ σ with hδ
  have hanti : Antitone δ := by
    intro i j h
    exact Tuple.monotone_sort γ (Fin.rev_le_rev.2 h)
  have hδsum : ∑ j, δ j = n := by rw [← hγ]; exact Equiv.sum_comp σ γ
  set l : List ℕ := (List.ofFn δ).filter (fun x => decide (0 < x)) with hl
  have hsum : ∀ l : List ℕ, (l.filter fun x => decide (0 < x)).sum = l.sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simpa using ih
      · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons, List.sum_cons, ih]
  set β : n.Partition :=
    { parts := (l : Multiset ℕ)
      parts_pos := fun h => by
        simpa using (List.mem_filter.1 (Multiset.mem_coe.1 h)).2
      parts_sum := by rw [Multiset.sum_coe, hl, hsum, List.sum_ofFn, hδsum] } with hβ
  have hsorted : β.parts.sort (· ≥ ·) = l := by
    change Multiset.sort (l : Multiset ℕ) (· ≥ ·) = l
    rw [Multiset.coe_sort]
    refine List.mergeSort_eq_self _ (List.Pairwise.filter _ ?_)
    rw [List.pairwise_ofFn]
    exact fun i j h => hanti h.le
  -- the parts are the entries of `δ` followed by zeros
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
  have hpart : ∀ i, part β i = (List.ofFn δ).getD i 0 := by
    intro i
    rw [part, hsorted, hl]
    exact getD _ (by rw [List.pairwise_ofFn]; exact fun i j h => hanti h.le) i
  have hpsum : ∀ k, psum (comp β) k = psum δ k := by
    intro k
    rw [psum_comp, sum_congr rfl fun i _ => hpart i]
    induction k with
    | zero => rw [psum_zero]; simp
    | succ k ih =>
      rw [sum_range_succ, ih]
      by_cases hk : k < N
      · rw [psum_succ δ ⟨k, hk⟩, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
      · rw [List.getD_eq_default _ _ (by simpa using not_lt.1 hk), add_zero]
        unfold psum
        refine sum_congr (filter_congr fun j _ => ?_) fun _ _ => rfl
        have := j.2
        omega
  have hcut : cutSet δ = cutSet (comp β) := by
    have range : ∀ {m m' : ℕ} (a : Fin m → ℕ) (b : Fin m' → ℕ), (∀ k, psum a k = psum b k) →
        ∑ j, a j = ∑ j, b j → cutSet a ⊆ cutSet b := by
      intro m m' a b h e c hc
      obtain ⟨hmem, h0, h1⟩ := mem_filter.1 hc
      obtain ⟨k, -, rfl⟩ := mem_image.1 hmem
      refine mem_filter.2 ⟨mem_image.2 ?_, h0, e ▸ h1⟩
      by_cases hk : k ≤ m'
      · exact ⟨k, mem_range.2 (by omega), (h k).symm⟩
      · exfalso
        have h2 : psum b k = ∑ j, b j := by
          unfold psum
          rw [filter_true_of_mem fun j _ => by have := j.2; omega]
        rw [h, h2, ← e] at h1
        exact lt_irrefl _ h1
    have e : ∑ j, δ j = ∑ j, comp β j := by rw [hδsum, sum_comp]
    exact (range _ _ (fun k => (hpsum k).symm) e).antisymm (range _ _ hpsum e.symm)
  have hpos : (cutSet δ).card = (cutSet γ).card := by
    rw [card_cutSet, card_cutSet]
    congr 1
    refine card_bij (fun j _ => σ j) (fun j hj => ?_) (fun a _ b _ h => σ.injective h)
      fun b hb => ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
    · simpa [hδ] using hj
    · simpa [hδ] using hb
  refine ⟨β, hcut ▸ hpos, fun F hF hcard => ?_⟩
  rw [← kostka_comp_perm hF γ σ, ← hδ]
  exact kostka_congr_cutSet hF (hδsum.trans hcard.symm) ((sum_comp β).trans hcard.symm) hcut

/-! ### Straight shapes and the Kostka matrix -/

/-- The straight diagram of `ν`. -/
def straight (ν : n.Partition) : Diagram :=
  (range n ×ˢ range n).filter (fun c => c.2 < part ν c.1) |>.image
    fun c => ((c.1 : ℤ), (c.2 : ℤ))

theorem part_le (ν : n.Partition) (i : ℕ) : part ν i ≤ n := by
  by_cases hi : i < n
  · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hi)).trans_eq (sum_range_part ν)
  · rw [part_of_le ν (not_lt.1 hi)]
    exact Nat.zero_le _

theorem mem_straight {ν : n.Partition} {x : ℤ × ℤ} :
    x ∈ straight ν ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.2.toNat < part ν x.1.toNat := by
  simp only [straight, mem_image, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨c, ⟨-, h⟩, rfl⟩
    simpa using h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(x.1.toNat, x.2.toNat), ⟨⟨?_, h3.trans_le (part_le _ _)⟩, h3⟩, by simp [h1, h2]⟩
    by_contra hc
    change ¬ x.1.toNat < n at hc
    rw [part_of_le ν (not_lt.1 hc)] at h3
    omega

theorem isSkew_straight (ν : n.Partition) : IsSkew (straight ν) := by
  intro x hx y hy h1 h2 i hi j hj
  rw [mem_straight] at hx hy ⊢
  rw [mem_Icc] at hi hj
  have := part_antitone ν (show i.toNat ≤ y.1.toNat by omega)
  change 0 ≤ i ∧ 0 ≤ j ∧ j.toNat < part ν i.toNat
  omega

theorem colIndex_straight {ν : n.Partition} {x : ℤ × ℤ} (hx : x ∈ straight ν) :
    colIndex (straight ν) x = x.1.toNat := by
  rw [mem_straight] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have : {y ∈ straight ν | y.2 = x.2 ∧ y.1 < x.1}
      = (range x.1.toNat).image fun i : ℕ => ((i : ℤ), x.2) := by
    ext y
    simp only [mem_filter, mem_image, mem_range, mem_straight]
    constructor
    · rintro ⟨⟨h1, -, -⟩, h2, h3⟩
      exact ⟨y.1.toNat, by omega, Prod.ext (by simp [h1]) h2.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have := part_antitone ν hi.le
      simp only [Int.toNat_natCast, true_and]
      exact ⟨⟨Int.natCast_nonneg _, hx2, by omega⟩, by omega⟩
  rw [colIndex, this, card_image_of_injective _ fun a b h => by simpa using h, card_range]

/-- The cells in the first `k` rows of a straight shape. -/
theorem colCount_straight (ν : n.Partition) (k : ℕ) :
    colCount (straight ν) k = psum (comp ν) k := by
  have h1 : colCount (straight ν) k = #{x ∈ straight ν | x.1.toNat < k} := by
    have e : {x ∈ straight ν | x.1.toNat < k} = ({x ∈ straight ν | colIndex (straight ν) x < k}) :=
      filter_congr fun x hx => by rw [colIndex_straight hx]
    rw [e, colCount]
    refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun a _ b _ h => Subtype.ext h)
      fun x hx => ?_
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨x.2, hx⟩
    · rw [mem_filter] at hx
      exact ⟨⟨x, hx.1⟩, by simpa using hx.2, rfl⟩
  have h2 : {x ∈ straight ν | x.1.toNat < k} = (range k).biUnion fun i =>
      (range (part ν i)).image fun j : ℕ => ((i : ℤ), (j : ℤ)) := by
    ext x
    simp only [mem_filter, mem_straight, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro ⟨⟨a, b, c⟩, d⟩
      exact ⟨x.1.toNat, d, x.2.toNat, c, Prod.ext (by simp [a]) (by simp [b])⟩
    · rintro ⟨i, hi, j, hj, rfl⟩
      simp only [Int.toNat_natCast]
      exact ⟨⟨Int.natCast_nonneg _, Int.natCast_nonneg _, hj⟩, hi⟩
  rw [h1, h2, card_biUnion, psum_comp]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]
  · intro a _ b _ hab
    refine disjoint_left.2 fun x hx hy => hab ?_
    obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    obtain ⟨_, -, h⟩ := mem_image.1 hy
    have := congrArg Prod.fst h
    simpa using this.symm

theorem card_straight (ν : n.Partition) : (straight ν).card = n := by
  rw [← colCount_of_card_le (D := straight ν) (le_add_right (b := (straight ν).card) (c := n)
    le_rfl), colCount_straight, psum]
  rw [filter_true_of_mem fun j _ => by have := j.2; omega, sum_comp]

/-- The Kostka matrix at level `n`. -/
noncomputable def kostkaMatrix (n : ℕ) : Matrix n.Partition n.Partition ℤ :=
  .of fun ν β => kostka (straight ν) (comp β)

theorem content_columnFill_straight (ν : n.Partition) (h : (straight ν).card ≤ n) :
    content (columnFill h) = comp ν := by
  funext i
  have hc : ∀ k, #{x : straight ν | (columnFill h x : ℕ) < k} = psum (comp ν) k := by
    intro k
    rw [← colCount_straight]
    rfl
  have h1 := hc (i + 1)
  rw [card_lt_eq_sum_content, ← psum] at h1
  have h2 := hc i
  rw [card_lt_eq_sum_content, ← psum] at h2
  rw [psum_succ, h2, psum_succ] at h1
  omega

theorem kostkaMatrix_self (ν : n.Partition) : kostkaMatrix n ν ν = 1 := by
  have h : (straight ν).card ≤ n := (card_straight ν).le
  rw [kostkaMatrix, Matrix.of_apply, ← content_columnFill_straight ν h,
    kostka_columnFill (isSkew_straight ν)]
  rfl

/-- Dominance: a content occurring in the shape `ν` is dominated by `ν`. -/
theorem psum_le_of_kostkaMatrix_ne_zero {ν β : n.Partition} (h : kostkaMatrix n ν β ≠ 0)
    (k : ℕ) : psum (comp β) k ≤ psum (comp ν) k := by
  have h' : kostka (straight ν) (comp β) ≠ 0 := by
    intro e
    exact h (by simp [kostkaMatrix, e])
  obtain ⟨⟨T, hT⟩⟩ := (Nat.card_ne_zero.1 h').1
  rw [← colCount_straight ν]
  refine le_of_eq_of_le ?_ (card_lt_le_colCount (isSkew_straight ν) T.2 k)
  rw [card_lt_eq_sum_content, psum]
  exact sum_congr rfl fun i _ => (hT i).symm

theorem det_kostkaMatrix : (kostkaMatrix n).det = 1 := by
  classical
  -- order the partitions lexicographically by their parts
  let key : n.Partition → Lex (Fin (n + 1) → ℕ) := fun β => toLex fun i => psum (comp β) i
  have key_inj : Function.Injective key := by
    intro β β' h
    refine part_injective (funext fun i => ?_)
    have e : ∀ k ≤ n, psum (comp β) k = psum (comp β') k := fun k hk =>
      congrFun (toLex.injective h) ⟨k, Nat.lt_succ_of_le hk⟩
    by_cases hi : i < n
    · have a := psum_succ (comp β) ⟨i, hi⟩
      have b := psum_succ (comp β') ⟨i, hi⟩
      have c := e (i + 1) hi
      have d := e i hi.le
      simp only [comp] at a b c d
      omega
    · rw [part_of_le _ (not_lt.1 hi), part_of_le _ (not_lt.1 hi)]
  letI : LinearOrder n.Partition := LinearOrder.lift' key key_inj
  have tri : (kostkaMatrix n).BlockTriangular OrderDual.toDual := by
    intro ν β hlt
    by_contra h
    have hle : key β ≤ key ν :=
      Pi.toLex_monotone fun i => psum_le_of_kostkaMatrix_ne_zero h i
    exact absurd (OrderDual.toDual_lt_toDual.1 hlt) (not_lt.2 hle)
  rw [Matrix.det_of_lowerTriangular _ tri]
  exact prod_eq_one fun ν _ => kostkaMatrix_self ν

/-! ### The multiplicities -/

/-- The **Littlewood--Richardson multiplicities** of `D` at level `n`. -/
noncomputable def lrCoeff (D : Diagram) (n : ℕ) : n.Partition → ℤ :=
  Matrix.vecMul (fun β => (kostka D (comp β) : ℤ)) (kostkaMatrix n)⁻¹

theorem lrCoeff_vecMul_kostkaMatrix (D : Diagram) :
    Matrix.vecMul (lrCoeff D n) (kostkaMatrix n) = fun β => (kostka D (comp β) : ℤ) := by
  rw [lrCoeff, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ (by rw [det_kostkaMatrix]; exact isUnit_one), Matrix.vecMul_one]

/-- `K_{D,β} = ∑_ν c_D(ν) K_{ν,β}`. -/
theorem kostka_eq_sum_lrCoeff (D : Diagram) (β : n.Partition) :
    (kostka D (comp β) : ℤ) = ∑ ν, lrCoeff D n ν * kostka (straight ν) (comp β) :=
  (congrFun (lrCoeff_vecMul_kostkaMatrix D) β).symm

/-- **The Schur expansion**: `s_D = ∑_ν c_D(ν) s_ν`. -/
theorem cellSchur_eq_sum_lrCoeff (hD : IsSkew D) (hn : D.card = n) :
    cellSchur D = ∑ ν : n.Partition, (lrCoeff D n ν : ℚ) • cellSchur (straight ν) := by
  refine eq_of_evalComplete_eq fun N => ?_
  simp only [map_sum, map_smul, evalComplete_cellSchur hD,
    evalComplete_cellSchur (isSkew_straight _)]
  ext d
  have : d = expOf (Finsupp.equivFunOnFinite d) := by simp [expOf]
  rw [this]
  generalize Finsupp.equivFunOnFinite d = γ
  simp only [coeff_sum, coeff_smul, coeff_genPoly, smul_eq_mul]
  by_cases h : ∑ j, γ j = n
  · obtain ⟨β, -, hβ⟩ := exists_partition_of_composition γ h
    rw [hβ D hD hn, sum_congr rfl fun ν _ => by
      rw [hβ (straight ν) (isSkew_straight ν) (card_straight ν)]]
    exact_mod_cast kostka_eq_sum_lrCoeff D β
  · rw [kostka_eq_zero (hn ▸ h), Nat.cast_zero]
    exact (sum_eq_zero fun ν _ => by
      rw [kostka_eq_zero ((card_straight ν).symm ▸ h), Nat.cast_zero, mul_zero]).symm

/-- **`thm:specht-descents`, Littlewood--Richardson multiplicities**: two skew diagrams of area
`n` have the same skew Schur function if and only if their multiplicities agree. -/
theorem cellSchur_eq_iff_lrCoeff (hD : IsSkew D) (hE : IsSkew E) (hn : D.card = n)
    (hm : E.card = n) : cellSchur D = cellSchur E ↔ ∀ ν, lrCoeff D n ν = lrCoeff E n ν := by
  constructor
  · intro h ν
    unfold lrCoeff
    congr 2
    funext β
    exact_mod_cast (cellSchur_eq_iff_kostka hD hE).1 h n (comp β)
  · intro h
    rw [cellSchur_eq_sum_lrCoeff hD hn, cellSchur_eq_sum_lrCoeff hE hm]
    simp only [h]

/-- The content counts at partitions determine the skew Schur function. -/
theorem cellSchur_eq_of_kostka_comp (hD : IsSkew D) (hE : IsSkew E) (hn : D.card = n)
    (hm : E.card = n) (h : ∀ β : n.Partition, kostka D (comp β) = kostka E (comp β)) :
    cellSchur D = cellSchur E := by
  refine (cellSchur_eq_iff_lrCoeff hD hE hn hm).2 fun ν => ?_
  unfold lrCoeff
  simp only [h]

/-- **`prop:partition-probes`**: the exact descent-set counts at the cut sets of the partitions
of `n` determine the skew Schur function. -/
theorem cellSchur_eq_of_descentCount_partitions (hD : IsSkew D) (hE : IsSkew E)
    (hn : D.card = n) (hm : E.card = n)
    (h : ∀ β : n.Partition, descentCount D (cutSet (comp β)) = descentCount E (cutSet (comp β))) :
    cellSchur D = cellSchur E := by
  refine cellSchur_eq_of_kostka_comp hD hE hn hm fun β => ?_
  induction hs : (cutSet (comp β)).card using Nat.strong_induction_on generalizing β with
  | _ s ih =>
  set S := cutSet (comp β) with hS
  have hSn : S ⊆ Ico 1 n := by
    intro c hc
    have := mem_filter.1 hc
    rw [sum_comp] at this
    exact mem_Ico.2 ⟨this.2.1, this.2.2⟩
  have expand : ∀ (F : Diagram), IsSkew F → F.card = n → ∀ β' : n.Partition,
      kostka F (comp β') = ∑ T ∈ (cutSet (comp β')).powerset, descentCount F T :=
    fun F hF hc β' => kostka_eq_sum_descentCount hF ((sum_comp β').trans hc.symm)
  -- every smaller cut set has the content count of a partition with fewer cuts
  have smaller : ∀ T ∈ S.ssubsets,
      ∑ U ∈ T.powerset, descentCount D U = ∑ U ∈ T.powerset, descentCount E U := by
    intro T hT
    rw [mem_ssubsets] at hT
    obtain ⟨m, γ, hsum, hcut⟩ := exists_composition (hT.subset.trans hSn)
    obtain ⟨β', hc', hβ'⟩ := exists_partition_of_composition γ hsum
    have hlt : (cutSet (comp β')).card < s := by
      rw [hc', hcut, ← hs]
      exact card_lt_card hT
    have e := ih _ hlt β' rfl
    have a : kostka D γ = ∑ U ∈ T.powerset, descentCount D U := by
      rw [kostka_eq_sum_descentCount hD (hsum.trans hn.symm), hcut]
    have b : kostka E γ = ∑ U ∈ T.powerset, descentCount E U := by
      rw [kostka_eq_sum_descentCount hE (hsum.trans hm.symm), hcut]
    rw [← a, ← b, hβ' D hD hn, hβ' E hE hm, e]
  have eqd : ∀ T ∈ S.ssubsets, descentCount D T = descentCount E T := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ihT =>
      intro hT
      have := smaller T hT
      rw [← add_sum_erase _ _ (mem_powerset_self T), ← add_sum_erase _ _ (mem_powerset_self T),
        ← ssubsets, sum_congr rfl fun U hU => ihT U (mem_ssubsets.1 hU)
          (mem_ssubsets.2 ((mem_ssubsets.1 hU).trans (mem_ssubsets.1 hT)))] at this
      exact Nat.add_right_cancel this
  rw [expand D hD hn β, expand E hE hm β, ← hS, ← add_sum_erase _ _ (mem_powerset_self S),
    ← add_sum_erase _ _ (mem_powerset_self S), ← ssubsets, sum_congr rfl eqd, h β]

end SkewExistenceAyb.Components
