/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Ribbons

/-!
# Inversion over the sets of cuts

`eq:cut-inversion`: `d_D(S) = ∑_{T ⊆ S} (-1)^{|S|-|T|} K_{D, sort γ(T)}`, and the expansion of a
ribbon in the signed complete homogeneous functions of the coarsenings of its rows
(proof of `prop:partition-probes`).

Cut conventions.  A set `S ⊆ {1, …, n-1}` of cuts splits the labels `0, …, n-1` into the
`|S| + 1` consecutive blocks `γ(S) = blockSize n S`, the block `0` containing the label `0`; at
`n = 0` this is the single empty block.  `sort γ(S)` is the partition `cutParts n S` of the
nonzero block sizes, read in weakly decreasing order by `comp`.  In `ribbonDiagram n S` the block
`0` is the bottom row; its half turn lists the rows `γ(S)` from top to bottom, the ribbon
`R(γ(S))` of the paper.

**Differs from the paper's route.**  The ribbon expansion is obtained by inverting the splitting
of disjoint rows into ribbons, not from the Jacobi--Trudi determinant.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {n : ℕ} {D : Diagram} {S : Finset ℕ}

/-! ### Boolean inversion -/

/-- Möbius inversion on the subsets of a finite set. -/
theorem eq_sum_powerset_neg_one_pow_of_eq_sum_powerset {α M : Type*} [DecidableEq α]
    [AddCommGroup M] (S : Finset α) (f g : Finset α → M)
    (h : ∀ T ⊆ S, g T = ∑ U ∈ T.powerset, f U) :
    f S = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • g T := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp [h ∅ Subset.rfl]
  | insert a s ha ih =>
    have key := ih (fun U => f (insert a U)) (fun T => g (insert a T) - g T) fun T hT => by
      have haT : a ∉ T := fun c => ha (hT c)
      rw [h _ (insert_subset_insert a hT), h _ (hT.trans (subset_insert a s)),
        sum_powerset_insert haT, add_sub_cancel_left]
    rw [key, sum_powerset_insert ha, ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have haT : a ∉ T := fun c => ha (hT c)
    have hle := card_le_card hT
    rw [card_insert_of_notMem ha, card_insert_of_notMem haT, Nat.succ_sub_succ,
      Nat.succ_sub hle, pow_succ, mul_neg_one, neg_smul, smul_sub]
    abel

/-! ### The composition of a set of cuts -/

/-- The composition `γ(S)`: the sizes of the `|S| + 1` blocks of labels. -/
def blockSize (n : ℕ) (S : Finset ℕ) (k : Fin (S.card + 1)) : ℕ := #{l : Fin n | rk S l = k}

theorem rk_lt_card_succ (S : Finset ℕ) (l : ℕ) : rk S l < S.card + 1 :=
  Nat.lt_succ_of_le (card_filter_le _ _)

theorem psum_blockSize (S : Finset ℕ) (k : ℕ) :
    psum (blockSize n S) k = #{l : Fin n | rk S l < k} := by
  unfold psum blockSize
  rw [card_eq_sum_card_fiberwise (s := {l : Fin n | rk S l < k})
    (f := fun l : Fin n => (⟨rk S l, rk_lt_card_succ S l⟩ : Fin (S.card + 1)))
    (t := {j : Fin (S.card + 1) | (j : ℕ) < k}) (by
      intro l hl
      simpa using hl)]
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun l _ => ?_)
  simp only [mem_filter, mem_univ, true_and] at hj
  simp only [Fin.ext_iff]
  omega

theorem sum_blockSize (n : ℕ) (S : Finset ℕ) : ∑ k, blockSize n S k = n := by
  rw [← psum_top, psum_blockSize, filter_true_of_mem fun (l : Fin n) _ => rk_lt_card_succ S (l : ℕ), card_univ,
    Fintype.card_fin]

theorem card_filter_val_lt {c : ℕ} (hc : c ≤ n) : #{l : Fin n | (l : ℕ) < c} = c := by
  rw [Fin.card_filter_val_lt, min_eq_right hc]

theorem cutSet_blockSize (hS : S ⊆ Ico 1 n) : cutSet (blockSize n S) = S := by
  ext c
  simp only [cutSet, mem_filter, mem_image, mem_range, sum_blockSize, psum_blockSize]
  have step : ∀ c, 0 < c → (c ∈ S ↔ rk S (c - 1) < rk S c) := by
    intro c hc
    have := rk_succ S (c - 1)
    rw [Nat.sub_add_cancel hc] at this
    rw [this]
    split_ifs with h <;> simp [h]
  constructor
  · rintro ⟨⟨k, -, hk⟩, h0, hlt⟩
    have iff : ∀ l < n, (rk S l < k ↔ l < c) := by
      intro l hl
      constructor
      · intro h
        by_contra hcl
        have sub : (univ.filter fun i : Fin n => (i : ℕ) < l + 1)
            ⊆ univ.filter fun i : Fin n => rk S i < k := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact (rk_mono S (Nat.le_of_lt_succ hi)).trans_lt h
        have := card_le_card sub
        rw [card_filter_val_lt (by omega), hk] at this
        omega
      · intro h
        by_contra hr
        have sub : (univ.filter fun i : Fin n => rk S i < k)
            ⊆ univ.filter fun i : Fin n => (i : ℕ) < l := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          by_contra hil
          exact hr ((rk_mono S (not_lt.1 hil)).trans_lt hi)
        have := card_le_card sub
        rw [card_filter_val_lt hl.le, hk] at this
        omega
    refine (step c h0).2 ?_
    have h1 := (iff (c - 1) (by omega)).2 (by omega)
    have h2 := mt (iff c hlt).1 (lt_irrefl c)
    omega
  · intro hc
    have hI := mem_Ico.1 (hS hc)
    have h0 : 0 < c := by omega
    refine ⟨⟨rk S c, by have := rk_lt_card_succ S c; omega, ?_⟩, h0, hI.2⟩
    have : (univ.filter fun l : Fin n => rk S l < rk S c)
        = univ.filter fun l : Fin n => (l : ℕ) < c := by
      refine filter_congr fun l _ => ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hcl
        exact absurd (rk_mono S (not_lt.1 hcl)) (not_le.2 h)
      · exact (rk_mono S (Nat.le_sub_one_of_lt h)).trans_lt ((step c h0).1 hc)
    rw [this, card_filter_val_lt hI.2.le]

/-! ### Sorting a composition -/

/-- `sort γ(S)`: the partition of `n` formed by the nonzero block sizes. -/
def cutParts (n : ℕ) (S : Finset ℕ) : n.Partition :=
  Nat.Partition.ofSums n (univ.val.map (blockSize n S)) (sum_blockSize n S)

private theorem cutSet_eq_of_psum_eq {m m' : ℕ} {a : Fin m → ℕ} {b : Fin m' → ℕ}
    (h : ∀ k, psum a k = psum b k) (e : ∑ j, a j = ∑ j, b j) : cutSet a = cutSet b := by
  have sub : ∀ {m m' : ℕ} (a : Fin m → ℕ) (b : Fin m' → ℕ), (∀ k, psum a k = psum b k) →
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
  exact (sub a b h e).antisymm (sub b a (fun k => (h k).symm) e.symm)

/-- Zeros at the end of a weakly decreasing list may be dropped. -/
private theorem getD_filter_pos (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (i : ℕ) :
    (l.filter fun x => decide (0 < x)).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h0 : ∀ x ∈ 0 :: l, x = 0 := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact Nat.le_zero.1 (hl.1 x hx)
      have e1 : ((0 :: l).filter fun x => decide (0 < x)) = [] :=
        List.filter_eq_nil_iff.2 fun x hx => by simp [h0 x hx]
      have e2 : (0 :: l).getD i 0 = 0 := by
        by_cases hi : i < (0 :: l).length
        · rw [List.getD_eq_getElem _ _ hi]
          exact h0 _ (List.getElem_mem hi)
        · exact List.getD_eq_default _ _ (not_lt.1 hi)
      rw [e1, e2, List.getD_nil]
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      cases i with
      | zero => simp
      | succ i => simpa using ih hl.2 i

/-- **`K_{D,γ} = K_{D, sort γ}`**, the empty letters of `γ` dropped. -/
theorem kostka_comp_ofSums (hD : IsSkew D) (hn : D.card = n) {N : ℕ} (γ : Fin N → ℕ)
    (hγ : (univ.val.map γ).sum = n) :
    kostka D (comp (Nat.Partition.ofSums n (univ.val.map γ) hγ)) = kostka D γ := by
  set β := Nat.Partition.ofSums n (univ.val.map γ) hγ with hβ
  set σ : Equiv.Perm (Fin N) := Fin.revPerm.trans (Tuple.sort γ) with hσ
  set δ := γ ∘ σ with hδ
  have hanti : Antitone δ := fun i j h => Tuple.monotone_sort γ (Fin.rev_le_rev.2 h)
  have hpair : (List.ofFn δ).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    exact fun i j h => hanti h.le
  have hparts : β.parts = (((List.ofFn δ).filter fun x => decide (0 < x) : List ℕ)
      : Multiset ℕ) := by
    have e : (univ.val.map γ) = ((List.ofFn δ : List ℕ) : Multiset ℕ) := by
      rw [← Fin.univ_val_map, hδ, ← Multiset.map_map]
      congr 1
      exact (Multiset.map_univ_val_equiv σ).symm
    rw [hβ, Nat.Partition.ofSums_parts, e, ← Multiset.filter_coe]
    exact Multiset.filter_congr fun x _ => by simp [Nat.pos_iff_ne_zero]
  have hpart : ∀ i, part β i = (List.ofFn δ).getD i 0 := by
    intro i
    have : β.parts.sort (· ≥ ·) = (List.ofFn δ).filter fun x => decide (0 < x) := by
      rw [hparts, Multiset.coe_sort]
      exact List.mergeSort_eq_self _ (List.Pairwise.filter _ hpair)
    rw [part, this, getD_filter_pos _ hpair]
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
  have hδsum : ∑ j, δ j = n := by
    rw [← hγ]
    exact Equiv.sum_comp σ γ
  have hcut : cutSet (comp β) = cutSet δ :=
    cutSet_eq_of_psum_eq hpsum (by rw [sum_comp, hδsum])
  rw [kostka_congr_cutSet hD ((sum_comp β).trans hn.symm) (hδsum.trans hn.symm) hcut, hδ,
    kostka_comp_perm hD]

theorem kostka_cutParts (hD : IsSkew D) (hn : D.card = n) (S : Finset ℕ) :
    kostka D (comp (cutParts n S)) = kostka D (blockSize n S) :=
  kostka_comp_ofSums hD hn _ _

/-! ### `eq:cut-inversion` -/

/-- **`eq:cut-inversion`** for an arbitrary set of cuts:
`d_D(S) = ∑_{T ⊆ S} (-1)^{|S|-|T|} K_{D, sort γ(T)}`. -/
theorem descentCount_eq_sum_kostka (hD : IsSkew D) (hn : D.card = n) (hS : S ⊆ Ico 1 n) :
    (descentCount D S : ℤ)
      = ∑ T ∈ S.powerset, (-1) ^ (S.card - T.card) * (kostka D (comp (cutParts n T)) : ℤ) := by
  refine eq_sum_powerset_neg_one_pow_of_eq_sum_powerset S (fun U => (descentCount D U : ℤ))
    (fun T => (kostka D (comp (cutParts n T)) : ℤ)) fun T hT => ?_
  rw [kostka_cutParts hD hn,
    kostka_eq_sum_descentCount hD ((sum_blockSize n T).trans hn.symm),
    cutSet_blockSize (hT.trans hS), Nat.cast_sum]

/-- **`eq:cut-inversion`** as printed, at the cuts `B(β)` of a partition `β`. -/
theorem descentCount_cutSet_comp_eq_sum_kostka (hD : IsSkew D) (hn : D.card = n)
    (β : n.Partition) :
    (descentCount D (cutSet (comp β)) : ℤ)
      = ∑ T ∈ (cutSet (comp β)).powerset,
          (-1) ^ ((cutSet (comp β)).card - T.card) * (kostka D (comp (cutParts n T)) : ℤ) := by
  refine descentCount_eq_sum_kostka hD hn fun c hc => ?_
  obtain ⟨-, h0, h1⟩ := mem_filter.1 hc
  rw [sum_comp] at h1
  exact mem_Ico.2 ⟨h0, h1⟩

/-! ### The ribbon expansion -/

theorem cellSchur_lineDiagram_eq_sum_ribbon (hS : S ⊆ Ico 1 n) :
    cellSchur (lineDiagram n S) = ∑ T ∈ S.powerset, cellSchur (ribbonDiagram n T) := by
  rw [cellSchur_eq_sum_lrCoeff (isSkew_lineDiagram S) (card_lineDiagram S)]
  simp only [lrCoeff_line_eq_sum_ribbon hS, Int.cast_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  exact (cellSchur_eq_sum_lrCoeff (isSkew_ribbonDiagram ((mem_powerset.1 hT).trans hS))
    (card_ribbonDiagram T)).symm

theorem cellSchur_lineDiagram_eq_prod_blockSize (n : ℕ) (S : Finset ℕ) :
    cellSchur (lineDiagram n S) = ∏ k, hPos (blockSize n S k) := by
  rw [cellSchur_lineDiagram]
  unfold blockSize
  rw [Fin.prod_univ_eq_prod_range (fun k => hPos #{l : Fin n | rk S l = k})]
  refine (prod_subset (range_mono (by omega)) fun k _ hk => ?_).symm
  have : (univ.filter fun l : Fin n => rk S l = k) = ∅ := by
    refine filter_eq_empty_iff.2 fun l _ h => hk (mem_range.2 ?_)
    exact h ▸ rk_lt_card_succ S l
  rw [this, card_empty, hPos_zero]

/-- **The signed `h`-expansion of a ribbon over the coarsenings of its rows**:
`s_{R(γ(S))} = ∑_{T ⊆ S} (-1)^{|S|-|T|} h_{γ(T)}`; here the rows of `ribbonDiagram` are listed
from the bottom. -/
theorem cellSchur_ribbonDiagram_eq_sum_prod (hS : S ⊆ Ico 1 n) :
    cellSchur (ribbonDiagram n S)
      = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • ∏ k, hPos (blockSize n T k) :=
  eq_sum_powerset_neg_one_pow_of_eq_sum_powerset S (fun U => cellSchur (ribbonDiagram n U))
    (fun T => ∏ k, hPos (blockSize n T k)) fun T hT => by
      rw [← cellSchur_lineDiagram_eq_prod_blockSize,
        cellSchur_lineDiagram_eq_sum_ribbon (hT.trans hS)]

/-- The same expansion for the paper's ribbon `R(γ(S))`, rows listed from top to bottom. -/
theorem cellSchur_rotate_ribbonDiagram_eq_sum_prod (hS : S ⊆ Ico 1 n) :
    cellSchur (rotate (ribbonDiagram n S))
      = ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • ∏ k, hPos (blockSize n T k) := by
  rw [cellSchur_rotate_ribbon, cellSchur_ribbonDiagram_eq_sum_prod hS]

end SkewExistenceAyb.Components
