/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewPeriodComparison.TwoLayers
import CornerGluing.RowInvariants
import CornerGluing.ProfileDiscrete
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Straight Schur coordinates for the two-layer criterion

The diagonal of Jacobi--Trudi indexes the complete homogeneous monomial of a partition.
Its strict square-weight triangularity converts the monomial basis to the straight Schur basis.
-/

noncomputable section

namespace SkewPeriodComparison.TwoLayersBasis

open Finset MvPolynomial CornerGluing CornerGluing.MarkedInner TwoLayers

local notation "degW" => GluingCore.degWeight
local notation "Exp" => ℕ+ →₀ ℕ

/-- A partition is a decreasing list of positive row lengths, possibly empty. -/
structure Partition where
  /-- Number of positive rows. -/
  height : ℕ
  /-- Positive row lengths in order from top to bottom. -/
  rows : Fin height → ℕ+
  /-- Weak decrease of the row lengths. -/
  sorted : Antitone rows

namespace Partition

/-- The exponent vector of the complete homogeneous monomial of the partition. -/
def exponent (p : Partition) : Exp := ∑ i, Finsupp.single (p.rows i) 1

/-- Size in cells. -/
def size (p : Partition) : ℕ := ∑ i, (p.rows i : ℕ)

private def profile {n : ℕ} (r : Fin (n + 1) → ℕ+) (hr : Antitone r) : Profile n :=
  straightProfile (fun i => (r i : ℕ)) (fun i => (r i).pos) hr

/-- The ordinary Schur function of the partition, with the empty value `1`. -/
def schur : Partition → Lambda
  | ⟨0, _, _⟩ => 1
  | ⟨_n + 1, r, hr⟩ => (profile r hr).schur

/-- The number of cells in the interior of the straight diagram. -/
def area : Partition → ℕ
  | ⟨0, _, _⟩ => 0
  | ⟨_n + 1, r, hr⟩ => (diagramInterior (profile r hr).cells).card

private theorem toMultiset_sum_rows {n : ℕ} (r : Fin n → ℕ+) :
    Finsupp.toMultiset (∑ i, Finsupp.single (r i) 1) = (List.ofFn r : Multiset ℕ+) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, Finsupp.toMultiset_add, Finsupp.toMultiset_single,
      one_nsmul, ih, Multiset.singleton_add]
    rfl

private theorem rowsList_sorted (p : Partition) : (List.ofFn p.rows).Pairwise (· ≥ ·) :=
  List.pairwise_ofFn.mpr (fun _ _ h => p.sorted h.le)

private theorem exponent_injective : Function.Injective exponent := by
  intro p q h
  have hm := congrArg Finsupp.toMultiset h
  change (Finsupp.toMultiset (∑ i, Finsupp.single (p.rows i) 1)) =
    Finsupp.toMultiset (∑ i, Finsupp.single (q.rows i) 1) at hm
  rw [toMultiset_sum_rows, toMultiset_sum_rows, Multiset.coe_eq_coe] at hm
  have hl := hm.eq_of_pairwise' (rowsList_sorted p) (rowsList_sorted q)
  have hn : p.height = q.height := by simpa only [List.length_ofFn] using congrArg List.length hl
  cases p with
  | mk n r hr =>
    cases q with
    | mk m t ht =>
      change n = m at hn
      subst m
      have he : r = t := List.ofFn_injective hl
      subst t
      rfl

private theorem exponent_surjective : Function.Surjective exponent := by
  intro d
  let L := (Finsupp.toMultiset d).sort (· ≥ ·)
  have hs : Antitone L.get := (Multiset.pairwise_sort _ _).sortedGE.antitone_get
  refine ⟨⟨L.length, L.get, hs⟩, ?_⟩
  apply (Multiset.toFinsupp (α := ℕ+)).symm.injective
  change Finsupp.toMultiset (∑ i, Finsupp.single (L.get i) 1) = Finsupp.toMultiset d
  rw [toMultiset_sum_rows, List.ofFn_get]
  exact Multiset.sort_eq _ _

private theorem weight_exponent (p : Partition) : Finsupp.weight degW p.exponent = p.size := by
  simp only [exponent, size, map_sum, Finsupp.weight_single, one_smul, GluingCore.degWeight]

private theorem profile_card {n : ℕ} (r : Fin (n + 1) → ℕ+) (hr : Antitone r) :
    (profile r hr).cells.card = ∑ i, (r i : ℕ) :=
  GluingCore.Profile.card_cells (profile r hr).toGluing

private theorem schur_weight (p : Partition) : p.schur.IsWeightedHomogeneous degW p.size := by
  rcases p with ⟨n, r, hr⟩
  cases n with
  | zero => simpa [schur, size] using isWeightedHomogeneous_one ℚ degW
  | succ n =>
    let P := profile r hr
    have h := GluingCore.isWeightedHomogeneous_cellSchur P.isSkew_cells
    rw [← cellSchur_eq_gluing P.cells P.isSkew_cells, cellSchur_cells, profile_card r hr] at h
    exact h

private theorem hExp_val (j : ℕ+) : hExp (j : ℕ) = Finsupp.single j 1 := by
  rw [hExp, dite_eq_left j.pos]
  rfl

private theorem betaMon_profile {n : ℕ} (r : Fin (n + 1) → ℕ+) (hr : Antitone r) :
    betaMon (profile r hr).xi (profile r hr).zeta = (Partition.mk (n + 1) r hr).exponent := by
  unfold betaMon exponent
  apply sum_congr rfl
  intro i _
  rw [Profile.xi_sub_zeta]
  change hExp (Int.toNat (Int.ofNat (r i).val)) = Finsupp.single (r i) 1
  exact hExp_val (r i)

private theorem schur_extremal (p : Partition) :
    p.schur.coeff p.exponent = 1 ∧ ∀ d, p.schur.coeff d ≠ 0 → d ≠ p.exponent →
      sqWeight p.exponent < sqWeight d := by
  rcases p with ⟨n, r, hr⟩
  cases n with
  | zero =>
    refine ⟨by simp [schur, exponent], ?_⟩
    intro d hd hne
    have h0 : d ≠ 0 := by simpa [exponent] using hne
    simp [schur, coeff_one, h0.symm] at hd
  | succ n =>
    let P := profile r hr
    have h := betaDet_extremal P.xi_strictAnti P.zeta_strictAnti (fun i => by
      have h := P.xi_sub_zeta i
      omega)
    rw [← P.schur_eq_betaDet, betaMon_profile r hr] at h
    exact h

private theorem sqWeight_exponent (p : Partition) :
    sqWeight p.exponent = ∑ i, ((p.rows i : ℕ) ^ 2) := by
  unfold exponent
  rw [map_sum]
  exact sum_congr rfl fun i _ => (congrArg sqWeight (hExp_val (p.rows i))).symm.trans
    (sqWeight_hExp (p.rows i : ℕ))

private theorem sqWeight_le_weight_sq (d : Exp) : sqWeight d ≤ (Finsupp.weight degW d) ^ 2 := by
  obtain ⟨p, rfl⟩ := exponent_surjective d
  rw [sqWeight_exponent, weight_exponent, show p.size ^ 2 = p.size * p.size from pow_two _,
    size, sum_mul]
  apply sum_le_sum
  intro i _
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (single_le_sum (fun j _ => Nat.zero_le (p.rows j : ℕ)) (mem_univ i))

end Partition

private theorem schur_linearIndependent : LinearIndependent ℚ Partition.schur := by
  classical
  rw [linearIndependent_iff]
  intro a ha
  by_contra hne
  obtain ⟨p, hp, hmin⟩ := exists_min_image a.support (fun q => sqWeight q.exponent)
    (Finsupp.support_nonempty_iff.mpr hne)
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at ha
  have he := congrArg (fun P : Lambda => P.coeff p.exponent) ha
  change (∑ q ∈ a.support, a q • q.schur).coeff p.exponent = 0 at he
  simp only [coeff_sum, coeff_smul] at he
  rw [sum_eq_single p] at he
  · rw [(Partition.schur_extremal p).1, smul_eq_mul, mul_one] at he
    exact (Finsupp.mem_support_iff.mp hp) he
  · intro q hq hqp
    have hz : q.schur.coeff p.exponent = 0 := by
      by_contra hc
      have hh := (Partition.schur_extremal q).2 _ hc
        (fun e => hqp (Partition.exponent_injective e.symm))
      exact (not_lt_of_ge (hmin q hq)) hh
    rw [hz, smul_zero]
  · exact fun h => (h hp).elim

private theorem schur_span_eq_top : Submodule.span ℚ (Set.range Partition.schur) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range Partition.schur)
  let deficit (d : Exp) := (Finsupp.weight degW d) ^ 2 - sqWeight d
  have hm (d : Exp) : monomial d (1 : ℚ) ∈ S := by
    induction hn : deficit d using Nat.strong_induction_on generalizing d with
    | h n ih =>
      obtain ⟨p, rfl⟩ := Partition.exponent_surjective d
      have hs : p.schur ∈ S := Submodule.subset_span (Set.mem_range_self p)
      let Q : Lambda := p.schur - monomial p.exponent 1
      have hQ : Q ∈ S := by
        rw [Q.as_sum]
        apply Submodule.sum_mem S
        intro e he
        have hcoeff : Q.coeff e ≠ 0 := mem_support_iff.mp he
        have hne : e ≠ p.exponent := by
          intro h
          subst e
          apply hcoeff
          simp [Q, (Partition.schur_extremal p).1]
        have hSchur : p.schur.coeff e ≠ 0 := by
          simpa only [Q, coeff_sub, coeff_monomial, ite_eq_right hne.symm, sub_zero] using hcoeff
        have hw : Finsupp.weight degW e = Finsupp.weight degW p.exponent :=
          (Partition.schur_weight p hSchur).trans (Partition.weight_exponent p).symm
        have hsq := (Partition.schur_extremal p).2 e hSchur hne
        have hb := Partition.sqWeight_le_weight_sq e
        have hd : deficit e < n := by
          dsimp only [deficit] at hn ⊢
          rw [hw] at hb ⊢
          omega
        simpa only [smul_monomial, smul_eq_mul, mul_one] using
          S.smul_mem (Q.coeff e) (ih _ hd e rfl)
      have h := S.sub_mem hs hQ
      simpa only [Q, sub_sub_cancel] using h
  apply top_unique
  intro P _
  change P ∈ S
  rw [P.as_sum]
  apply Submodule.sum_mem S
  intro e _
  simpa only [smul_monomial, smul_eq_mul, mul_one] using S.smul_mem (P.coeff e) (hm e)

/-- The ordinary Schur basis of the complete homogeneous polynomial algebra. -/
def schurBasis : Module.Basis Partition ℚ Lambda :=
  Module.Basis.mk schur_linearIndependent (le_of_eq schur_span_eq_top.symm)

@[simp] theorem schurBasis_apply (p : Partition) : schurBasis p = p.schur :=
  Module.Basis.mk_apply _ _ _

/-- The coefficient of an ordinary Schur function. -/
def schurCoeff (P : Lambda) (p : Partition) : ℚ := schurBasis.repr P p

private theorem schur_sum_repr (P : Lambda) :
    (∑ p ∈ (schurBasis.repr P).support, MvPolynomial.C (schurCoeff P p) * p.schur) = P := by
  have h := schurBasis.linearCombination_repr P
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, schurBasis_apply, schurCoeff, C_mul']
    using h

open Classical in
private theorem coeff_scale (a : ℚ) (q p : Partition) :
    schurCoeff (C a * q.schur) p = if q = p then a else 0 := by
  classical
  rw [C_mul', ← schurBasis_apply q, schurCoeff, map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self_apply]
  split <;> simp

open Classical in
private theorem coeff_finset_image {ι : Type*} (I : Finset ι) (g : ι → Partition)
    (hg : Set.InjOn g (I : Set ι)) (P : Lambda) (p : Partition) :
    schurCoeff (∑ i ∈ I, C (schurCoeff P (g i)) * (g i).schur) p =
      if ∃ i ∈ I, g i = p then schurCoeff P p else 0 := by
  classical
  have hSum : schurCoeff (∑ i ∈ I, C (schurCoeff P (g i)) * (g i).schur) p =
      ∑ i ∈ I, schurCoeff (C (schurCoeff P (g i)) * (g i).schur) p := by
    simp only [schurCoeff, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [hSum]
  by_cases h : ∃ i ∈ I, g i = p
  · obtain ⟨i, hi, hip⟩ := h
    rw [ite_eq_left ⟨i, hi, hip⟩, sum_eq_single_of_mem i hi]
    · rw [coeff_scale, hip, ite_eq_left rfl]
    · intro j hj hji
      rw [coeff_scale, ite_eq_right (fun hjp => hji (hg hj hi (hjp.trans hip.symm)))]
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => (coeff_scale _ _ _).trans (ite_eq_right fun e => h ⟨i, hi, e⟩)

private theorem coeff_filtered (P : Lambda) (p : Partition) (f : Partition → Prop)
    [DecidablePred f] :
    schurCoeff (∑ q ∈ (schurBasis.repr P).support.filter f, C (schurCoeff P q) * q.schur) p =
      if f p then schurCoeff P p else 0 := by
  classical
  rw [coeff_finset_image _ (fun q : Partition => q) Function.injective_id.injOn P p]
  by_cases hp : f p
  · rw [ite_eq_left hp]
    by_cases hs : p ∈ (schurBasis.repr P).support
    · exact ite_eq_left ⟨p, mem_filter.mpr ⟨hs, hp⟩, rfl⟩
    · simp only [schurCoeff, Finsupp.notMem_support_iff.mp hs, ite_self]
  · rw [ite_eq_right hp]
    exact ite_eq_right fun ⟨q, hq, hqp⟩ => hp (hqp ▸ (mem_filter.mp hq).2)

private theorem schurCoeff_component (P : Lambda) (j : ℕ) (p : Partition) :
    schurCoeff (weightedHomogeneousComponent degW j P) p =
      if j = p.size then schurCoeff P p else 0 := by
  classical
  let W := weightedHomogeneousComponent (R := ℚ) degW j
  have h : W P = ∑ q ∈ (schurBasis.repr P).support.filter (fun q => j = q.size),
      C (schurCoeff P q) * q.schur := by
    conv_lhs => rw [← schur_sum_repr P]
    rw [map_sum, sum_filter]
    apply sum_congr rfl
    intro q _
    have hq := (Partition.schur_weight q).C_mul (schurCoeff P q)
    by_cases he : j = q.size
    · subst j
      simpa only [W, ite_true] using hq.weightedHomogeneousComponent_same
    · rw [ite_eq_right he]
      exact hq.weightedHomogeneousComponent_ne j he
  change schurCoeff (W P) p = _
  rw [h]
  exact coeff_filtered P p (fun q => j = q.size)

namespace Partition

private def ofProfile {l : ℕ} (Q : Profile l) (hs : Antitone Q.r) : Partition :=
  ⟨l + 1, fun i => ⟨Q.r i, Q.r_pos i⟩, hs⟩

private theorem ofProfile_eq {l : ℕ} (Q : Profile l) (hs : Antitone Q.r)
    (hg : ∀ i, Q.g i = Q.r i.succ - 1) :
    profile (ofProfile Q hs).rows (ofProfile Q hs).sorted = Q :=
  Profile.ext rfl (funext fun i => (hg i).symm)

private theorem eq_of_schur_eq {p q : Partition} (h : p.schur = q.schur) : p = q :=
  schurBasis.injective (by simpa only [schurBasis_apply] using h)

private def empty : Partition := ⟨0, Fin.elim0, fun i => i.elim0⟩

private theorem eq_empty_or_positive (p : Partition) : p = empty ∨ 0 < p.size := by
  rcases p with ⟨n, r, hr⟩
  cases n with
  | zero =>
    left
    have h : r = Fin.elim0 := funext fun i => i.elim0
    subst r
    rfl
  | succ n =>
    right
    exact lt_of_lt_of_le (r 0).pos (single_le_sum (fun i _ => Nat.zero_le (r i : ℕ)) (mem_univ 0))

private theorem hook_anti (J l : ℕ) (hl : l < J) :
    Antitone (ChainTransfer.hookProfile J l hl).r := by
  intro i j hij
  change (i : ℕ) ≤ (j : ℕ) at hij
  by_cases h0 : j = 0
  · have hj : (j : ℕ) = 0 := congrArg Fin.val h0
    have hi : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
    simp only [hi, h0, le_refl]
  · by_cases hi : i = 0
    · simp only [ChainTransfer.hookProfile, hi, h0, ite_true, ite_false]
      omega
    · simp only [ChainTransfer.hookProfile, hi, h0, ite_false, le_refl]

private def hook (J l : ℕ) (hl : l < J) : Partition :=
  ofProfile (ChainTransfer.hookProfile J l hl) (hook_anti J l hl)

private theorem hook_profile (J l : ℕ) (hl : l < J) :
    profile (hook J l hl).rows (hook J l hl).sorted = ChainTransfer.hookProfile J l hl := by
  apply ofProfile_eq
  intro i
  simp [ChainTransfer.hookProfile]

private theorem hook_schur (J l : ℕ) (hl : l < J) :
    (hook J l hl).schur = (ChainTransfer.hookProfile J l hl).schur :=
  congrArg Profile.schur (hook_profile J l hl)

private theorem hook_area (J l : ℕ) (hl : l < J) : (hook J l hl).area = 0 := by
  change (diagramInterior (profile (hook J l hl).rows (hook J l hl).sorted).cells).card = 0
  rw [hook_profile, Profile.interior_card_eq_sum_g]
  simp [ChainTransfer.hookProfile]

private theorem hook_size (J l : ℕ) (hl : l < J) : (hook J l hl).size = J := by
  change (∑ i : Fin (l + 1), if i = 0 then J - l else 1) = J
  rw [Fin.sum_univ_succ]
  have htail : (∑ _ : Fin l, (1 : ℕ)) = l := by simp
  simp only [Fin.succ_ne_zero, ite_false, htail]
  exact Nat.sub_add_cancel hl.le

private theorem layer_anti (a l : ℕ) (ha : 2 ≤ a) :
    Antitone (layerProfile a l ha).r := by
  let r (i : Fin (l + 2)) := if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then 2 else 1
  intro i j hij
  change (i : ℕ) ≤ (j : ℕ) at hij
  change r j ≤ r i
  dsimp only [r]
  split_ifs <;> omega

private def layer (a l : ℕ) (ha : 2 ≤ a) : Partition :=
  ofProfile (layerProfile a l ha) (layer_anti a l ha)

private theorem layer_profile (a l : ℕ) (ha : 2 ≤ a) :
    profile (layer a l ha).rows (layer a l ha).sorted = layerProfile a l ha :=
  ofProfile_eq _ _ fun _ => rfl

private theorem layer_schur (a l : ℕ) (ha : 2 ≤ a) :
    (layer a l ha).schur = (layerProfile a l ha).schur :=
  congrArg Profile.schur (layer_profile a l ha)

private theorem layer_area (a l : ℕ) (ha : 2 ≤ a) : (layer a l ha).area = 1 := by
  change (diagramInterior (profile (layer a l ha).rows (layer a l ha).sorted).cells).card = 1
  rw [layer_profile, Profile.interior_card_eq_sum_g, Fin.sum_univ_succ]
  have h0 : (layerProfile a l ha).g 0 = 1 := rfl
  have hs (i : Fin l) : (layerProfile a l ha).g i.succ = 0 := by
    change (if (i : ℕ) + 1 + 1 = 0 then a else if (i : ℕ) + 1 + 1 = 1 then 2 else 1) - 1 = 0
    have hz : (i : ℕ) + 1 + 1 ≠ 0 := by omega
    have ho : (i : ℕ) + 1 + 1 ≠ 1 := by omega
    rw [ite_eq_right hz, ite_eq_right ho, Nat.sub_self]
  simp only [h0, hs, sum_const_zero, add_zero]

private theorem layer_size (a l : ℕ) (ha : 2 ≤ a) : (layer a l ha).size = a + l + 2 := by
  let r (i : Fin (l + 2)) := if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then 2 else 1
  change ∑ i, r i = a + l + 2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : r 0 = a := rfl
  have h1 : r ((0 : Fin (l + 1)).succ) = 2 := rfl
  have hs (i : Fin l) : r i.succ.succ = 1 := by
    change (if (i : ℕ) + 1 + 1 = 0 then a else if (i : ℕ) + 1 + 1 = 1 then 2 else 1) = 1
    have hz : (i : ℕ) + 1 + 1 ≠ 0 := by omega
    have ho : (i : ℕ) + 1 + 1 ≠ 1 := by omega
    rw [ite_eq_right hz, ite_eq_right ho]
  have htail : (∑ _ : Fin l, (1 : ℕ)) = l := by simp
  simp only [h0, h1, hs, htail]
  omega

private def hookAt (n : ℕ) (i : Fin (n + 1)) : Partition :=
  hook (n + 1) i i.isLt

private def layerAt (n : ℕ) (i : Fin (n + 1)) : Partition :=
  layer (n - i + 2) i (Nat.le_add_left _ _)

private theorem hookAt_injective (n : ℕ) : Function.Injective (hookAt n) := by
  intro i j h
  have hh := congrArg Partition.height h
  change (i : ℕ) + 1 = (j : ℕ) + 1 at hh
  exact Fin.ext (by omega)

private theorem layerAt_injective (n : ℕ) : Function.Injective (layerAt n) := by
  intro i j h
  have hh := congrArg Partition.height h
  change (i : ℕ) + 2 = (j : ℕ) + 2 at hh
  exact Fin.ext (by omega)

private theorem layerAt_size (n : ℕ) (i : Fin (n + 1)) : (layerAt n i).size = n + 4 := by
  rw [layerAt, layer_size]
  have := i.isLt
  omega

private theorem hook_congr {J J' l : ℕ} (h : J = J') (hl : l < J) (hl' : l < J') :
    hook J l hl = hook J' l hl' := by subst J'; rfl

private theorem layer_congr {a a' l : ℕ} (h : a = a') (ha : 2 ≤ a) (ha' : 2 ≤ a') :
    layer a l ha = layer a' l ha' := by subst a'; rfl

private theorem eq_hookAt {p : Partition} {n : ℕ} (hw : p.size = n + 1) (ha : p.area = 0) :
    ∃ i, hookAt n i = p := by
  rcases p with ⟨h, r, hr⟩
  cases h with
  | zero => simp [size] at hw
  | succ l =>
    let P₀ : Partition := ⟨l + 1, r, hr⟩
    have h₀ := straight_of_empty_interior (fun i => (r i : ℕ)) (fun i => (r i).pos) hr ha
    have hl : l < (r 0 : ℕ) + l := by have := (r 0).pos; omega
    have he : P₀ = hook ((r 0 : ℕ) + l) l hl := eq_of_schur_eq (by
      rw [hook_schur]
      exact congrArg Profile.schur h₀)
    have hj : (r 0 : ℕ) + l = n + 1 := by
      change P₀.size = n + 1 at hw
      rwa [he, hook_size] at hw
    exact ⟨⟨l, hj ▸ hl⟩, (hook_congr hj.symm _ _).trans he.symm⟩

private theorem eq_layerAt {p : Partition} {j : ℕ} (hw : p.size = j) (ha : p.area = 1) :
    ∃ n, j = n + 4 ∧ ∃ i, layerAt n i = p := by
  rcases p with ⟨h, r, hr⟩
  cases h with
  | zero => simp [area] at ha
  | succ h =>
    cases h with
    | zero =>
      change (diagramInterior (profile r hr).cells).card = 1 at ha
      simp [Profile.interior_card_eq_sum_g] at ha
    | succ l =>
      let P₀ : Partition := ⟨l + 2, r, hr⟩
      obtain ⟨h0, h₀⟩ :=
        straight_of_one_interior (fun i => (r i : ℕ)) (fun i => (r i).pos) hr ha
      have he : P₀ = layer (r 0 : ℕ) l h0 := eq_of_schur_eq (by
        rw [layer_schur]
        exact congrArg Profile.schur h₀)
      change P₀.size = j at hw
      rw [he, layer_size] at hw
      let n := j - 4
      have hn : j = n + 4 := by dsimp only [n]; omega
      have hl : l < n + 1 := by omega
      have hrw : n - l + 2 = (r 0 : ℕ) := by omega
      exact ⟨n, hn, ⟨⟨l, hl⟩, (layer_congr hrw _ _).trans he.symm⟩⟩

end Partition

private def hookCoeffs (P : Lambda) (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  schurCoeff P (Partition.hookAt n i)

private def layerCoeffs (P : Lambda) (n : ℕ) (i : Fin (n + 1)) : ℚ :=
  schurCoeff P (Partition.layerAt n i)

private def higherPart (P : Lambda) (n : ℕ) : Lambda := by
  classical
  exact ∑ p ∈ (schurBasis.repr P).support.filter (fun p => n + 1 = p.size ∧ 2 ≤ p.area),
    C (schurCoeff P p) * p.schur

private theorem hookCombination_coeff (P : Lambda) (n : ℕ) (p : Partition) :
    schurCoeff (hookCombination n (hookCoeffs P n)) p =
      if n + 1 = p.size ∧ p.area = 0 then schurCoeff P p else 0 := by
  classical
  let g := Partition.hookAt n
  have he : hookCombination n (hookCoeffs P n) =
      ∑ i : Fin (n + 1), C (schurCoeff P (g i)) * (g i).schur := by
    simp only [hookCombination, hookCoeffs, g, Partition.hookAt, Partition.hook_schur]
  have hp : (∃ i ∈ (univ : Finset (Fin (n + 1))), g i = p) ↔
      n + 1 = p.size ∧ p.area = 0 := by
    constructor
    · rintro ⟨i, -, h⟩
      subst p
      exact ⟨(Partition.hook_size _ _ _).symm, Partition.hook_area _ _ _⟩
    · rintro ⟨hw, ha⟩
      obtain ⟨i, hi⟩ := Partition.eq_hookAt hw.symm ha
      exact ⟨i, mem_univ i, hi⟩
  rw [he, coeff_finset_image _ g (Partition.hookAt_injective n).injOn]
  simp only [hp]

private theorem secondLayer_coeff (P : Lambda) (n : ℕ) (p : Partition) :
    schurCoeff (secondLayerInWeight (layerCoeffs P) n) p =
      if n + 1 = p.size ∧ p.area = 1 then schurCoeff P p else 0 := by
  classical
  by_cases hn : 3 ≤ n
  · let g := Partition.layerAt (n - 3)
    have he : secondLayerInWeight (layerCoeffs P) n =
        ∑ i : Fin (n - 3 + 1), C (schurCoeff P (g i)) * (g i).schur := by
      simp only [secondLayerInWeight, ite_eq_left hn, oneLayerCombination, layerCoeffs, g,
        Partition.layerAt, Partition.layer_schur]
    have hp : (∃ i ∈ (univ : Finset (Fin (n - 3 + 1))), g i = p) ↔
        n + 1 = p.size ∧ p.area = 1 := by
      constructor
      · rintro ⟨i, -, h⟩
        subst p
        change n + 1 = (Partition.layerAt (n - 3) i).size ∧
          (Partition.layerAt (n - 3) i).area = 1
        rw [Partition.layerAt_size]
        exact ⟨by omega, Partition.layer_area _ _ _⟩
      · rintro ⟨hw, ha⟩
        obtain ⟨m, hm, i, hi⟩ := Partition.eq_layerAt hw.symm ha
        have hh : m = n - 3 := by omega
        subst m
        exact ⟨i, mem_univ i, hi⟩
    rw [he, coeff_finset_image _ g (Partition.layerAt_injective _).injOn]
    simp only [hp]
  · have hp : ¬ (n + 1 = p.size ∧ p.area = 1) := by
      rintro ⟨hw, ha⟩
      obtain ⟨m, hm, _⟩ := Partition.eq_layerAt hw.symm ha
      omega
    rw [secondLayerInWeight, ite_eq_right hn, ite_eq_right hp]
    simp [schurCoeff]

private theorem weight_split (P : Lambda) (n : ℕ) :
    weightedHomogeneousComponent degW (n + 1) P =
      hookCombination n (hookCoeffs P n) +
        (secondLayerInWeight (layerCoeffs P) n + higherPart P n) := by
  classical
  apply schurBasis.repr.injective
  ext p
  change schurCoeff (weightedHomogeneousComponent degW (n + 1) P) p =
    (schurBasis.repr (_ + (_ + _))) p
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
  change schurCoeff (weightedHomogeneousComponent degW (n + 1) P) p =
    schurCoeff (hookCombination n (hookCoeffs P n)) p +
      (schurCoeff (secondLayerInWeight (layerCoeffs P) n) p + schurCoeff (higherPart P n) p)
  rw [schurCoeff_component, hookCombination_coeff, secondLayer_coeff, higherPart, coeff_filtered]
  by_cases hw : n + 1 = p.size
  · rcases Nat.lt_or_ge p.area 2 with h | h
    · rcases (show p.area = 0 ∨ p.area = 1 by omega) with he | he <;> simp [hw, he]
    · have h0 : p.area ≠ 0 := by omega
      have h1 : p.area ≠ 1 := by omega
      simp [hw, h, h0, h1]
  · simp [hw]

private theorem partition_power_dvd {η : MarkedInner} (hη : η.IsLegalEmpty)
    (p : Partition) {e : ℕ} (he : e ≤ p.area) :
    cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ^ e ∣
      η.modifiedCompositionMap hη.1 p.schur := by
  rcases p with ⟨n, r, hr⟩
  cases n with
  | zero =>
    have he0 : e = 0 := Nat.eq_zero_of_le_zero he
    simp [he0]
  | succ n => exact empty_profile_power_dvd hη (Partition.profile r hr) he

private theorem higherPart_square_dvd {η : MarkedInner} (hη : η.IsLegalEmpty)
    (P : Lambda) (n : ℕ) :
    cellSchur (diagramInterior η.E) hη.1.1.1.1.interior ^ 2 ∣
      η.modifiedCompositionMap hη.1 (higherPart P n) := by
  rw [higherPart, map_sum]
  apply dvd_sum
  intro p hp
  rw [map_mul]
  exact dvd_mul_of_dvd_right (partition_power_dvd hη p (mem_filter.mp hp).2.2) _

private theorem coeff_empty (P : Lambda) : schurCoeff P Partition.empty = P.coeff 0 := by
  have he := schurCoeff_component P 0 Partition.empty
  have hC : MvPolynomial.C (P.coeff 0) =
      MvPolynomial.C (P.coeff 0) * Partition.empty.schur := by
    simp [Partition.empty, Partition.schur]
  rw [weightedHomogeneousComponent_zero (w := GluingCore.degWeight) P
    (fun i : ℕ+ => i.pos.ne'), hC, coeff_scale] at he
  have hz : 0 = Partition.empty.size := by
    change 0 = ∑ i : Fin 0, ((Fin.elim0 i : ℕ+) : ℕ)
    exact (sum_eq_zero fun i _ => i.elim0).symm
  rw [ite_eq_left (rfl : Partition.empty = Partition.empty), ite_eq_left hz] at he
  exact he.symm

private theorem hookCoeffs_zero_iff (P : Lambda) :
    (P.coeff 0 = 0 ∧ ∀ n i, hookCoeffs P n i = 0) ↔
      ∀ p, p.area = 0 → schurCoeff P p = 0 := by
  constructor
  · rintro ⟨h0, h⟩ p hp
    rcases Partition.eq_empty_or_positive p with rfl | hpos
    · rw [coeff_empty]
      exact h0
    · obtain ⟨i, hi⟩ := Partition.eq_hookAt (Nat.succ_pred_eq_of_pos hpos).symm hp
      rw [← hi]
      exact h _ i
  · intro h
    exact ⟨(coeff_empty P).symm.trans (h _ rfl), fun n i => h _ (Partition.hook_area _ _ _)⟩

private theorem layerCoeffs_zero_iff (P : Lambda) :
    (∀ n i, layerCoeffs P n i = 0) ↔ ∀ p, p.area = 1 → schurCoeff P p = 0 := by
  constructor
  · intro h p hp
    obtain ⟨n, _, i, hi⟩ := Partition.eq_layerAt rfl hp
    rw [← hi]
    exact h n i
  · intro h n i
    exact h _ (Partition.layer_area _ _ _)

/-- In the actual empty composition, the first two corner powers detect precisely the
ordinary Schur coefficients of interior area below the power, including the empty partition.
This is `lem:two-layers`; the input need not be homogeneous. -/
theorem two_layers {m : ℕ} (U : Profile m) (P : Lambda)
    (hK : cellSchur (diagramInterior U.cells) U.isSkew_cells.interior ≠ 1) :
    let η := emptyMarkH U.cells
    let Φ := η.modifiedCompositionMap (emptyMarkH_isLegal U.isConnectedSkew_cells)
    let K := cellSchur (diagramInterior U.cells) U.isSkew_cells.interior
    (K ∣ Φ P ↔ ∀ p : Partition, p.area = 0 → schurCoeff P p = 0) ∧
      (K ^ 2 ∣ Φ P ↔ ∀ p : Partition, p.area < 2 → schurCoeff P p = 0) := by
  let η := emptyMarkH U.cells
  let hη : η.IsLegalEmpty := ⟨emptyMarkH_isLegal U.isConnectedSkew_cells, rfl⟩
  obtain ⟨h₁, h₂⟩ := two_layers_of_weight_split U P (hookCoeffs P) (layerCoeffs P)
    (higherPart P) hK (weight_split P) (higherPart_square_dvd hη P)
  refine ⟨h₁.trans (hookCoeffs_zero_iff P), h₂.trans ?_⟩
  rw [← and_assoc, hookCoeffs_zero_iff, layerCoeffs_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩ p hp
    rcases (show p.area = 0 ∨ p.area = 1 by omega) with hz | ho
    · exact h0 p hz
    · exact h1 p ho
  · exact fun h => ⟨fun p hp => h p (by omega), fun p hp => h p (by omega)⟩

end SkewPeriodComparison.TwoLayersBasis
