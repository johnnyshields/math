-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/AtomInventoryWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/AtomInventoryWindows.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/AtomInventoryWindows.lean (dependency closure of the cell admission)
import SkewPeriodComparison.AtomInventory

/-!
# Window clause of the atom inventory

Formalizes `shields-2026-skew-period-comparison.tex`, `lem:atom-inventory`, second sentence, on
top of the consecutive-cluster expansion and top polynomials of `AtomInventory`.

* `pderiv_hc_window`: at ordinary degree `R - t`, differentiating the cluster sum at a generator
  of index at least the window bound `Bd` gives `(-1)^t` times the signed window sum `coefSum`,
  and `below_component` bounds all generators there by `Bd`.
* `degree_topPoly`, `kk_ne_zero`: in the order `revLex` (larger generator indices first) the
  top polynomial of a positive block has leading data of its top coefficient.
* `sum_lead`, `sel_lead`: leading term of the window sum; the leading monomial of a maximizing
  window product is `DK + TK - c`, where `c` is the window's span-count vector.
* `window_lead`: the derivative at `h_M` is nonzero, with leading coefficient `(-1)^t μ LK`.
* `window_inventory`: Schur equality fixes the window maximum `M`, the revLex-minimal
  span-count vector `c` among maximizing windows (`IsSel`), and its multiplicity `μ`.
  `exists_isSel` supplies the selected pair.

Sorry-free.
-/

open MvPolynomial SkewJacobiNegative SkewJacobiNegative.GeneralHessenberg
open SkewClassInflation (ConnectedProfile)
open SkewPeriodComparison.AtomInventory

namespace SkewPeriodComparison.AtomInventoryWindows

open SkewJacobiNegative.Gluing

/-! ### Generators above a bound -/

/-- Every partial derivative at an index satisfying `P` vanishes. -/
def Vanish (P : ℕ+ → Prop) (p : CompleteRing) : Prop := ∀ k : ℕ+, P k → pderiv k p = 0

/-- Only generators of index at most `B` occur. -/
abbrev Below (B : ℕ) (p : CompleteRing) : Prop := Vanish (fun k => B < (k : ℕ)) p

/-- Only generators of index below `B` occur. -/
abbrev NoVar (B : ℕ) (p : CompleteRing) : Prop := Vanish (fun k => B ≤ (k : ℕ)) p

theorem Vanish.mono {P Q : ℕ+ → Prop} {p : CompleteRing} (h : Vanish P p)
    (hQ : ∀ k, Q k → P k) : Vanish Q p := fun k hk => h k (hQ k hk)

theorem Vanish.zero (P : ℕ+ → Prop) : Vanish P 0 := fun _ _ => map_zero _

theorem Vanish.C (P : ℕ+ → Prop) (c : ℚ) : Vanish P (MvPolynomial.C c : CompleteRing) :=
  fun _ _ => pderiv_C

theorem Vanish.add {P : ℕ+ → Prop} {p q : CompleteRing} (hp : Vanish P p) (hq : Vanish P q) :
    Vanish P (p + q) := fun k hk => by rw [map_add, hp k hk, hq k hk, add_zero]

theorem Vanish.sub {P : ℕ+ → Prop} {p q : CompleteRing} (hp : Vanish P p) (hq : Vanish P q) :
    Vanish P (p - q) := fun k hk => by rw [map_sub, hp k hk, hq k hk, sub_zero]

theorem Vanish.mul {P : ℕ+ → Prop} {p q : CompleteRing} (hp : Vanish P p) (hq : Vanish P q) :
    Vanish P (p * q) :=
  fun k hk => by rw [pderiv_mul, hp k hk, hq k hk]; ring

theorem Vanish.sum {P : ℕ+ → Prop} {ι : Type*} (s : Finset ι) (f : ι → CompleteRing)
    (h : ∀ i ∈ s, Vanish P (f i)) : Vanish P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Vanish.zero P
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Vanish.prod_list {P : ℕ+ → Prop} (l : List CompleteRing) (h : ∀ p ∈ l, Vanish P p) :
    Vanish P l.prod := by
  induction l with
  | nil => simpa using Vanish.C P 1
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (List.mem_cons_self ..)).mul (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem Below.mono {B B' : ℕ} {p : CompleteRing} (h : Below B p) (hB : B ≤ B') : Below B' p :=
  Vanish.mono h fun _ hk => lt_of_le_of_lt hB hk

theorem Below.noVar {B C : ℕ} {p : CompleteRing} (h : Below B p) (hBC : B < C) : NoVar C p :=
  Vanish.mono h fun _ hk => lt_of_lt_of_le hBC hk

theorem NoVar.below {B : ℕ} {p : CompleteRing} (h : NoVar B p) : Below B p :=
  Vanish.mono h fun _ hk => hk.le

/-! ### Homogeneous components and derivatives -/

theorem pderiv_hom_succ (v : ℕ+) (n : ℕ) (f : CompleteRing) :
    pderiv v (homogeneousComponent (n + 1) f) = homogeneousComponent n (pderiv v f) := by
  classical
  ext m
  rw [coeff_pderiv, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_pderiv]
  have h : Finsupp.degree (m + Finsupp.single v 1) = Finsupp.degree m + 1 := by
    simp [map_add]
  by_cases hm : Finsupp.degree m = n
  · simp [h, hm]
  · simp [h, hm]

theorem Vanish.hom {P : ℕ+ → Prop} {p : CompleteRing} (h : Vanish P p) (n : ℕ) :
    Vanish P (homogeneousComponent n p) := by
  intro k hk
  cases n with
  | zero => rw [homogeneousComponent_zero, pderiv_C]
  | succ n => rw [pderiv_hom_succ, h k hk, map_zero]

theorem hc_mul_homog {i : ℕ} {p q : CompleteRing} (hp : p.IsHomogeneous i) (n : ℕ) :
    homogeneousComponent n (p * q) = if i ≤ n then p * homogeneousComponent (n - i) q else 0 := by
  classical
  by_cases hin : i ≤ n
  · rw [ite_eq_left hin]
    ext d
    rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
    by_cases hd : d.degree = n
    · rw [if_pos hd]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hxi : x.1.degree = i
      · have hs : x.1.degree + x.2.degree = n := by rw [← hd, ← hx, map_add]
        rw [coeff_homogeneousComponent, if_pos (by omega)]
      · rw [hp.coeff_eq_zero hxi]; simp
    · rw [if_neg hd]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hxi : x.1.degree = i
      · have hs : x.1.degree + x.2.degree = d.degree := by rw [← hx, map_add]
        rw [coeff_homogeneousComponent, if_neg (by omega)]; simp
      · rw [hp.coeff_eq_zero hxi]; simp
  · rw [ite_eq_right hin]
    ext d
    rw [coeff_homogeneousComponent, coeff_mul]
    by_cases hd : d.degree = n
    · rw [if_pos hd]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hxi : x.1.degree = i
      · have hs : x.1.degree + x.2.degree = n := by rw [← hd, ← hx, map_add]
        omega
      · rw [hp.coeff_eq_zero hxi]; simp
    · rw [if_neg hd]; simp

theorem hc_mul (p q : CompleteRing) (n : ℕ) :
    homogeneousComponent n (p * q) =
      ∑ i ∈ Finset.range (p.totalDegree + 1),
        if i ≤ n then homogeneousComponent i p * homogeneousComponent (n - i) q else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ => hc_mul_homog (homogeneousComponent_isHomogeneous i p) n

/-! ### Window sums over a list of spans -/

section Windows
open Finset

/-- The sum of the entries of `σ` in the cyclic-free window `[a, a + k)`, entries past the end
counting as zero. -/
def win (σ : List ℕ) (k a : ℕ) : ℕ := ∑ i ∈ Ico a (a + k), σ.getD i 0

/-- The maximum sum of `k` successive entries of `σ`. -/
def Mx (σ : List ℕ) (k : ℕ) : ℕ := (range (σ.length + 1 - k)).sup (win σ k)

/-- The largest window maximum over window sizes at most `t + 1`. -/
def Bd (σ : List ℕ) (t : ℕ) : ℕ := (range (t + 2)).sup (Mx σ)

theorem win_mono {σ : List ℕ} {a a' k k' : ℕ} (h1 : a' ≤ a) (h2 : a + k ≤ a' + k') :
    win σ k a ≤ win σ k' a' :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h1 h2)

theorem win_cons_succ (x : ℕ) (σ : List ℕ) (k a : ℕ) : win (x :: σ) k (a + 1) = win σ k a := by
  unfold win
  rw [show a + 1 + k = (a + k) + 1 by omega,
    ← Finset.sum_Ico_add' (fun i => (x :: σ).getD i 0) a (a + k) 1]
  simp

theorem win_cons_zero (x : ℕ) (σ : List ℕ) (k : ℕ) : win (x :: σ) (k + 1) 0 = x + win σ k 0 := by
  unfold win
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp [Finset.sum_range_succ', add_comm]

theorem win_zero_size (σ : List ℕ) (a : ℕ) : win σ 0 a = 0 := by simp [win]

theorem le_Mx {σ : List ℕ} {k a : ℕ} (h : a < σ.length + 1 - k) : win σ k a ≤ Mx σ k :=
  Finset.le_sup (f := win σ k) (mem_range.2 h)

theorem Mx_le {σ : List ℕ} {k B : ℕ} (h : ∀ a < σ.length + 1 - k, win σ k a ≤ B) : Mx σ k ≤ B :=
  Finset.sup_le fun a ha => h a (mem_range.1 ha)

theorem Mx_tail (x : ℕ) (σ : List ℕ) (k : ℕ) : Mx σ k ≤ Mx (x :: σ) k := by
  refine Mx_le fun a ha => ?_
  rw [← win_cons_succ x]
  exact le_Mx (by simp only [List.length_cons]; omega)

theorem Mx_cons (x : ℕ) (σ : List ℕ) {k : ℕ} (_hk1 : 1 ≤ k) (hk2 : k ≤ σ.length + 1) :
    Mx (x :: σ) k = max (win (x :: σ) k 0) (Mx σ k) := by
  apply le_antisymm
  · refine Mx_le fun a ha => ?_
    cases a with
    | zero => exact le_max_left _ _
    | succ a =>
      rw [win_cons_succ]
      exact le_max_of_le_right (le_Mx (by simp only [List.length_cons] at ha; omega))
  · refine max_le (le_Mx (by simp only [List.length_cons]; omega)) (Mx_tail x σ k)

theorem Mx_mono {σ : List ℕ} {k k' : ℕ} (h : k ≤ k') (h' : k' ≤ σ.length) :
    Mx σ k ≤ Mx σ k' := by
  refine Mx_le fun a ha => ?_
  refine (win_mono (a' := min a (σ.length - k')) (k' := k') (by omega) (by omega)).trans
    (le_Mx (by omega))

theorem Mx_strict {σ : List ℕ} (hpos : ∀ x ∈ σ, 0 < x) {k k' : ℕ} (h : k < k')
    (h' : k' ≤ σ.length) : Mx σ k < Mx σ k' := by
  obtain ⟨a0, ha0, he⟩ := Finset.exists_mem_eq_sup (range (σ.length + 1 - k))
    ⟨0, mem_range.2 (by omega)⟩ (win σ k)
  have ha0' := mem_range.1 ha0
  have hM : Mx σ k = win σ k a0 := he
  rw [hM]
  set a' := min a0 (σ.length - k') with ha'
  have hsub : Ico a0 (a0 + k) ⊆ Ico a' (a' + k') := Finset.Ico_subset_Ico (by omega) (by omega)
  have hcard : (Ico a0 (a0 + k)).card < (Ico a' (a' + k')).card := by simp; omega
  obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hjl : j < σ.length := by
    have := (Finset.mem_Ico.1 hj).2
    omega
  have hlt : win σ k a0 < win σ k' a' := by
    refine Finset.sum_lt_sum_of_subset hsub hj hjn ?_ (fun _ _ _ => Nat.zero_le _)
    rw [List.getD_eq_getElem _ _ hjl]
    exact hpos _ (List.getElem_mem _)
  exact hlt.trans_le (le_Mx (by omega))

theorem Mx_merge (x y : ℕ) (σ : List ℕ) (k : ℕ) :
    Mx ((x + y) :: σ) k ≤ Mx (x :: y :: σ) (k + 1) := by
  refine Mx_le fun a ha => ?_
  simp only [List.length_cons] at ha ⊢
  cases a with
  | zero =>
    cases k with
    | zero => rw [win_zero_size]; exact Nat.zero_le _
    | succ k =>
      rw [win_cons_zero]
      have h1 : win (x :: y :: σ) (k + 1 + 1) 0 ≤ Mx (x :: y :: σ) (k + 1 + 1) :=
        le_Mx (by simp only [List.length_cons]; omega)
      rw [win_cons_zero, win_cons_zero] at h1
      rw [← add_assoc] at h1
      exact h1
  | succ a =>
    rw [win_cons_succ]
    have h2 : win (y :: σ) k (a + 1) ≤ win (y :: σ) (k + 1) a := win_mono (by omega) (by omega)
    rw [win_cons_succ] at h2
    have h3 : win (x :: y :: σ) (k + 1) (a + 1) ≤ Mx (x :: y :: σ) (k + 1) :=
      le_Mx (by simp only [List.length_cons]; omega)
    rw [win_cons_succ] at h3
    exact h2.trans h3

theorem Bd_mono {σ : List ℕ} {v t : ℕ} (h : v ≤ t) : Bd σ v ≤ Bd σ t :=
  Finset.sup_mono (Finset.range_mono (by omega))

theorem Mx_le_Bd {σ : List ℕ} {k t : ℕ} (h : k ≤ t + 1) : Mx σ k ≤ Bd σ t :=
  Finset.le_sup (f := Mx σ) (mem_range.2 (by omega))

theorem Bd_eq {σ : List ℕ} {t : ℕ} (h : t + 1 ≤ σ.length) : Bd σ t = Mx σ (t + 1) :=
  le_antisymm
    (Finset.sup_le fun k hk => Mx_mono (by have := mem_range.1 hk; omega) h)
    (Mx_le_Bd le_rfl)

theorem Bd_lt {σ : List ℕ} (hpos : ∀ x ∈ σ, 0 < x) {v t : ℕ} (hvt : v < t)
    (ht : t + 1 ≤ σ.length) : Bd σ v < Bd σ t := by
  rw [Bd_eq ht]
  have h0 : 0 < Mx σ (t + 1) :=
    lt_of_le_of_lt (Nat.zero_le _) (Mx_strict hpos (Nat.succ_pos t) ht)
  refine (Finset.sup_lt_iff h0).2 fun k hk => Mx_strict hpos ?_ ht
  have := mem_range.1 hk
  omega

theorem Bd_tail (x : ℕ) (σ : List ℕ) (t : ℕ) : Bd σ t ≤ Bd (x :: σ) t :=
  Finset.sup_le fun k hk =>
    (Mx_tail x σ k).trans (Mx_le_Bd (by have := mem_range.1 hk; omega))

theorem Bd_merge (x y : ℕ) (σ : List ℕ) (t : ℕ) : Bd ((x + y) :: σ) t ≤ Bd (x :: y :: σ) (t + 1) :=
  Finset.sup_le fun k hk =>
    (Mx_merge x y σ k).trans (Mx_le_Bd (by have := mem_range.1 hk; omega))

theorem Bd_head (x : ℕ) (σ : List ℕ) (t : ℕ) : x ≤ Bd (x :: σ) t := by
  have h1 : win (x :: σ) 1 0 ≤ Mx (x :: σ) 1 := le_Mx (by simp only [List.length_cons]; omega)
  have h2 : win (x :: σ) 1 0 = x := by simp [win]
  exact (h2 ▸ h1).trans (Mx_le_Bd (by omega))

theorem Bd_two {x y : ℕ} (σ : List ℕ) (hy : 0 < y) {t : ℕ} (ht : 1 ≤ t) :
    x < Bd (x :: y :: σ) t := by
  have h1 : win (x :: y :: σ) 2 0 ≤ Mx (x :: y :: σ) 2 :=
    le_Mx (by simp only [List.length_cons]; omega)
  have h2 : win (x :: y :: σ) 2 0 = x + y := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, win_cons_zero]
    simp [win]
  have := h2 ▸ h1
  have h3 := this.trans (Mx_le_Bd (σ := x :: y :: σ) (k := 2) (t := t) (by omega))
  omega

end Windows

section MergeLists
variable {n m : ℕ} (P : Profile n) (Q : Profile m)

theorem merge_xi_succ (i : Fin (n + m)) :
    (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).xi i.succ =
      if h : i.val < n then P.xi ⟨i.val + 1, by omega⟩ + Q.xi 0
      else Q.xi ⟨i.val - n + 1, by omega⟩ := by
  rw [SkewClassInflation.Profile.merge, congrFun (contract_beta _ _).1]
  by_cases h : i.val < n
  · rw [dif_pos h]
    have h1 : (⟨n, by omega⟩ : Fin (n + m + 1)).succ.succAbove i.succ =
        (⟨i.val + 1, by omega⟩ : Fin (n + m + 2)) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val + 1 < n + 1; omega)]
      rfl
    rw [h1]
    have := SkewClassInflation.Profile.join_xi_left P Q 0 (P.r_pos _) (Q.r_pos _)
      ⟨i.val + 1, by omega⟩
    simpa using this
  · rw [dif_neg h]
    have h1 : (⟨n, by omega⟩ : Fin (n + m + 1)).succ.succAbove i.succ =
        (⟨n + 1 + (i.val - n + 1), by omega⟩ : Fin (n + m + 2)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change n + 1 ≤ i.val + 1; omega)]
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [h1]
    exact SkewClassInflation.Profile.join_xi_right P Q 0 (P.r_pos _) (Q.r_pos _) ⟨i.val - n + 1, by omega⟩

theorem merge_zeta_castSucc (i : Fin (n + m)) :
    (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).zeta i.castSucc =
      if h : i.val < n then P.zeta ⟨i.val, by omega⟩ + Q.xi 0
      else Q.zeta ⟨i.val - n, by omega⟩ := by
  rw [SkewClassInflation.Profile.merge, congrFun (contract_beta _ _).2]
  by_cases h : i.val < n
  · rw [dif_pos h]
    have h1 : (⟨n, by omega⟩ : Fin (n + m + 1)).castSucc.succAbove i.castSucc =
        (⟨i.val, by omega⟩ : Fin (n + m + 2)) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by change i.val < n; omega)]
      rfl
    rw [h1]
    have := SkewClassInflation.Profile.join_zeta_left P Q 0 (P.r_pos _) (Q.r_pos _)
      ⟨i.val, by omega⟩
    simpa using this
  · rw [dif_neg h]
    have h1 : (⟨n, by omega⟩ : Fin (n + m + 1)).castSucc.succAbove i.castSucc =
        (⟨n + 1 + (i.val - n), by omega⟩ : Fin (n + m + 2)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by change n ≤ i.val; omega)]
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    rw [h1]
    exact SkewClassInflation.Profile.join_zeta_right P Q 0 (P.r_pos _) (Q.r_pos _) ⟨i.val - n, by omega⟩

theorem det_split' {R : Type*} [CommRing R] {a b : ℕ} (M : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (h : ∀ (i : Fin a) (j : Fin b), M (Fin.natAdd a j) (Fin.castAdd b i) = 0) :
    M.det = (M.submatrix (Fin.castAdd b) (Fin.castAdd b)).det *
      (M.submatrix (Fin.natAdd a) (Fin.natAdd a)).det := by
  have e : M.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (M.submatrix (Fin.castAdd b) (Fin.castAdd b))
        (M.submatrix (Fin.castAdd b) (Fin.natAdd a)) 0
        (M.submatrix (Fin.natAdd a) (Fin.natAdd a)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [Matrix.fromBlocks, h, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, e, Matrix.det_fromBlocks_zero₂₁]

/-- The complementary minor of a merger is the product of the complementary minors. -/
theorem merge_minor :
    betaDet (fun i : Fin (n + m) =>
        (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).xi i.succ)
      (fun i : Fin (n + m) =>
        (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).zeta i.castSucc) =
    betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) *
      betaDet (fun i : Fin m => Q.xi i.succ) (fun i : Fin m => Q.zeta i.castSucc) := by
  unfold betaDet
  rw [det_split']
  · congr 1
    · congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, merge_xi_succ, merge_zeta_castSucc,
        Fin.val_castAdd, i.isLt, j.isLt, dite_true]
      have h1 : P.xi ⟨i.val + 1, by omega⟩ = P.xi i.succ := rfl
      have h2 : P.zeta ⟨j.val, by omega⟩ = P.zeta j.castSucc := rfl
      rw [h1, h2, show P.xi i.succ + Q.xi 0 - (P.zeta j.castSucc + Q.xi 0) =
        P.xi i.succ - P.zeta j.castSucc by ring]
    · congr 1
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, merge_xi_succ, merge_zeta_castSucc,
        Fin.val_natAdd]
      rw [dif_neg (by omega), dif_neg (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rfl
  · intro i j
    simp only [Matrix.of_apply, merge_xi_succ, merge_zeta_castSucc, Fin.val_natAdd,
      Fin.val_castAdd]
    rw [dif_neg (by omega), dif_pos i.isLt]
    apply hh_of_neg
    have h1 : Q.xi ⟨n + j.val - n + 1, by omega⟩ < Q.xi 0 :=
      Q.xi_strictAnti (by rw [Fin.lt_def]; simp only [Fin.val_zero]; omega)
    have h2 := P.zeta_nonneg ⟨i.val, by omega⟩
    omega

end MergeLists


/-! ### The reverse lexicographic monomial order -/

/-- The lexicographic monomial order with larger generator indices first. -/
noncomputable def revLex : MonomialOrder ℕ+ where
  syn := Lex (ℕ+ᵒᵈ →₀ ℕ)
  toSyn := (Finsupp.domCongr (OrderDual.toDual : ℕ+ ≃ ℕ+ᵒᵈ)).trans
    { toEquiv := toLex, map_add' := toLex_add }
  toSyn_monotone := by
    intro a b hab
    refine Finsupp.toLex_monotone ?_
    intro i
    exact hab (OrderDual.ofDual i)

open scoped MonomialOrder

theorem revLex_lt (σ : ℕ+) (d e : ℕ+ →₀ ℕ) (hd : ∀ u : ℕ+, σ ≤ u → d u = 0)
    (he : ∀ u : ℕ+, σ < u → e u = 0) (hσ : 0 < e σ) : d ≺[revLex] e := by
  show toLex (Finsupp.equivMapDomain (OrderDual.toDual : ℕ+ ≃ ℕ+ᵒᵈ) d) <
    toLex (Finsupp.equivMapDomain (OrderDual.toDual : ℕ+ ≃ ℕ+ᵒᵈ) e)
  rw [Finsupp.Lex.lt_iff]
  refine ⟨OrderDual.toDual σ, ?_, ?_⟩
  · intro j hj
    have hj' : σ < OrderDual.ofDual j := hj
    simp [Finsupp.equivMapDomain_apply, hd _ hj'.le, he _ hj']
  · simp [Finsupp.equivMapDomain_apply, hd σ le_rfl, hσ]

/-- A polynomial with no generator of index at least `B` has no such exponent in its support. -/
theorem NoVar.support {B : ℕ} {p : CompleteRing} (h : NoVar B p) {d : ℕ+ →₀ ℕ}
    (hd : d ∈ p.support) (u : ℕ+) (hu : B ≤ (u : ℕ)) : d u = 0 := by
  classical
  by_contra hne
  have hle : Finsupp.single u 1 ≤ d := by
    rw [Finsupp.single_le_iff]
    exact Nat.pos_of_ne_zero hne
  have hc := coeff_pderiv (i := u) p (d - Finsupp.single u 1)
  rw [tsub_add_cancel_of_le hle, h u hu, AddMonoidAlgebra.coeff_zero] at hc
  have h0 : p.coeff d ≠ 0 := mem_support_iff.mp hd
  exact h0 (by
    have := hc.symm
    rcases mul_eq_zero.mp this with h1 | h1
    · exact h1
    · exact absurd h1 (by positivity))

theorem NoVar.degree_apply {B : ℕ} {p : CompleteRing} (h : NoVar B p) (u : ℕ+)
    (hu : B ≤ (u : ℕ)) : revLex.degree p u = 0 := by
  by_cases hp : p = 0
  · simp [hp, MonomialOrder.degree_zero]
  · exact h.support (revLex.degree_mem_support hp) u hu

/-! ### Letters: span, top polynomial, top coefficient -/

/-- The span of a letter, as a positive generator index. -/
noncomputable def sp (X : ConnectedProfile) : ℕ+ := X.2.topVar

/-- The span as a natural number. -/
noncomputable def spN (X : ConnectedProfile) : ℕ := (sp X : ℕ)

/-- The row count of a letter. -/
def rowsOf (X : ConnectedProfile) : ℕ := X.1 + 1

/-- The partial derivative of the Schur function at the top generator. -/
noncomputable def uu (X : ConnectedProfile) : CompleteRing := pderiv (sp X) (atomSchur X)

/-- The coefficient of the top generator in the top polynomial. -/
noncomputable def kk (X : ConnectedProfile) : CompleteRing := pderiv (sp X) (topPoly X)

/-- The complementary minor of the corner entry. -/
noncomputable def minorOf (X : ConnectedProfile) : CompleteRing :=
  betaDet (fun i : Fin X.1 => X.2.xi i.succ) (fun i : Fin X.1 => X.2.zeta i.castSucc)

theorem spN_pos (X : ConnectedProfile) : 0 < spN X := (sp X).pos

theorem atomSchur_eq (X : ConnectedProfile) : atomSchur X = X.2.schur :=
  X.2.toBetaDiagram_schur

theorem spN_cast (X : ConnectedProfile) : ((spN X : ℕ) : ℤ) = X.2.xi 0 := X.2.topVar_coe

theorem below_atomSchur (X : ConnectedProfile) : Below (spN X) (atomSchur X) := by
  intro k hk
  rw [atomSchur_eq]
  apply X.2.pderiv_schur_of_gt
  rw [← spN_cast]
  exact_mod_cast hk

theorem below_topPoly (X : ConnectedProfile) : Below (spN X) (topPoly X) :=
  Vanish.hom (below_atomSchur X) _

theorem totalDegree_pderiv_le (v : ℕ+) (f : CompleteRing) :
    (pderiv v f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have h0 : f.coeff (d + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hd
  have h : Finsupp.degree (d + Finsupp.single v 1) ≤ f.totalDegree :=
    le_totalDegree (mem_support_iff.mpr h0)
  have h' : Finsupp.degree d ≤ f.totalDegree - 1 := by
    rw [map_add, Finsupp.degree_single] at h
    omega
  exact h'
  

theorem kk_eq (X : ConnectedProfile) : kk X = homogeneousComponent X.1 (uu X) :=
  pderiv_hom_succ _ _ _

theorem uu_eq (X : ConnectedProfile) : uu X = (-1) ^ X.1 * minorOf X := by
  rw [uu, atomSchur_eq]
  exact X.2.pderiv_schur_top

theorem noVar_minor (X : ConnectedProfile) : NoVar (spN X) (minorOf X) := by
  intro k hk
  unfold minorOf betaDet
  apply SkewJacobiNegative.Gluing.pderiv_det_eq_zero
  intro i j
  apply pderiv_hh_of_ne
  have h1 : X.2.xi i.succ < X.2.xi 0 := X.2.xi_strictAnti (Fin.succ_pos i)
  have h2 := X.2.zeta_nonneg j.castSucc
  have h3 : ((spN X : ℕ) : ℤ) ≤ ((k : ℕ) : ℤ) := by exact_mod_cast hk
  rw [spN_cast] at h3
  show X.2.xi i.succ - X.2.zeta j.castSucc ≠ _
  omega

theorem vanish_neg_one_pow {P : ℕ+ → Prop} (n : ℕ) : Vanish P ((-1 : CompleteRing) ^ n) := by
  intro k _
  rcases neg_one_pow_eq_or CompleteRing n with h | h <;> simp [h]

theorem noVar_uu (X : ConnectedProfile) : NoVar (spN X) (uu X) := by
  rw [uu_eq]
  exact (vanish_neg_one_pow _).mul (noVar_minor X)

theorem noVar_kk (X : ConnectedProfile) : NoVar (spN X) (kk X) := by
  rw [kk_eq]
  exact (noVar_uu X).hom _

theorem totalDegree_uu (X : ConnectedProfile) : (uu X).totalDegree ≤ X.1 := by
  have h := totalDegree_pderiv_le (sp X) (atomSchur X)
  rw [atomSchur_totalDegree] at h
  exact h

/-- The span of a merger is the sum of the spans. -/
theorem merge_xi_zero {n m : ℕ} (P : Profile n) (Q : Profile m) :
    (SkewClassInflation.Profile.merge P Q 0 (P.r_pos _) (Q.r_pos _)).xi 0 = P.xi 0 + Q.xi 0 := by
  rw [SkewClassInflation.Profile.merge, congrFun (contract_beta _ _).1]
  have h1 : (⟨n, by omega⟩ : Fin (n + m + 1)).succ.succAbove 0 = 0 := rfl
  rw [h1]
  have := SkewClassInflation.Profile.join_xi_left P Q 0 (P.r_pos _) (Q.r_pos _) 0
  simpa using this

theorem spN_merge (X Y : ConnectedProfile) : spN (atomMerge X Y) = spN X + spN Y := by
  have h : ((spN (atomMerge X Y) : ℕ) : ℤ) = ((spN X + spN Y : ℕ) : ℤ) := by
    rw [spN_cast, Nat.cast_add, spN_cast, spN_cast]
    exact merge_xi_zero X.2 Y.2
  exact_mod_cast h

theorem minor_merge (X Y : ConnectedProfile) :
    minorOf (atomMerge X Y) = minorOf X * minorOf Y := merge_minor X.2 Y.2

theorem uu_merge (X Y : ConnectedProfile) : uu (atomMerge X Y) = uu X * uu Y := by
  rw [uu_eq, uu_eq, uu_eq, minor_merge]
  change (-1 : CompleteRing) ^ (X.1 + Y.1) * _ = _
  rw [pow_add]
  ring

theorem kk_merge (X Y : ConnectedProfile) : kk (atomMerge X Y) = kk X * kk Y := by
  rw [kk_eq, kk_eq, kk_eq, uu_merge]
  exact homogeneousComponent_add_mul _ _ (totalDegree_uu X) (totalDegree_uu Y)

/-! ### Row sums and the degree of a cluster sum -/

/-- The total row count of a word. -/
def rowSum (ℓ : List ConnectedProfile) : ℕ := (ℓ.map rowsOf).sum

theorem rowSum_cons (X : ConnectedProfile) (L : List ConnectedProfile) :
    rowSum (X :: L) = rowsOf X + rowSum L := by simp [rowSum]

theorem rowsOf_pos (X : ConnectedProfile) : 1 ≤ rowsOf X := Nat.succ_pos _

theorem length_le_rowSum (ℓ : List ConnectedProfile) : ℓ.length ≤ rowSum ℓ := by
  induction ℓ with
  | nil => simp [rowSum]
  | cons X L ih =>
    rw [rowSum_cons, List.length_cons]
    have := rowsOf_pos X
    omega

theorem atomFold_rows (X : ConnectedProfile) (L : List ConnectedProfile) :
    (atomFold X L).1 + 1 = rowSum (X :: L) := by
  induction L generalizing X with
  | nil => simp [atomFold, rowSum, rowsOf]
  | cons Y L ih =>
    have h := ih Y
    rw [rowSum_cons, atomFold]
    change X.1 + (atomFold Y L).1 + 1 + 1 = rowsOf X + rowSum (Y :: L)
    unfold rowsOf
    omega

theorem totalDegree_clusterSum (X : ConnectedProfile) (L : List ConnectedProfile) :
    (clusterSum X L).totalDegree = rowSum (X :: L) := by
  rw [← schur_atomFold, atomSchur_totalDegree, atomFold_rows]

theorem hc_clusterSum_eq_zero {X : ConnectedProfile} {L : List ConnectedProfile} {n : ℕ}
    (h : rowSum (X :: L) < n) : homogeneousComponent n (clusterSum X L) = 0 :=
  homogeneousComponent_eq_zero _ _ (by rw [totalDegree_clusterSum]; exact h)

theorem rowSum_merge (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    rowSum (atomMerge X Y :: L) + 1 = rowSum (X :: Y :: L) := by
  rw [rowSum_cons, rowSum_cons, rowSum_cons]
  change X.1 + Y.1 + 1 + rowSum L + 1 = (X.1 + 1) + ((Y.1 + 1) + rowSum L)
  omega

theorem spans_merge (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    (atomMerge X Y :: L).map spN = (spN X + spN Y) :: L.map spN := by
  simp [spN_merge]

theorem clusterSum_cons (X Y : ConnectedProfile) (L : List ConnectedProfile) :
    clusterSum X (Y :: L) = atomSchur X * clusterSum Y L - clusterSum (atomMerge X Y) L := rfl

theorem win_le_sum (σ : List ℕ) (k a : ℕ) : win σ k a ≤ σ.sum := by
  induction σ generalizing a k with
  | nil => simp [win]
  | cons x σ ih =>
    cases a with
    | zero =>
      cases k with
      | zero => rw [win_zero_size]; exact Nat.zero_le _
      | succ k => rw [win_cons_zero, List.sum_cons]; exact Nat.add_le_add_left (ih k 0) x
    | succ a => rw [win_cons_succ, List.sum_cons]; exact (ih k a).trans (Nat.le_add_left _ _)

theorem Bd_le_sum (σ : List ℕ) (t : ℕ) : Bd σ t ≤ σ.sum := by
  refine Finset.sup_le fun k _ => Finset.sup_le fun a _ => win_le_sum σ k a

theorem hpos_spans (ℓ : List ConnectedProfile) : ∀ x ∈ ℓ.map spN, 0 < x := by
  intro x hx
  obtain ⟨A, _, rfl⟩ := List.mem_map.mp hx
  exact spN_pos A

/-- The generators of a component of degree `n` are bounded by the window maximum. -/
theorem below_component (L : List ConnectedProfile) (X : ConnectedProfile) (n : ℕ)
    (hn : n ≤ rowSum (X :: L)) :
    Below (Bd ((X :: L).map spN) (rowSum (X :: L) - n))
      (homogeneousComponent n (clusterSum X L)) := by
  induction L generalizing X n with
  | nil =>
    have : Below (spN X) (homogeneousComponent n (atomSchur X)) :=
      Vanish.hom (below_atomSchur X) n
    refine Below.mono this ?_
    simpa using Bd_head (spN X) [] (rowSum [X] - n)
  | cons Y L ih =>
    rw [clusterSum_cons, map_sub]
    have hR : rowSum (X :: Y :: L) = rowsOf X + rowSum (Y :: L) := rowSum_cons _ _
    have hσ : (X :: Y :: L).map spN = spN X :: (Y :: L).map spN := rfl
    refine Vanish.sub ?_ ?_
    · rw [hc_mul]
      refine Vanish.sum _ _ fun i hi => ?_
      split_ifs with hin
      · refine Vanish.mul ?_ ?_
        · refine Below.mono (Vanish.hom (below_atomSchur X) i) ?_
          rw [hσ]; exact Bd_head _ _ _
        · by_cases hle : n - i ≤ rowSum (Y :: L)
          · have h1 := ih Y (n - i) hle
            refine Below.mono h1 ?_
            have hi' := Finset.mem_range.mp hi
            rw [atomSchur_totalDegree] at hi'
            have : rowSum (Y :: L) - (n - i) ≤ rowSum (X :: Y :: L) - n := by
              change i < X.1 + 1 + 1 at hi'
              rw [hR]; unfold rowsOf; omega
            rw [hσ]
            exact (Bd_mono this).trans (Bd_tail _ _ _)
          · rw [hc_clusterSum_eq_zero (by omega)]
            exact Vanish.zero _
      · exact Vanish.zero _
    · by_cases hle : n ≤ rowSum (atomMerge X Y :: L)
      · have h1 := ih (atomMerge X Y) n hle
        refine Below.mono h1 ?_
        have hm := rowSum_merge X Y L
        have : rowSum (atomMerge X Y :: L) - n + 1 = rowSum (X :: Y :: L) - n := by omega
        rw [spans_merge] at *
        rw [← this]
        have h2 := Bd_merge (spN X) (spN Y) ((L).map spN) (rowSum (atomMerge X Y :: L) - n)
        simpa [spans_merge] using h2
      · rw [hc_clusterSum_eq_zero (by omega)]
        exact Vanish.zero _

/-! ### The window coefficient -/

/-- The window product: letters inside the window `[a, a + m)` contribute their top coefficient,
the others their top polynomial. -/
noncomputable def sel : List ConnectedProfile → ℕ → ℕ → CompleteRing
  | [], _, _ => 1
  | Z :: ℓ, m, a =>
      if a = 0 then (if m = 0 then topPoly Z * sel ℓ 0 0 else kk Z * sel ℓ (m - 1) 0)
      else topPoly Z * sel ℓ m (a - 1)

theorem sel_cons_zero_succ (Z : ConnectedProfile) (ℓ : List ConnectedProfile) (m : ℕ) :
    sel (Z :: ℓ) (m + 1) 0 = kk Z * sel ℓ m 0 := by simp [sel]

theorem sel_cons_succ (Z : ConnectedProfile) (ℓ : List ConnectedProfile) (m a : ℕ) :
    sel (Z :: ℓ) m (a + 1) = topPoly Z * sel ℓ m a := by simp [sel]

theorem sel_cons_zero_zero (Z : ConnectedProfile) (ℓ : List ConnectedProfile) :
    sel (Z :: ℓ) 0 0 = topPoly Z * sel ℓ 0 0 := by simp [sel]

theorem sel_zero (ℓ : List ConnectedProfile) (a : ℕ) : sel ℓ 0 a = (ℓ.map topPoly).prod := by
  induction ℓ generalizing a with
  | nil => rfl
  | cons Z ℓ ih =>
    cases a with
    | zero => rw [sel_cons_zero_zero, ih]; simp
    | succ a => rw [sel_cons_succ, ih]; simp

theorem win_length (σ : List ℕ) : win σ σ.length 0 = σ.sum := by
  induction σ with
  | nil => simp [win]
  | cons x σ ih => rw [List.length_cons, win_cons_zero, ih, List.sum_cons]

theorem partA_succ (X Y : ConnectedProfile) (L : List ConnectedProfile) (t : ℕ) (v : ℕ+)
    (ht : t + 1 ≤ L.length + 1)
    (hv : Bd ((X :: Y :: L).map spN) (t + 1) ≤ (v : ℕ)) :
    pderiv v (homogeneousComponent (rowSum (X :: Y :: L) - (t + 1))
        (atomSchur X * clusterSum Y L)) =
      topPoly X * pderiv v (homogeneousComponent (rowSum (Y :: L) - (t + 1))
        (clusterSum Y L)) := by
  classical
  have hlen : t + 2 ≤ (X :: Y :: L).length := by simp only [List.length_cons]; omega
  have hX : spN X < (v : ℕ) :=
    lt_of_lt_of_le (Bd_two (x := spN X) (L.map spN) (spN_pos Y) (by omega)) hv
  have hlen' : t + 1 + 1 ≤ ((X :: Y :: L).map spN).length := by simpa using hlen
  have hlt : Bd ((Y :: L).map spN) t < (v : ℕ) :=
    lt_of_le_of_lt (Bd_tail (spN X) ((Y :: L).map spN) t)
      (lt_of_lt_of_le (Bd_lt (hpos_spans (X :: Y :: L)) (Nat.lt_succ_self t) hlen') hv)
  have hR : rowSum (X :: Y :: L) = rowsOf X + rowSum (Y :: L) := rowSum_cons _ _
  have hRY : t + 1 ≤ rowSum (Y :: L) := by
    have := length_le_rowSum (Y :: L)
    simp only [List.length_cons] at this
    omega
  have hrows : rowsOf X = X.1 + 1 := rfl
  rw [hc_mul, atomSchur_totalDegree, map_sum, Finset.sum_eq_single (X.1 + 1)]
  · have hle : X.1 + 1 ≤ rowSum (X :: Y :: L) - (t + 1) := by omega
    rw [ite_eq_left hle, pderiv_mul,
      (Vanish.hom (below_atomSchur X) (X.1 + 1)) v hX, zero_mul, zero_add]
    have e : rowSum (X :: Y :: L) - (t + 1) - (X.1 + 1) = rowSum (Y :: L) - (t + 1) := by omega
    rw [e]
    rfl
  · intro i hi hne
    have hi' : i ≤ X.1 := by rw [Finset.mem_range] at hi; omega
    by_cases hin : i ≤ rowSum (X :: Y :: L) - (t + 1)
    · rw [ite_eq_left hin]
      by_cases hz : rowSum (Y :: L) < rowSum (X :: Y :: L) - (t + 1) - i
      · rw [hc_clusterSum_eq_zero hz, mul_zero, map_zero]
      · have hB := below_component L Y (rowSum (X :: Y :: L) - (t + 1) - i) (by omega)
        have hle : Bd ((Y :: L).map spN)
            (rowSum (Y :: L) - (rowSum (X :: Y :: L) - (t + 1) - i)) < (v : ℕ) :=
          lt_of_le_of_lt (Bd_mono (by omega)) hlt
        rw [pderiv_mul, (Vanish.hom (below_atomSchur X) i) v hX, hB v hle, mul_zero, zero_mul,
          add_zero]
    · rw [ite_eq_right hin, map_zero]
  · intro h
    exact absurd (by simp) h

theorem win_succ_left (σ : List ℕ) (k a : ℕ) :
    win σ (k + 1) a = σ.getD a 0 + win σ k (a + 1) := by
  unfold win
  rw [show a + (k + 1) = (a + 1) + k by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem win_lt_succ {σ : List ℕ} (hpos : ∀ x ∈ σ, 0 < x) {k a : ℕ} (ha : a < σ.length) :
    win σ k (a + 1) < win σ (k + 1) a := by
  rw [win_succ_left, List.getD_eq_getElem _ _ ha]
  have := hpos _ (List.getElem_mem ha)
  omega

/-- The top generator of the window product. -/
theorem pderiv_top (X : ConnectedProfile) (v : ℕ+) (hv : spN X ≤ (v : ℕ)) :
    pderiv v (topPoly X) = if (v : ℕ) = spN X then kk X else 0 := by
  by_cases h : (v : ℕ) = spN X
  · rw [ite_eq_left h]
    have : v = sp X := PNat.eq h
    subst this
    rfl
  · rw [ite_eq_right h]
    exact below_topPoly X v (lt_of_le_of_ne hv (Ne.symm h))

theorem hc_full (X : ConnectedProfile) (L : List ConnectedProfile) :
    homogeneousComponent (rowSum (X :: L)) (clusterSum X L) = ((X :: L).map topPoly).prod := by
  rw [← topPoly_atomFold, topPoly, ← atomFold_rows, schur_atomFold]

/-- The window coefficient sum at cost `t`, evaluated at the generator index `v`. -/
noncomputable def coefSum (ℓ : List ConnectedProfile) (t v : ℕ) : CompleteRing :=
  ∑ a ∈ Finset.range (ℓ.length - t),
    if win (ℓ.map spN) (t + 1) a = v then sel ℓ (t + 1) a else 0

theorem coefSum_cons_zero (X Y : ConnectedProfile) (L : List ConnectedProfile) (v : ℕ) :
    coefSum (X :: Y :: L) 0 v =
      (if spN X = v then kk X * sel (Y :: L) 0 0 else 0) +
        topPoly X * coefSum (Y :: L) 0 v := by
  unfold coefSum
  simp only [List.length_cons, Nat.sub_zero]
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [List.map_cons, zero_add, win_cons_succ, sel_cons_succ]
    split_ifs <;> simp

theorem coefSum_nil (t v : ℕ) : coefSum [] t v = 0 := by simp [coefSum]

theorem coefSum_single (Z : ConnectedProfile) (v : ℕ) :
    coefSum [Z] 0 v = if spN Z = v then kk Z else 0 := by
  unfold coefSum
  simp [win, sel]

theorem pderiv_prod_top (ℓ : List ConnectedProfile) (v : ℕ+)
    (hv : ∀ Z ∈ ℓ, spN Z ≤ (v : ℕ)) :
    pderiv v (ℓ.map topPoly).prod = coefSum ℓ 0 v := by
  induction ℓ with
  | nil => rw [coefSum_nil]; simp
  | cons X L ih =>
    have hX := hv X (List.mem_cons_self ..)
    have hL : ∀ Z ∈ L, spN Z ≤ (v : ℕ) := fun Z hZ => hv Z (List.mem_cons_of_mem _ hZ)
    rw [List.map_cons, List.prod_cons, pderiv_mul, ih hL, pderiv_top X v hX]
    cases L with
    | nil =>
      rw [coefSum_single, coefSum_nil]
      simp [eq_comm]
    | cons Y L =>
      rw [coefSum_cons_zero, ← sel_zero (Y :: L) 0]
      by_cases h : (v : ℕ) = spN X
      · simp [h]
      · simp [h, Ne.symm h]

theorem coefSum_cons_succ (X Y : ConnectedProfile) (L : List ConnectedProfile) (c v : ℕ)
    (hc : c ≤ L.length) :
    coefSum (X :: Y :: L) (c + 1) v =
      (if win ((X :: Y :: L).map spN) (c + 2) 0 = v then kk X * sel (Y :: L) (c + 1) 0 else 0) +
        topPoly X * coefSum (Y :: L) (c + 1) v := by
  unfold coefSum
  have e : (X :: Y :: L).length - (c + 1) = (L.length - c) + 1 := by
    simp only [List.length_cons]; omega
  rw [e, Finset.sum_range_succ', add_comm]
  congr 1
  · rw [Finset.mul_sum]
    have e2 : (Y :: L).length - (c + 1) = L.length - c := by simp only [List.length_cons]; omega
    rw [e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [List.map_cons, win_cons_succ, sel_cons_succ]
    split_ifs <;> simp
  
theorem coefSum_merge (X Y : ConnectedProfile) (L : List ConnectedProfile) (c v : ℕ)
    (hc : c ≤ L.length) (hv : Bd ((X :: Y :: L).map spN) (c + 1) ≤ v) :
    coefSum (atomMerge X Y :: L) c v =
      if win ((X :: Y :: L).map spN) (c + 2) 0 = v then kk X * kk Y * sel L c 0 else 0 := by
  unfold coefSum
  have e : (atomMerge X Y :: L).length - c = (L.length - c) + 1 := by
    simp only [List.length_cons]; omega
  rw [e, Finset.sum_range_succ', add_comm]
  have hz : ∀ a ∈ Finset.range (L.length - c),
      (if win ((atomMerge X Y :: L).map spN) (c + 1) (a + 1) = v then
        sel (atomMerge X Y :: L) (c + 1) (a + 1) else 0) = 0 := by
    intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [ite_eq_right]
    intro heq
    have h1 : win ((atomMerge X Y :: L).map spN) (c + 1) (a + 1) ≤ Mx (L.map spN) (c + 1) := by
      simp only [List.map_cons, win_cons_succ]
      exact le_Mx (by simp only [List.length_map]; omega)
    have h2 : Mx (L.map spN) (c + 1) ≤ Mx ((Y :: L).map spN) (c + 1) := Mx_tail _ _ _
    have h3 : Mx ((Y :: L).map spN) (c + 1) < Mx ((Y :: L).map spN) (c + 2) :=
      Mx_strict (hpos_spans (Y :: L)) (Nat.lt_succ_self _) (by simp; omega)
    have h4 : Mx ((Y :: L).map spN) (c + 2) ≤ Mx ((X :: Y :: L).map spN) (c + 2) := by
      exact Mx_tail _ _ _
    have h5 := Mx_le_Bd (σ := (X :: Y :: L).map spN) (k := c + 2) (t := c + 1) le_rfl
    omega
  rw [Finset.sum_eq_zero hz, add_zero]
  have hw : win ((atomMerge X Y :: L).map spN) (c + 1) 0 =
      win ((X :: Y :: L).map spN) (c + 2) 0 := by
    simp only [List.map_cons, spN_merge]
    rw [win_cons_zero, show c + 2 = (c + 1) + 1 from rfl, win_cons_zero, win_cons_zero]
    ring
  rw [hw, sel_cons_zero_succ, kk_merge]

theorem getD_le_Bd {σ : List ℕ} {i : ℕ} (hi : i < σ.length) (t : ℕ) : σ.getD i 0 ≤ Bd σ t := by
  have h1 : win σ 1 i = σ.getD i 0 := by simp [win]
  have h2 : win σ 1 i ≤ Mx σ 1 := le_Mx (by omega)
  exact (h1 ▸ h2).trans (Mx_le_Bd (by omega))

theorem spN_le_Bd (ℓ : List ConnectedProfile) {Z : ConnectedProfile} (hZ : Z ∈ ℓ) (t : ℕ) :
    spN Z ≤ Bd (ℓ.map spN) t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hZ
  have hi' : i < (ℓ.map spN).length := by simpa using hi
  have := getD_le_Bd (σ := ℓ.map spN) (i := i) hi' t
  rwa [List.getD_eq_getElem _ _ hi', List.getElem_map] at this

theorem pderiv_hc_zero (X : ConnectedProfile) (L : List ConnectedProfile) (v : ℕ+)
    (hv : Bd ((X :: L).map spN) 0 ≤ (v : ℕ)) :
    pderiv v (homogeneousComponent (rowSum (X :: L) - 0) (clusterSum X L)) =
      (-1) ^ 0 * coefSum (X :: L) 0 v := by
  rw [Nat.sub_zero, hc_full, pow_zero, one_mul]
  refine pderiv_prod_top _ v fun Z hZ => ?_
  exact (spN_le_Bd (X :: L) hZ 0).trans hv

theorem rowSum_sub_merge (X Y : ConnectedProfile) (L : List ConnectedProfile) (c : ℕ)
    (hc : c ≤ rowSum (atomMerge X Y :: L)) :
    rowSum (X :: Y :: L) - (c + 1) = rowSum (atomMerge X Y :: L) - c := by
  have := rowSum_merge X Y L
  omega

/-- **The window coefficient.**  Differentiating the degree-`R - t` component of the cluster sum
at a generator index at least the window bound `Bd` gives the signed window sum. -/
theorem pderiv_hc_window (X : ConnectedProfile) (L : List ConnectedProfile) (t : ℕ)
    (ht : t ≤ L.length) (v : ℕ+) (hv : Bd ((X :: L).map spN) t ≤ (v : ℕ)) :
    pderiv v (homogeneousComponent (rowSum (X :: L) - t) (clusterSum X L)) =
      (-1) ^ t * coefSum (X :: L) t v := by
  induction L generalizing X t with
  | nil =>
    have : t = 0 := by simpa using ht
    subst this
    exact pderiv_hc_zero X [] v hv
  | cons Y L ih =>
    cases t with
    | zero => exact pderiv_hc_zero X (Y :: L) v hv
    | succ c =>
      have hcL : c ≤ L.length := by simp only [List.length_cons] at ht; omega
      have hlist : (X :: Y :: L).map spN = spN X :: spN Y :: L.map spN := rfl
      rw [clusterSum_cons, map_sub, map_sub,
        partA_succ X Y L c v (by omega) hv]
      -- first part
      have hfirst : pderiv v (homogeneousComponent (rowSum (Y :: L) - (c + 1))
          (clusterSum Y L)) = (-1) ^ (c + 1) * coefSum (Y :: L) (c + 1) v := by
        by_cases hcl : c + 1 ≤ L.length
        · exact ih Y (c + 1) hcl ((Bd_tail (spN X) _ _).trans hv |> fun h => by
            simpa [hlist] using h)
        · have hc' : c = L.length := by omega
          subst hc'
          have hcz : coefSum (Y :: L) (L.length + 1) v = 0 := by
            unfold coefSum; simp
          rw [hcz, mul_zero]
          have hB := below_component L Y (rowSum (Y :: L) - (L.length + 1)) (Nat.sub_le _ _)
          have hlen := length_le_rowSum (Y :: L)
          simp only [List.length_cons] at hlen
          have e : rowSum (Y :: L) - (rowSum (Y :: L) - (L.length + 1)) = L.length + 1 := by
            omega
          rw [e] at hB
          refine hB v ?_
          have h1 : Bd ((Y :: L).map spN) (L.length + 1) ≤ ((Y :: L).map spN).sum :=
            Bd_le_sum _ _
          have h2 : win ((X :: Y :: L).map spN) (L.length + 2) 0 ≤
              Bd ((X :: Y :: L).map spN) (L.length + 1) :=
            (le_Mx (σ := (X :: Y :: L).map spN) (k := L.length + 2) (a := 0)
              (by simp)).trans (Mx_le_Bd le_rfl)
          have h3 : win ((X :: Y :: L).map spN) (L.length + 2) 0 =
              ((X :: Y :: L).map spN).sum := by
            rw [← win_length]; simp
          have h4 : ((X :: Y :: L).map spN).sum = spN X + ((Y :: L).map spN).sum := by
            simp
          have := spN_pos X
          omega
      rw [hfirst]
      -- merged part
      have hmv : Bd ((atomMerge X Y :: L).map spN) c ≤ (v : ℕ) := by
        have h := Bd_merge (spN X) (spN Y) (L.map spN) c
        simp only [List.map_cons, spN_merge]
        refine h.trans ?_
        simpa [hlist] using hv
      have hmid := ih (atomMerge X Y) c hcL hmv
      rw [rowSum_sub_merge X Y L c (by have := length_le_rowSum (atomMerge X Y :: L); simp only [List.length_cons] at this; omega), hmid,
        coefSum_merge X Y L c v hcL (by simpa [hlist] using hv),
        coefSum_cons_succ X Y L c v hcL, sel_cons_zero_succ Y L c]
      split_ifs <;> simp [pow_succ] <;> ring

/-! ### Leading data of a letter in the reverse lexicographic order -/

open scoped MonomialOrder

/-- The part of the top polynomial without the top generator. -/
noncomputable def restPoly (X : ConnectedProfile) : CompleteRing :=
  topPoly X - kk X * MvPolynomial.X (sp X)

theorem topPoly_eq (X : ConnectedProfile) :
    topPoly X = kk X * MvPolynomial.X (sp X) + restPoly X := by
  simp [restPoly]

theorem pderiv_X_sp (k : ℕ+) (v : ℕ+) :
    pderiv k (MvPolynomial.X v : CompleteRing) = if k = v then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp [eq_comm]

theorem noVar_restPoly (X : ConnectedProfile) : NoVar (spN X) (restPoly X) := by
  intro k hk
  unfold restPoly
  rw [map_sub, pderiv_mul, noVar_kk X k hk, zero_mul, zero_add, pderiv_X_sp]
  by_cases h : k = sp X
  · subst h
    simp [kk]
  · have : spN X < (k : ℕ) := lt_of_le_of_ne hk (fun e => h (PNat.eq e.symm))
    rw [if_neg h, mul_zero, below_topPoly X k this, sub_zero]

theorem degree_topPoly (X : ConnectedProfile) (hk : kk X ≠ 0) :
    revLex.degree (topPoly X) = revLex.degree (kk X) + Finsupp.single (sp X) 1 ∧
      revLex.leadingCoeff (topPoly X) = revLex.leadingCoeff (kk X) := by
  have hXne : (MvPolynomial.X (sp X) : CompleteRing) ≠ 0 := MvPolynomial.X_ne_zero _
  have hd : revLex.degree (kk X * MvPolynomial.X (sp X)) =
      revLex.degree (kk X) + Finsupp.single (sp X) 1 := by
    rw [MonomialOrder.degree_mul hk hXne, MonomialOrder.degree_X]
  have hl : revLex.leadingCoeff (kk X * MvPolynomial.X (sp X)) = revLex.leadingCoeff (kk X) := by
    rw [MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_X, mul_one]
  have hlt : revLex.degree (restPoly X) ≺[revLex]
      revLex.degree (kk X * MvPolynomial.X (sp X)) := by
    rw [hd]
    apply revLex_lt (sp X)
    · intro u hu
      exact (noVar_restPoly X).degree_apply u (by exact_mod_cast hu)
    · intro u hu
      have hu' : spN X ≤ (u : ℕ) := by
        have : sp X ≤ u := hu.le
        exact_mod_cast this
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      rw [(noVar_kk X).degree_apply u hu', if_neg (ne_of_lt hu)]
      rfl
    · simp
  rw [topPoly_eq]
  exact ⟨by rw [MonomialOrder.degree_add_of_lt hlt, hd],
    by rw [MonomialOrder.leadingCoeff_add_of_lt hlt, hl]⟩

theorem minorOf_eq_schur (X : ConnectedProfile) (hX : PositiveBlock X) :
    ∃ D : BetaDiagram X.1, D.schur = minorOf X := by
  refine ⟨{ row := fun i => X.2.xi i.succ
            col := fun i => X.2.zeta i.castSucc
            row_strictAnti := fun i j hij => X.2.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hij)
            col_strictAnti := fun i j hij => X.2.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hij)
            row_nonempty := fun i => ?_ }, ?_⟩
  · have h1 := X.2.xi_succ_sub_zeta_castSucc i
    have h2 := hX i
    omega
  · unfold BetaDiagram.schur BetaDiagram.matrix minorOf betaDet
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i j
    exact complete_eq_hh _

theorem kk_ne_zero (X : ConnectedProfile) (hX : PositiveBlock X) : kk X ≠ 0 := by
  obtain ⟨D, hD⟩ := minorOf_eq_schur X hX
  intro h
  have h1 := D.diagonal_coefficient_one
  have h2 := D.diagonalExponent_degree
  have h3 : (kk X).coeff D.diagonalExponent = 0 := by rw [h]; simp
  rw [kk_eq, coeff_homogeneousComponent, if_pos (by simpa using h2), uu_eq] at h3
  have e : ((-1 : CompleteRing) ^ X.1) = C ((-1 : ℚ) ^ X.1) := by simp
  rw [e, coeff_C_mul, ← hD, h1, mul_one] at h3
  exact pow_ne_zero _ (by norm_num) h3

/-! ### Leading data of the window products -/

/-- The span-count vector of the window of size `m` starting at position `a`. -/
noncomputable def cntW : List ConnectedProfile → ℕ → ℕ → (ℕ+ →₀ ℕ)
  | [], _, _ => 0
  | Z :: ℓ, m, a =>
      if a = 0 then (if m = 0 then 0 else Finsupp.single (sp Z) 1 + cntW ℓ (m - 1) 0)
      else cntW ℓ m (a - 1)

theorem cntW_cons_zero_zero (Z : ConnectedProfile) (ℓ : List ConnectedProfile) :
    cntW (Z :: ℓ) 0 0 = 0 := by simp [cntW]

theorem cntW_cons_zero_succ (Z : ConnectedProfile) (ℓ : List ConnectedProfile) (m : ℕ) :
    cntW (Z :: ℓ) (m + 1) 0 = Finsupp.single (sp Z) 1 + cntW ℓ m 0 := by simp [cntW]

theorem cntW_cons_succ (Z : ConnectedProfile) (ℓ : List ConnectedProfile) (m a : ℕ) :
    cntW (Z :: ℓ) m (a + 1) = cntW ℓ m a := by simp [cntW]

theorem cntW_zero (ℓ : List ConnectedProfile) (a : ℕ) : cntW ℓ 0 a = 0 := by
  induction ℓ generalizing a with
  | nil => rfl
  | cons Z ℓ ih =>
    cases a with
    | zero => exact cntW_cons_zero_zero Z ℓ
    | succ a => rw [cntW_cons_succ, ih]

/-- A window of `m` successive letters has exactly `m` span counts. -/
theorem cntW_degree (ℓ : List ConnectedProfile) (m a : ℕ) (h : a + m ≤ ℓ.length) :
    Finsupp.degree (cntW ℓ m a) = m := by
  induction ℓ generalizing m a with
  | nil =>
    have : m = 0 := by simp at h; omega
    subst this
    simp [cntW]
  | cons Z ℓ ih =>
    cases a with
    | zero =>
      cases m with
      | zero => simp [cntW_cons_zero_zero]
      | succ m =>
        rw [cntW_cons_zero_succ, map_add, ih m 0 (by simp only [List.length_cons] at h; omega)]
        simp [add_comm]
    | succ a =>
      rw [cntW_cons_succ]
      exact ih m a (by simp only [List.length_cons] at h; omega)

/-- Sum over the word of the leading degrees of the top coefficients. -/
noncomputable def DK (ℓ : List ConnectedProfile) : ℕ+ →₀ ℕ :=
  (ℓ.map fun Z => revLex.degree (kk Z)).sum

/-- The multiset of spans of the word, as an exponent vector. -/
noncomputable def TK (ℓ : List ConnectedProfile) : ℕ+ →₀ ℕ :=
  (ℓ.map fun Z => Finsupp.single (sp Z) 1).sum

/-- The product over the word of the leading coefficients of the top coefficients. -/
noncomputable def LK (ℓ : List ConnectedProfile) : ℚ :=
  (ℓ.map fun Z => revLex.leadingCoeff (kk Z)).prod

theorem sel_lead (ℓ : List ConnectedProfile) (hℓ : ∀ Z ∈ ℓ, PositiveBlock Z) (m a : ℕ)
    (h : a + m ≤ ℓ.length) :
    sel ℓ m a ≠ 0 ∧ revLex.degree (sel ℓ m a) + cntW ℓ m a = DK ℓ + TK ℓ ∧
      revLex.leadingCoeff (sel ℓ m a) = LK ℓ := by
  induction ℓ generalizing m a with
  | nil =>
    have : m = 0 := by simp at h; omega
    subst this
    refine ⟨?_, ?_, ?_⟩
    · simp [sel]
    · simp [sel, cntW, DK, TK]
    · simp [sel, LK]
  | cons Z ℓ ih =>
    have hZ : PositiveBlock Z := hℓ Z (List.mem_cons_self ..)
    have hℓ' : ∀ W ∈ ℓ, PositiveBlock W := fun W hW => hℓ W (List.mem_cons_of_mem _ hW)
    have hk := kk_ne_zero Z hZ
    obtain ⟨hd, hl⟩ := degree_topPoly Z hk
    have hDK : DK (Z :: ℓ) = revLex.degree (kk Z) + DK ℓ := by simp [DK]
    have hTK : TK (Z :: ℓ) = Finsupp.single (sp Z) 1 + TK ℓ := by simp [TK]
    have hLK : LK (Z :: ℓ) = revLex.leadingCoeff (kk Z) * LK ℓ := by simp [LK]
    have htop : topPoly Z ≠ 0 := topPoly_ne_zero Z
    have hlen : (Z :: ℓ).length = ℓ.length + 1 := rfl
    cases a with
    | zero =>
      cases m with
      | zero =>
        obtain ⟨h1, h2, h3⟩ := ih hℓ' 0 0 (by omega)
        rw [sel_cons_zero_zero, cntW_cons_zero_zero]
        refine ⟨mul_ne_zero htop h1, ?_, ?_⟩
        · rw [MonomialOrder.degree_mul htop h1, hd, hDK, hTK]
          rw [cntW_zero] at h2
          simp only [add_zero] at h2 ⊢
          rw [h2]
          abel
        · rw [MonomialOrder.leadingCoeff_mul, hl, h3, hLK]
      | succ m =>
        obtain ⟨h1, h2, h3⟩ := ih hℓ' m 0 (by omega)
        rw [sel_cons_zero_succ, cntW_cons_zero_succ]
        refine ⟨mul_ne_zero hk h1, ?_, ?_⟩
        · rw [MonomialOrder.degree_mul hk h1, hDK, hTK]
          calc _ = revLex.degree (kk Z) + Finsupp.single (sp Z) 1 +
                (revLex.degree (sel ℓ m 0) + cntW ℓ m 0) := by abel
            _ = revLex.degree (kk Z) + Finsupp.single (sp Z) 1 + (DK ℓ + TK ℓ) := by rw [h2]
            _ = _ := by abel
        · rw [MonomialOrder.leadingCoeff_mul, h3, hLK]
    | succ a =>
      obtain ⟨h1, h2, h3⟩ := ih hℓ' m a (by omega)
      rw [sel_cons_succ, cntW_cons_succ]
      refine ⟨mul_ne_zero htop h1, ?_, ?_⟩
      · rw [MonomialOrder.degree_mul htop h1, hd, hDK, hTK]
        calc _ = revLex.degree (kk Z) + Finsupp.single (sp Z) 1 +
              (revLex.degree (sel ℓ m a) + cntW ℓ m a) := by abel
          _ = revLex.degree (kk Z) + Finsupp.single (sp Z) 1 + (DK ℓ + TK ℓ) := by rw [h2]
          _ = _ := by abel
      · rw [MonomialOrder.leadingCoeff_mul, hl, h3, hLK]

theorem LK_ne_zero (ℓ : List ConnectedProfile) (hℓ : ∀ Z ∈ ℓ, PositiveBlock Z) : LK ℓ ≠ 0 := by
  unfold LK
  induction ℓ with
  | nil => simp
  | cons Z ℓ ih =>
    rw [List.map_cons, List.prod_cons]
    refine mul_ne_zero ?_ (ih fun W hW => hℓ W (List.mem_cons_of_mem _ hW))
    have hk := kk_ne_zero Z (hℓ Z (List.mem_cons_self ..))
    exact MonomialOrder.leadingCoeff_ne_zero_iff.mpr hk

/-- The positions of the maximizing windows of `t + 1` successive letters. -/
noncomputable def maxWin (ℓ : List ConnectedProfile) (t : ℕ) : Finset ℕ :=
  (Finset.range (ℓ.length - t)).filter fun a =>
    win (ℓ.map spN) (t + 1) a = Mx (ℓ.map spN) (t + 1)

/-- `c` is the revLex-smallest span-count vector among the maximizing windows and `μ` is the
number of maximizing windows with that vector. -/
def IsSel (ℓ : List ConnectedProfile) (t : ℕ) (c : ℕ+ →₀ ℕ) (μ : ℕ) : Prop :=
  (∃ a ∈ maxWin ℓ t, cntW ℓ (t + 1) a = c) ∧
  (∀ a ∈ maxWin ℓ t, revLex.toSyn c ≤ revLex.toSyn (cntW ℓ (t + 1) a)) ∧
  μ = ((maxWin ℓ t).filter fun a => cntW ℓ (t + 1) a = c).card

theorem coefSum_eq_sum (ℓ : List ConnectedProfile) (t : ℕ) :
    coefSum ℓ t (Mx (ℓ.map spN) (t + 1)) = ∑ a ∈ maxWin ℓ t, sel ℓ (t + 1) a := by
  unfold coefSum maxWin
  rw [Finset.sum_filter]

theorem maxWin_nonempty (ℓ : List ConnectedProfile) (t : ℕ) (ht : t + 1 ≤ ℓ.length) :
    (maxWin ℓ t).Nonempty := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup (Finset.range ((ℓ.map spN).length + 1 - (t + 1)))
    ⟨0, Finset.mem_range.2 (by simp; omega)⟩ (win (ℓ.map spN) (t + 1))
  refine ⟨a, ?_⟩
  unfold maxWin
  rw [Finset.mem_filter, Finset.mem_range]
  have := Finset.mem_range.1 ha
  simp only [List.length_map] at this
  exact ⟨by omega, he.symm⟩

theorem exists_isSel (ℓ : List ConnectedProfile) (t : ℕ) (ht : t + 1 ≤ ℓ.length) :
    ∃ c μ, IsSel ℓ t c μ := by
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image (maxWin ℓ t)
    (fun a => revLex.toSyn (cntW ℓ (t + 1) a)) (maxWin_nonempty ℓ t ht)
  exact ⟨cntW ℓ (t + 1) a0, _, ⟨a0, ha0, rfl⟩, fun a ha => hmin a ha, rfl⟩

theorem sum_lead {ι : Type*} (S W : Finset ι) (hSne : S.Nonempty) (hSW : S ⊆ W)
    (f : ι → CompleteRing) (D : ℕ+ →₀ ℕ) (lc : ℚ) (hlc : lc ≠ 0)
    (hS : ∀ a ∈ S, f a ≠ 0 ∧ revLex.degree (f a) = D ∧ revLex.leadingCoeff (f a) = lc)
    (hR : ∀ a ∈ W, a ∉ S → revLex.toSyn (revLex.degree (f a)) < revLex.toSyn D) :
    ∑ a ∈ W, f a ≠ 0 ∧ revLex.degree (∑ a ∈ W, f a) = D ∧
      revLex.leadingCoeff (∑ a ∈ W, f a) = S.card * lc := by
  classical
  have hcoef : (∑ a ∈ W, f a).coeff D = S.card * lc := by
    rw [coeff_sum, ← Finset.sum_sdiff hSW]
    have h1 : ∑ a ∈ W \ S, (f a).coeff D = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_sdiff] at ha
      exact revLex.coeff_eq_zero_of_lt (hR a ha.1 ha.2)
    have h2 : ∑ a ∈ S, (f a).coeff D = S.card * lc := by
      rw [Finset.sum_congr rfl (g := fun _ => lc)]
      · simp
      · intro a ha
        obtain ⟨_, hd, hl⟩ := hS a ha
        rw [← hl, MonomialOrder.leadingCoeff, hd]
    rw [h1, h2, zero_add]
  have hne : (S.card : ℚ) * lc ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne') hlc
  have hg : ∑ a ∈ W, f a ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoef
    exact hne hcoef.symm
  have hD : D ∈ (∑ a ∈ W, f a).support := mem_support_iff.mpr (by rw [hcoef]; exact hne)
  have hup : revLex.toSyn (revLex.degree (∑ a ∈ W, f a)) ≤ revLex.toSyn D := by
    refine (revLex.degree_sum_le).trans (Finset.sup_le fun a ha => ?_)
    by_cases haS : a ∈ S
    · rw [(hS a haS).2.1]
    · exact (hR a ha haS).le
  have hdeg : revLex.degree (∑ a ∈ W, f a) = D :=
    revLex.toSyn.injective (le_antisymm hup (revLex.le_degree hD))
  refine ⟨hg, hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hcoef]

theorem lt_of_add_eq_of_lt {σ : Type*} (m : MonomialOrder σ) {a D c e : σ →₀ ℕ}
    (hlt : m.toSyn c < m.toSyn e) (h : a + e = D + c) : m.toSyn a < m.toSyn D := by
  by_contra hge
  rw [not_lt] at hge
  have h1 := congrArg m.toSyn h
  rw [map_add, map_add] at h1
  have h2 : m.toSyn D + m.toSyn c < m.toSyn a + m.toSyn e := add_lt_add_of_le_of_lt hge hlt
  exact absurd h1 h2.ne'

theorem rowSum_sub_le (ℓ : List ConnectedProfile) (t : ℕ) (ht : t ≤ ℓ.length) :
    t ≤ rowSum ℓ := ht.trans (length_le_rowSum ℓ)

theorem neg_one_pow_ne_zero (t : ℕ) : ((-1 : CompleteRing) ^ t) ≠ 0 :=
  pow_ne_zero _ (by simp)

theorem lead_neg_one_pow_mul (t : ℕ) (S : CompleteRing) (hS : S ≠ 0) :
    revLex.degree ((-1 : CompleteRing) ^ t * S) = revLex.degree S ∧
      revLex.leadingCoeff ((-1 : CompleteRing) ^ t * S) = (-1) ^ t * revLex.leadingCoeff S := by
  have e : ((-1 : CompleteRing) ^ t) = C ((-1 : ℚ) ^ t) := by simp
  have hne : (C ((-1 : ℚ) ^ t) : CompleteRing) ≠ 0 := by rw [← e]; exact neg_one_pow_ne_zero t
  refine ⟨?_, ?_⟩
  · rw [e, MonomialOrder.degree_mul hne hS, MonomialOrder.degree_C, zero_add]
  · rw [e, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]

/-- **Protected window coefficient and its leading data.**  For a word of positive-gap blocks
with at least `t + 1` letters, let `M` be the maximum sum of `t + 1` successive spans.  At ordinary
degree `R - t`, no generator above `M` occurs, and the derivative at `h_M` is nonzero with
revLex leading exponent `D`, `D + c = DK + TK`, and leading coefficient `(-1)^t μ LK`, where `c`
is the selected window count vector and `μ` its multiplicity. -/
theorem window_lead (X : ConnectedProfile) (L : List ConnectedProfile)
    (hℓ : ∀ Z ∈ X :: L, PositiveBlock Z) (t : ℕ) (ht : t + 1 ≤ L.length + 1)
    (c : ℕ+ →₀ ℕ) (μ : ℕ) (hsel : IsSel (X :: L) t c μ) :
    0 < Mx ((X :: L).map spN) (t + 1) ∧
    (∀ v : ℕ+, Mx ((X :: L).map spN) (t + 1) < (v : ℕ) →
      pderiv v (homogeneousComponent (rowSum (X :: L) - t) (atomSchur (atomFold X L))) = 0) ∧
    ∀ v : ℕ+, (v : ℕ) = Mx ((X :: L).map spN) (t + 1) →
      pderiv v (homogeneousComponent (rowSum (X :: L) - t) (atomSchur (atomFold X L))) ≠ 0 ∧
      revLex.degree (pderiv v (homogeneousComponent (rowSum (X :: L) - t)
        (atomSchur (atomFold X L)))) + c = DK (X :: L) + TK (X :: L) ∧
      revLex.leadingCoeff (pderiv v (homogeneousComponent (rowSum (X :: L) - t)
        (atomSchur (atomFold X L)))) = (-1) ^ t * ((μ : ℚ) * LK (X :: L)) := by
  classical
  have htL : t ≤ L.length := by omega
  have hlen : t + 1 ≤ (X :: L).length := by simpa using ht
  have hσlen : t + 1 ≤ ((X :: L).map spN).length := by simpa using ht
  have hBd : Bd ((X :: L).map spN) t = Mx ((X :: L).map spN) (t + 1) := Bd_eq hσlen
  have hMpos : 0 < Mx ((X :: L).map spN) (t + 1) := by
    have := Mx_strict (hpos_spans (X :: L)) (show 0 < t + 1 by omega) hσlen
    omega
  have hH : homogeneousComponent (rowSum (X :: L) - t) (atomSchur (atomFold X L)) =
      homogeneousComponent (rowSum (X :: L) - t) (clusterSum X L) := by rw [schur_atomFold]
  have htR : t ≤ rowSum (X :: L) := rowSum_sub_le (X :: L) t (by simpa using htL.trans (Nat.le_succ _))
  have e : rowSum (X :: L) - (rowSum (X :: L) - t) = t := by omega
  refine ⟨hMpos, ?_, ?_⟩
  · intro v hv
    rw [hH]
    have hB := below_component L X (rowSum (X :: L) - t) (Nat.sub_le _ _)
    rw [e, hBd] at hB
    exact hB v hv
  · intro v hv
    rw [hH, pderiv_hc_window X L t htL v (by rw [hBd]; exact hv.ge), hv, coefSum_eq_sum]
    obtain ⟨⟨a0, ha0, hc0⟩, hmin, hμ⟩ := hsel
    set W := maxWin (X :: L) t with hW
    set S := W.filter fun a => cntW (X :: L) (t + 1) a = c with hS
    have hmemW : ∀ a ∈ W, a + (t + 1) ≤ (X :: L).length := by
      intro a ha
      rw [hW, maxWin, Finset.mem_filter, Finset.mem_range] at ha
      have := ha.1
      omega
    have hlead := fun a (ha : a ∈ W) =>
      sel_lead (X :: L) hℓ (t + 1) a (by have := hmemW a ha; omega)
    have hSne : S.Nonempty := ⟨a0, Finset.mem_filter.mpr ⟨ha0, hc0⟩⟩
    obtain ⟨hn0, hd0, hl0⟩ := hlead a0 ha0
    have hd0' : revLex.degree (sel (X :: L) (t + 1) a0) + c = DK (X :: L) + TK (X :: L) := by
      rw [← hc0]; exact hd0
    set D := revLex.degree (sel (X :: L) (t + 1) a0) with hD
    have hS' : ∀ a ∈ S, sel (X :: L) (t + 1) a ≠ 0 ∧
        revLex.degree (sel (X :: L) (t + 1) a) = D ∧
        revLex.leadingCoeff (sel (X :: L) (t + 1) a) = LK (X :: L) := by
      intro a ha
      have haW := (Finset.mem_filter.mp ha).1
      have hac := (Finset.mem_filter.mp ha).2
      obtain ⟨hn, hd, hl⟩ := hlead a haW
      refine ⟨hn, ?_, hl⟩
      rw [hac] at hd
      exact add_right_cancel (hd.trans hd0'.symm)
    have hR : ∀ a ∈ W, a ∉ S →
        revLex.toSyn (revLex.degree (sel (X :: L) (t + 1) a)) < revLex.toSyn D := by
      intro a ha haS
      obtain ⟨hn, hd, hl⟩ := hlead a ha
      have hne : cntW (X :: L) (t + 1) a ≠ c := fun e => haS (Finset.mem_filter.mpr ⟨ha, e⟩)
      have hlt : revLex.toSyn c < revLex.toSyn (cntW (X :: L) (t + 1) a) :=
        lt_of_le_of_ne (hmin a ha) (fun e => hne (revLex.toSyn.injective e).symm)
      exact lt_of_add_eq_of_lt revLex hlt (hd.trans hd0'.symm)
    obtain ⟨hne, hdeg, hlc⟩ := sum_lead S W hSne (Finset.filter_subset _ _) _ D (LK (X :: L))
      (LK_ne_zero _ hℓ) hS' hR
    obtain ⟨hdeg', hlc'⟩ := lead_neg_one_pow_mul t _ hne
    refine ⟨mul_ne_zero (neg_one_pow_ne_zero t) hne, ?_, ?_⟩
    · rw [hdeg', hdeg]
      exact hd0'

    · rw [hlc', hlc, hμ]

/-! ### Intrinsic atom data -/

/-- The span read off atom data. -/
noncomputable def spD (d : ℕ × ℤ × CompleteRing) : ℕ+ := Nat.toPNat' d.2.1.toNat

/-- The top coefficient read off atom data. -/
noncomputable def kkD (d : ℕ × ℤ × CompleteRing) : CompleteRing := pderiv (spD d) d.2.2

theorem sp_eq (X : ConnectedProfile) : sp X = spD (atomData X) := by
  apply PNat.eq
  have h1 := spN_cast X
  have h2 := X.2.xi_pos 0
  have h3 : ((spD (atomData X) : ℕ+) : ℕ) = if 0 < (X.2.xi 0).toNat then (X.2.xi 0).toNat else 1 :=
    Nat.toPNat'_coe _
  have h4 : 0 < (X.2.xi 0).toNat := by omega
  rw [if_pos h4] at h3
  change spN X = _
  rw [h3]
  omega

theorem kk_eq_kkD (X : ConnectedProfile) : kk X = kkD (atomData X) := by
  unfold kk kkD
  rw [sp_eq]
  rfl

@[to_additive]
theorem prod_of_atomData {α : Type*} [CommMonoid α] (f : ℕ × ℤ × CompleteRing → α)
    (l l' : List ConnectedProfile)
    (h : (↑(l.map atomData) : Multiset (ℕ × ℤ × CompleteRing)) = ↑(l'.map atomData)) :
    (l.map fun Z => f (atomData Z)).prod = (l'.map fun Z => f (atomData Z)).prod := by
  have h2 := congrArg (fun m => (m.map f).prod) h
  simpa [Multiset.map_coe, List.map_map, Function.comp_def, Multiset.prod_coe] using h2

theorem DK_eq (l l' : List ConnectedProfile)
    (h : (↑(l.map atomData) : Multiset (ℕ × ℤ × CompleteRing)) = ↑(l'.map atomData)) :
    DK l = DK l' := by
  unfold DK
  have := sum_of_atomData (fun d => revLex.degree (kkD d)) l l' h
  simpa [kk_eq_kkD] using this

theorem TK_eq (l l' : List ConnectedProfile)
    (h : (↑(l.map atomData) : Multiset (ℕ × ℤ × CompleteRing)) = ↑(l'.map atomData)) :
    TK l = TK l' := by
  unfold TK
  have := sum_of_atomData (fun d => Finsupp.single (spD d) 1) l l' h
  simpa [sp_eq] using this

theorem LK_eq (l l' : List ConnectedProfile)
    (h : (↑(l.map atomData) : Multiset (ℕ × ℤ × CompleteRing)) = ↑(l'.map atomData)) :
    LK l = LK l' := by
  unfold LK
  have := prod_of_atomData (fun d => revLex.leadingCoeff (kkD d)) l l' h
  simpa [kk_eq_kkD] using this

/-- **Window clause of `lem:atom-inventory`.**  Two zero-join words of positive-gap blocks with
equal Schur functions have the same maximum `M` of `t + 1` successive spans, and the selected
(revLex-smallest) span-count vector and its multiplicity among maximizing windows agree. -/
theorem window_inventory (X Y : ConnectedProfile) (L M : List ConnectedProfile)
    (hX : ∀ A ∈ X :: L, PositiveBlock A) (hY : ∀ B ∈ Y :: M, PositiveBlock B)
    (he : atomSchur (atomFold X L) = atomSchur (atomFold Y M)) (t : ℕ)
    (ht : t + 1 ≤ L.length + 1) (c c' : ℕ+ →₀ ℕ) (μ μ' : ℕ)
    (hs : IsSel (X :: L) t c μ) (hs' : IsSel (Y :: M) t c' μ') :
    Mx ((X :: L).map spN) (t + 1) = Mx ((Y :: M).map spN) (t + 1) ∧ c = c' ∧ μ = μ' := by
  classical
  have hinv := atom_inventory X Y L M hX hY he
  have hcard : (X :: L).length = (Y :: M).length := by
    have := congrArg Multiset.card hinv
    simpa using this
  have hrow : rowSum (X :: L) = rowSum (Y :: M) := by
    have h1 := atomFold_rows X L
    have h2 := atomFold_rows Y M
    have h3 : (atomFold X L).1 = (atomFold Y M).1 := Nat.succ.inj (BetaDiagram.row_count_of_schur_eq _ _ he)
    omega
  have ht' : t + 1 ≤ M.length + 1 := by simp only [List.length_cons] at hcard; omega
  obtain ⟨hp1, hz1, hn1⟩ := window_lead X L hX t ht c μ hs
  obtain ⟨hp2, hz2, hn2⟩ := window_lead Y M hY t ht' c' μ' hs'
  have hPoly : homogeneousComponent (rowSum (X :: L) - t) (atomSchur (atomFold X L)) =
      homogeneousComponent (rowSum (Y :: M) - t) (atomSchur (atomFold Y M)) := by
    rw [hrow, he]
  have hMM : Mx ((X :: L).map spN) (t + 1) = Mx ((Y :: M).map spN) (t + 1) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · let v : ℕ+ := ⟨Mx ((Y :: M).map spN) (t + 1), hp2⟩
      have h1 := hz1 v hlt
      have h2 := (hn2 v rfl).1
      rw [← hPoly] at h2
      exact h2 h1
    · let v : ℕ+ := ⟨Mx ((X :: L).map spN) (t + 1), hp1⟩
      have h1 := hz2 v hlt
      have h2 := (hn1 v rfl).1
      rw [hPoly] at h2
      exact h2 h1
  let v : ℕ+ := ⟨Mx ((X :: L).map spN) (t + 1), hp1⟩
  obtain ⟨hne1, hd1, hl1⟩ := hn1 v rfl
  obtain ⟨hne2, hd2, hl2⟩ := hn2 v hMM
  rw [hPoly] at hd1 hl1 hne1
  have hDK := DK_eq _ _ hinv
  have hTK := TK_eq _ _ hinv
  have hLK := LK_eq _ _ hinv
  rw [hDK, hTK] at hd1
  refine ⟨hMM, add_left_cancel (hd1.trans hd2.symm), ?_⟩
  rw [hl2, hLK] at hl1
  have hLne := LK_ne_zero _ hY
  have h5 := mul_left_cancel₀ (pow_ne_zero t (by norm_num : (-1 : ℚ) ≠ 0)) hl1
  have : (μ' : ℚ) = μ := mul_right_cancel₀ hLne h5
  exact_mod_cast this.symm

end SkewPeriodComparison.AtomInventoryWindows
