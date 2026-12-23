/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.RecursiveBuffer
import SkewRibbonCuts.Ordinary

/-!
# Ordinal matching of equal gaps

`lem:buffer` and `lem:ordinary` of `shields-2026-skew-ribbon-cuts.tex`.
A context is a coarsening and a rank among occurrences of the distinguished length.
The forward map inserts the gap; the rank prevents two insertions from coalescing.
-/
namespace SkewRibbonCuts.Exchange
open SkewRibbonCoarsenings SkewRibbonAYB Finset
noncomputable section
variable {P Q : Finset ℕ} {n : ℕ} {M : Multiset ℕ}

lemma rank_unique {a b c d : List ℕ} {j : ℕ}
    (h : a ++ j :: b = c ++ j :: d) (hr : a.count j = c.count j) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,(List.cons.inj h).2⟩
    | cons x c =>
      obtain rfl := (List.cons.inj h).1
      simp at hr
  | cons x a ih =>
    cases c with
    | nil =>
      obtain rfl := (List.cons.inj h).1
      simp at hr
    | cons y c =>
      obtain ⟨rfl,e⟩ := List.cons.inj h
      have eq : a.count j = c.count j := by
        simp only [List.count_cons] at hr; omega
      obtain ⟨rfl,rfl⟩ := ih e eq
      exact ⟨rfl,rfl⟩

def whole (n : ℕ) (M : Multiset ℕ) (z : Duo) := z.1 ++ (n-M.sum) :: z.2.reverse

lemma whole_spec (hP : IsCutSet n P) (ht : M.sum < n) (x : Context n P M) :
    IsParts (whole n M x.val) ∧ (whole n M x.val).sum = n ∧
    partsCuts (whole n M x.val) ⊆ P ∧
    (whole n M x.val : Multiset ℕ) = M + {n - M.sum} := by
  rcases x with ⟨⟨a,b⟩,ha,hb,h⟩
  change (a : Multiset ℕ) + b = M at h
  have hs : a.sum + b.sum = M.sum := by simpa using congrArg Multiset.sum h
  obtain ⟨pa,ca,ea⟩ := (legal_iff _ a).mp ha
  obtain ⟨pb,cb,eb⟩ := (legal_iff _ b).mp hb
  let j := n - M.sum
  have hj : 0 < j := by unfold j; omega
  have tail : ∀ y ∈ partsCuts (j :: b.reverse), a.sum + y ∈ P := by
    intro y hy
    have rev : ∀ x ∈ revCuts n P, n-x ∈ P := fun x hx =>
      ((mem_image_reflect (fun _ hz => (mem_Ioo.mp (hP hz)).2.le) _).mp hx).2
    by_cases e : b = []
    · simp [e] at hy
    rw [partsCuts_cons _ (by simpa using e),partsCuts_reverse pb] at hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [show a.sum + j = n - b.sum by unfold j; omega]; exact rev _ (eb e)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := revCuts_mem.mp hz
    have := (mem_Ioo.mp (partsCuts_isCutSet pb hu)).2
    rw [show a.sum + (j + (b.sum-u)) = n-u by unfold j; omega]
    exact rev _ (cb u hu)
  change IsParts (a ++ j :: b.reverse) ∧ (a ++ j :: b.reverse).sum = n ∧
    partsCuts (a ++ j :: b.reverse) ⊆ P ∧ ((a ++ j :: b.reverse : List ℕ) : Multiset ℕ) = M + {j}
  refine ⟨?_,by simp only [List.sum_append,List.sum_cons,List.sum_reverse]; unfold j; omega,?_,?_⟩
  · intro y hy
    simp only [List.mem_append,List.mem_cons,List.mem_reverse] at hy
    rcases hy with h | rfl | h
    · exact pa y h
    · exact hj
    · exact pb y h
  · by_cases e : a = []
    · subst a; intro y hy; simpa using tail y (by simpa using hy)
    rw [partsCuts_append e (by simp),concatCuts]
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · exact ca z hz
      · rw [mem_singleton.mp hz]; exact ea e
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz; exact tail y hy
  · have hr : (b.reverse : Multiset ℕ) = b := Quot.sound (List.reverse_perm b)
    change (a : Multiset ℕ) + ({j} + (b.reverse : Multiset ℕ)) = M + {j}
    rw [hr,← h]; ac_rfl

abbrev WholeOrders (n : ℕ) (P : Finset ℕ) (M : Multiset ℕ) :=
  ↥(P.powerset.filter fun T => gaps n T = M + {n-M.sum})

abbrev Ranked (n : ℕ) (P : Finset ℕ) (M : Multiset ℕ) :=
  WholeOrders n P M × Fin (M.count (n-M.sum) + 1)

def encode (hP : IsCutSet n P) (ht : M.sum < n) (x : Context n P M) : Ranked n P M := by
  refine ⟨⟨partsCuts (whole n M x.val),?_⟩,x.val.1.count (n-M.sum),?_⟩
  · obtain ⟨hp,hs,hc,hb⟩ := whole_spec hP ht x
    have hn : whole n M x.val ≠ [] := by intro e; rw [e,List.sum_nil] at hs; omega
    have hg := gaps_partsCuts _ hp hn
    rw [hs,hb] at hg
    exact mem_filter.mpr ⟨mem_powerset.mpr hc,hg⟩
  · have h := congrArg (Multiset.count (n-M.sum)) x.property.2.2
    simp only [Multiset.count_add,Multiset.coe_count] at h
    omega

lemma encode_bijective (hP : IsCutSet n P) (ht : M.sum < n) :
    Function.Bijective (encode hP ht) := by
  classical
  let _ := Fintype.ofEquiv _ (pairsEquiv P (revCuts n P) M).symm
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    have hcut : partsCuts (whole n M x.val) = partsCuts (whole n M y.val) :=
      congrArg (fun z : Ranked n P M => z.1.val) he
    have hr : x.val.1.count (n-M.sum) = y.val.1.count (n-M.sum) :=
      congrArg (fun z : Ranked n P M => z.2.val) he
    obtain ⟨px,sx,_⟩ := whole_spec hP ht x
    obtain ⟨py,sy,_⟩ := whole_spec hP ht y
    have h := partsCuts_injective px py (sx.trans sy.symm) hcut
    obtain ⟨ha,hb⟩ := rank_unique (a := x.val.1) (c := y.val.1)
      (b := x.val.2.reverse) (d := y.val.2.reverse) h hr
    exact Subtype.ext (Prod.ext ha (List.reverse_injective hb))
  · rw [Fintype.card_congr (pairsEquiv P (revCuts n P) M), Fintype.card_coe,
      Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Nat.mul_comm]
    have h := pair_count P (revCuts n P) M (range (M.sum+1)) (Subset.refl _)
    rw [filter_true_of_mem (fun _ hz => mem_range.mpr (Nat.lt_succ_of_le (sum_le hz)))] at h
    apply h.trans
    have e : joinPoly P (revCuts n P) M.sum (range (M.sum+1)) =
        ∑ a ∈ range (M.sum+1), markedPoly n P M.sum a :=
      sum_congr rfl fun _ ha => (markedPoly_eq hP ht (Nat.le_of_lt_succ (mem_range.mp ha))).symm
    rw [e,markedPoly_sum_coeff hP ht]; rfl

/-- Restrict an ordinary map to the full orders with the designated multiset. -/
def onWhole (f : Runs.Ordinary n P Q) (M : Multiset ℕ) : WholeOrders n P M ≃ WholeOrders n Q M :=
  let e (P : Finset ℕ) : WholeOrders n P M ≃
      {T : Runs.Sub P // gaps n T.val = M + {n-M.sum}} :=
    { toFun := fun T => ⟨⟨T.val, mem_powerset.mp (mem_filter.mp T.property).1⟩,
        (mem_filter.mp T.property).2⟩
      invFun := fun T => ⟨T.val.val, mem_filter.mpr ⟨mem_powerset.mpr T.val.property,T.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (e P).trans ((Equiv.subtypeEquiv f.val (fun T => by rw [f.property T])).trans (e Q).symm)

/-- The residual bijection `Θ` keeps the rank from the left, including repeated lengths. -/
def ordinal (hP : IsCutSet n P) (hQ : IsCutSet n Q) (f : Runs.Ordinary n P Q) :
    Residual n P Q := fun M ht =>
  (Equiv.ofBijective _ (encode_bijective hP ht)).trans <|
    ((onWhole f M).prodCongr (Equiv.refl _)).trans
      (Equiv.ofBijective _ (encode_bijective hQ ht)).symm

end
end SkewRibbonCuts.Exchange
