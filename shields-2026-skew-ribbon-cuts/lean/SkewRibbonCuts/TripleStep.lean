/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ExceptionalPairs
import SkewRibbonCuts.ReturnPath

/-!
# The reversible three-prefix step

`eq:buffer` in `sec:exchange` of `shields-2026-skew-ribbon-cuts.tex`. A triple is
indexed by the spare arm and the multiset left for the other two. Changing which arm
is spare repackages the same three lists.
-/
namespace SkewRibbonCuts.Exchange
open SkewRibbonCoarsenings Finset
noncomputable section

abbrev Spare (C : Finset ℕ) (M : Multiset ℕ) :=
  {z : List ℕ // Legal (· ∈ C) z ∧ (z : Multiset ℕ) ≤ M}

abbrev Triple (P R C : Finset ℕ) (M : Multiset ℕ) :=
  Σ z : Spare C M, Pairs P R (M - (z.val : Multiset ℕ))

variable {P Q R C S : Finset ℕ} {M : Multiset ℕ} {n : ℕ}

def pack {a b c : List ℕ} (ha : Legal (· ∈ P) a) (hb : Legal (· ∈ R) b)
    (hc : Legal (· ∈ C) c) (e : (a : Multiset ℕ) + b + c = M) : Triple P R C M :=
  ⟨⟨c,hc,by rw [← e]; exact Multiset.le_add_left _ _⟩,
    ⟨(a,b),ha,hb,by
      change (a : Multiset ℕ) + b = M - (c : Multiset ℕ)
      rw [← e,add_tsub_cancel_right]⟩⟩

lemma total (x : Triple P R C M) :
    (x.2.val.1 : Multiset ℕ) + x.2.val.2 + x.1.val = M := by
  rw [x.2.property.2.2,tsub_add_cancel_of_le x.1.property.2]

lemma triple_ext {x y : Triple P R C M} (h : x.1.val = y.1.val)
    (g : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases y with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  change a = c at h; change b = d at g
  subst c; subst d; rfl

/-- Interchange the second and third arms. -/
def lastTwo (P R C : Finset ℕ) (M : Multiset ℕ) : Triple P R C M ≃ Triple P C R M where
  toFun x := pack x.2.property.1 x.1.property.1 x.2.property.2.1
    ((add_right_comm _ _ _).trans (total x))
  invFun x := pack x.2.property.1 x.1.property.1 x.2.property.2.1
    ((add_right_comm _ _ _).trans (total x))
  left_inv _ := triple_ext rfl rfl
  right_inv _ := triple_ext rfl rfl

/-- Interchange the first and third arms. -/
def outside (P R C : Finset ℕ) (M : Multiset ℕ) : Triple P R C M ≃ Triple C R P M where
  toFun x := pack x.1.property.1 x.2.property.2.1 x.2.property.1
    (by apply Eq.trans _ (total x); ac_rfl)
  invFun x := pack x.1.property.1 x.2.property.2.1 x.2.property.1
    (by apply Eq.trans _ (total x); ac_rfl)
  left_inv _ := triple_ext rfl rfl
  right_inv _ := triple_ext rfl rfl

def rest (z : Spare C M) := M - (z.val : Multiset ℕ)

lemma rest_sum (z : Spare C M) : (rest z).sum + z.val.sum = M.sum := by
  simpa [rest] using congrArg Multiset.sum (tsub_add_cancel_of_le z.property.2)

lemma rest_le (z : Spare C M) : (rest z).sum ≤ M.sum := by have := rest_sum z; omega

lemma rest_lt (z : Spare C M) (hz : z.val ≠ []) : (rest z).sum < M.sum := by
  have := rest_sum z
  have := sum_pos_of_ne_nil ((legal_iff _ _).mp z.property.1).1 hz
  omega

abbrev Context (n : ℕ) (P : Finset ℕ) (M : Multiset ℕ) := Pairs P (revCuts n P) M
abbrev State (n : ℕ) (P Q : Finset ℕ) (M : Multiset ℕ) := Triple P (revCuts n P) Q M
abbrev Residual (n : ℕ) (P Q : Finset ℕ) :=
  ∀ N : Multiset ℕ, N.sum < n → Context n P N ≃ Context n Q N

/-- Exchange the outside arms, then apply the residual bijection to `(V,B)`.
The two swaps of the first and third arms put `Z`, not `Y`, in the spare slot. -/
def tripleStep (θ : Residual n P Q) (ht : M.sum < n) : State n P Q M ≃ State n Q Q M :=
  (lastTwo P (revCuts n P) Q M).trans <|
  (Equiv.sigmaCongrRight fun z => exchange P Q (rest z)).trans <|
  (lastTwo Q P (revCuts n P) M).trans <|
  (outside Q (revCuts n P) P M).trans <|
  (Equiv.sigmaCongrRight fun z => θ (rest z) ((rest_le z).trans_lt ht)).trans
    (outside Q (revCuts n Q) Q M)

def start (x : Triple P R C M) := x.2.val.1.sum

theorem step_reach (θ : Residual n P Q) (ht : M.sum < n) (x : State n P Q M) :
    finest P Q M.sum (start x) (start (tripleStep θ ht x)) := by
  let y := lastTwo P (revCuts n P) Q M x
  exact reach_mono (births_mono (rest_le y.1)) (rest_le y.1) (exchange_component y.2)

lemma finite_spare (C : Finset ℕ) (M : Multiset ℕ) : Finite (Spare C M) := by
  let s := (range (M.sum + 1)).biUnion (arm C)
  have mem (x : Spare C M) : x.val ∈ s := by
    apply mem_biUnion.mpr
    have h := rest_sum x
    exact ⟨x.val.sum,mem_range.mpr (by omega),mem_arm.mpr ⟨x.property.1,rfl⟩⟩
  exact Finite.of_injective (fun x : Spare C M => (⟨x.val,mem x⟩ : s))
    (fun _ _ h => Subtype.ext (congrArg (fun y : s => y.val) h))

def pairsEquiv (P Q : Finset ℕ) (M : Multiset ℕ) : Pairs P Q M ≃ ↥(pairs P Q M) :=
  Equiv.subtypeEquivRight fun _ => mem_pairs.symm

lemma finite_triple (P R C : Finset ℕ) (M : Multiset ℕ) : Finite (Triple P R C M) := by
  let _ := finite_spare C M
  let _ : ∀ z : Spare C M, Finite (Pairs P R (M - (z.val : Multiset ℕ))) :=
    fun z => Finite.of_equiv _ (pairsEquiv P R (rest z)).symm
  unfold Triple
  infer_instance

/-- Equality of the residual inventories suffices to choose the unconditioned maps. -/
theorem residual_exists (h : PositionHyp n P Q) : Nonempty (Residual n P Q) := by
  classical
  refine ⟨fun N hN => (pairsEquiv _ _ _).trans ((Fintype.equivOfCardEq ?_).trans
    (pairsEquiv _ _ _).symm)⟩
  rw [Fintype.card_coe,Fintype.card_coe]
  have e (X : Finset ℕ) : (pairs X (revCuts n X) N).card =
      (ctxPoly n X N.sum (range (N.sum + 1))).coeff N := by
    have he := pair_count X (revCuts n X) N (range (N.sum+1)) (Subset.refl _)
    rw [filter_true_of_mem (fun _ hz => mem_range.mpr (Nat.lt_succ_of_le (sum_le hz)))] at he
    exact he
  rw [e,e,ctxPoly_univ_eq h.hP h.hQ h.hG hN]

end
end SkewRibbonCuts.Exchange
