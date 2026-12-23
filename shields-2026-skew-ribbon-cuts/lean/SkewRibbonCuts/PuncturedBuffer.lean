/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.OneCrossing
import SkewRibbonCuts.Ordinal

/-!
# The exceptional contexts of a birth

`lem:buffer` and `lem:ordinary`, `shields-2026-skew-ribbon-cuts.tex`.
Temporarily match the two exceptional pairs when the middle arm is empty.
The unique path using that link identifies the two contexts to remove.
-/
namespace SkewRibbonCuts.Exchange
open SkewRibbonCoarsenings Finset Buffer ReturnPath
noncomputable section
variable {P Q : Finset ℕ} {n t : ℕ} {M : Multiset ℕ}

def removePair (x : Pairs P Q M) :
    {a : Pairs P Q M // a ≠ x} ≃ ↥((pairs P Q M).erase x.val) where
  toFun a := ⟨a.val.val,mem_erase.mpr ⟨fun e => a.property (Subtype.ext e),
    mem_pairs.mpr a.val.property⟩⟩
  invFun z := ⟨⟨z.val,mem_pairs.mp (mem_of_mem_erase z.property)⟩,
    fun e => (mem_erase.mp z.property).1 (congrArg Subtype.val e)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Component labels before adding the new edge. -/
def before (P Q : Finset ℕ) (t a : ℕ) := comp (births P Q (t-1)) t a

lemma completed_exchange (ht : t ∈ births P Q t) (hM : M = (birthData P Q t).1) :
    ∃ (E : Pairs P Q M ≃ Pairs Q P M) (x : Pairs P Q M),
      (∀ a, a ≠ x → before P Q t a.val.1.sum = before P Q t (E a).val.1.sum) ∧
      before P Q t x.val.1.sum = before P Q t (if (birthData P Q t).2 = 1 then t else 0) ∧
      before P Q t (E x).val.1.sum = before P Q t (if (birthData P Q t).2 = 1 then 0 else t) := by
  subst M
  obtain ⟨x,hx,y,hy,⟨e,he⟩,hs⟩ := exceptional_pairs ht
  let a : Pairs P Q (birthData P Q t).1 := ⟨x,mem_pairs.mp hx⟩
  let b : Pairs Q P (birthData P Q t).1 := ⟨y,mem_pairs.mp hy⟩
  obtain ⟨E,hE,h⟩ := fill ((removePair a).trans (e.trans (removePair b).symm))
  have le {L H} (z : Pairs L H (birthData P Q t).1) : z.val.1.sum ≤ t :=
    (sum_le (mem_pairs.mpr z.property)).trans_eq (birthData_sum ht)
  refine ⟨E,a,?_,?_⟩
  · intro z hz
    rw [h z hz]
    exact (comp_eq_iff (le z) (le _)).mpr (he (removePair a ⟨z,hz⟩))
  · rw [hE]
    rcases hs with ⟨hs,hx,hy⟩ | ⟨hs,hx,hy⟩
    · simp only [hs,↓reduceIte]
      exact ⟨(comp_eq_iff (le a) le_rfl).mpr (reach_symm hx),
        (comp_eq_iff (le b) (Nat.zero_le _)).mpr (reach_symm hy)⟩
    · simp only [hs,show (-1 : ℤ) ≠ 1 by decide,↓reduceIte]
      exact ⟨(comp_eq_iff (le a) (Nat.zero_le _)).mpr (reach_symm hx),
        (comp_eq_iff (le b) le_rfl).mpr (reach_symm hy)⟩

def replaceAt {α : Type} {X Y : α → Type} (i : α) (e : X i ≃ Y i)
    (f : ∀ j, X j ≃ Y j) (j : α) : X j ≃ Y j := by
  classical
  exact if h : i = j then h ▸ e else f j

lemma start_le {R C : Finset ℕ} (x : Triple P R C M) : start x ≤ M.sum := by
  have h := congrArg Multiset.sum (total x)
  simp only [Multiset.sum_add,Multiset.sum_coe] at h
  unfold start; omega

/-- The completed triple step changes the pre-birth component only at one input. -/
lemma punctured_step (θ : Residual n P Q) (ht : t ∈ births P Q t) (htn : t < n)
    (hM : M = (birthData P Q t).1) :
    ∃ (s : State n P Q M ≃ State n Q Q M) (p : State n P Q M),
      (∀ x, x ≠ p → before P Q t (start x) = before P Q t (start (s x))) ∧
      before P Q t (start p) = before P Q t (if (birthData P Q t).2 = 1 then t else 0) ∧
      before P Q t (start (s p)) = before P Q t (if (birthData P Q t).2 = 1 then 0 else t) := by
  classical
  have hsum : M.sum = t := hM ▸ birthData_sum ht
  let i := emptySpare (revCuts n P) M
  have hi : rest i = (birthData P Q t).1 := by simp [i,rest,emptySpare,hM]
  obtain ⟨E,a,he,hx,hy⟩ := completed_exchange ht hi
  let f : ∀ z : Spare (revCuts n P) M, Pairs P Q (rest z) ≃ Pairs Q P (rest z) :=
    replaceAt (X := fun z => Pairs P Q (rest z)) (Y := fun z => Pairs Q P (rest z))
      i E (fun z => exchange P Q (rest z))
  let r := lastTwo P (revCuts n P) Q M
  let s := r.trans <| (Equiv.sigmaCongrRight f).trans <|
    (lastTwo Q P (revCuts n P) M).trans <| (outside Q (revCuts n P) P M).trans <|
    (Equiv.sigmaCongrRight fun z : Spare Q M => θ (rest z)
      ((rest_le z).trans_lt (hsum.trans_lt htn))).trans (outside Q (revCuts n Q) Q M)
  have fi : f i = E := by simp [f,replaceAt]
  refine ⟨s,r.symm ⟨i,a⟩,?_,hx,?_⟩
  · intro x hne
    have hn : r x ≠ ⟨i,a⟩ := fun h => hne ((Equiv.eq_symm_apply r).mpr h)
    change before P Q t (r x).2.val.1.sum = before P Q t (f (r x).1 (r x).2).val.1.sum
    generalize r x = y at hn ⊢
    obtain ⟨z,w⟩ := y
    change before P Q t w.val.1.sum = before P Q t (f z w).val.1.sum
    by_cases hz : z = i
    · subst z; rw [fi]; exact he w (fun h => hn (by rw [h]))
    · have e : f z = exchange P Q (rest z) := by simp [f,replaceAt,Ne.symm hz]
      rw [e]
      have hl := less hz
      rw [hsum] at hl
      have le {X Y} (u : Pairs X Y (rest z)) := (sum_le (mem_pairs.mpr u.property)).trans hl.le
      exact (comp_eq_iff (le w) (le _)).mpr
        (reach_mono (births_mono (show (rest z).sum ≤ t - 1 by omega)) hl.le
          (exchange_component w))
  · change before P Q t (f i a).val.1.sum = _
    rw [fi]; exact hy

/-- Delete the sole exceptional boundary path. The remaining restriction of `e`
is the partial matching and its inverse is the corresponding restriction of `e.symm`. -/
theorem punctured_buffer (θ : Residual n P Q) (ht : t ∈ births P Q t) (htn : t < n) :
    let M := (birthData P Q t).1
    ∃ (e : Context n P M ≃ Context n Q M) (x : Context n P M),
      (∀ z, z ≠ x → Reach (births P Q (t-1)) t z.val.1.sum (e z).val.1.sum) ∧
      Reach (births P Q (t-1)) t (if (birthData P Q t).2 = 1 then t else 0) x.val.1.sum ∧
      Reach (births P Q (t-1)) t (if (birthData P Q t).2 = 1 then 0 else t) (e x).val.1.sum := by
  let M := (birthData P Q t).1
  have hs : M.sum = t := birthData_sum ht
  let _ : Finite (State n P Q M) := finite_triple _ _ _ _
  let _ : Finite (State n Q Q M) := finite_triple _ _ _ _
  obtain ⟨s,p,h,hx,hy⟩ := punctured_step θ ht htn (M := M) rfl
  let B : Smaller n P Q M := fun N hN => recursiveBuffer θ N (by omega)
  have hn : before P Q t (start p) ≠ before P Q t (start (s p)) := by
    rw [hx,hy]
    have hne : before P Q t 0 ≠ before P Q t t := fun e =>
      birth_not_reach' ht ((comp_eq_iff (Nat.zero_le _) le_rfl).mp e)
    split <;> first | exact hne | exact hne.symm
  have hb (y : {y : State n Q Q M // ¬ emptyEnd y}) :
      before P Q t (start y.val) = before P Q t (start (returnStep B y).val) := by
    have hret := return_reach B y
    rw [hs] at hret
    exact (comp_eq_iff ((start_le y.val).trans_eq hs)
      ((start_le (returnStep B y).val).trans_eq hs)).mpr hret
  obtain ⟨e,a,h1,h2,h3,_⟩ := one_crossing s (returnStep B)
    (fun x => before P Q t (start x)) (fun y => before P Q t (start y)) p h hb hn
  let X := enter n P Q M
  let Y := enter n Q Q M
  let g := X.trans (e.trans Y.symm)
  have eq (z) : Y (g z) = e (X z) := Y.apply_symm_apply _
  have le {W} (z : Context n W M) := (sum_le (mem_pairs.mpr z.property)).trans_eq hs
  refine ⟨g,X.symm a,?_,?_,?_⟩
  · intro z hz
    have h' := h3 (X z) (fun he => hz ((Equiv.eq_symm_apply X).mpr he))
    rw [← eq] at h'
    exact (comp_eq_iff (le z) (le (g z))).mp h'
  · have h' := h1.trans hx
    rw [← X.apply_symm_apply a] at h'
    exact reach_symm ((comp_eq_iff (le (X.symm a)) (by split <;> omega)).mp h')
  · have h' := h2.trans hy
    rw [← X.apply_symm_apply a,← eq] at h'
    exact reach_symm ((comp_eq_iff (le (g (X.symm a))) (by split <;> omega)).mp h')

/-- Context transport for the sampled pair at strictly smaller whole weight.
The input bijection is obtained before choosing a full common inner factor. -/
theorem sampled_buffer {d : ℕ} {F H : Finset ℕ} (h : LiftHyp d n F H) (hd : 1 < d)
    (ht : t ∈ births (sampleCuts d n F) (sampleCuts d n H) t) (htn : t < n) :
    let P := sampleCuts d n F
    let Q := sampleCuts d n H
    let M := (birthData P Q t).1
    n < d * n ∧ (∀ N : Multiset ℕ, N.sum < n → Nonempty (Matching n P Q N)) ∧
    ∃ (e : Context n P M ≃ Context n Q M) (x : Context n P M),
      (∀ z, z ≠ x → Reach (births P Q (t-1)) t z.val.1.sum (e z).val.1.sum) ∧
      Reach (births P Q (t-1)) t (if (birthData P Q t).2 = 1 then t else 0) x.val.1.sum ∧
      Reach (births P Q (t-1)) t (if (birthData P Q t).2 = 1 then 0 else t) (e x).val.1.sum := by
  have hs : PositionHyp n (sampleCuts d n F) (sampleCuts d n H) :=
    ⟨h.hn,sampleCuts_isCutSet _ _ _,sampleCuts_isCutSet _ _ _,h.inv⟩
  let θ := ordinal hs.hP hs.hQ (Runs.ordinary hs)
  exact ⟨by have := h.hn; nlinarith,fun N hN => ⟨recursiveBuffer θ N hN⟩,
    punctured_buffer θ ht htn⟩

end
end SkewRibbonCuts.Exchange
