/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.TripleStep

/-!
# The empty-spare return map

`lem:buffer` and `eq:buffer`, `sec:exchange` of `shields-2026-skew-ribbon-cuts.tex`.
A nonempty spare gives a strictly smaller exterior. The return uses the inverse
of that smaller matching. Finite paths, not a bound on their lengths, give termination.
-/
namespace SkewRibbonCuts.Exchange
open SkewRibbonCoarsenings ReturnPath Relation
noncomputable section
variable {P Q : Finset ℕ} {n : ℕ} {M : Multiset ℕ}

def emptySpare (Q : Finset ℕ) (M : Multiset ℕ) : Spare Q M := ⟨[],trivial,by simp⟩

def emptyEnd (x : State n P Q M) : Prop := x.1 = emptySpare Q M

def enter (n : ℕ) (P Q : Finset ℕ) (M : Multiset ℕ) :
    Context n P M ≃ {x : State n P Q M // emptyEnd x} where
  toFun x := ⟨pack x.property.1 x.property.2.1 (c := []) trivial
    (by rw [x.property.2.2]; simp),rfl⟩
  invFun x := ⟨x.val.2.val,x.val.2.property.1,x.val.2.property.2.1,by
    have h := total x.val
    have e : x.val.1.val = [] := congrArg Subtype.val x.property
    simpa only [e,Multiset.coe_nil,add_zero] using h⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (triple_ext (congrArg Subtype.val x.property.symm) rfl)

abbrev Matching (n : ℕ) (P Q : Finset ℕ) (M : Multiset ℕ) :=
  {e : Context n P M ≃ Context n Q M // ∀ x, finest P Q M.sum x.val.1.sum (e x).val.1.sum}

abbrev Smaller (n : ℕ) (P Q : Finset ℕ) (M : Multiset ℕ) :=
  ∀ N : Multiset ℕ, N.sum < M.sum → Matching n P Q N

lemma less {z : Spare Q M} (h : z ≠ emptySpare Q M) : (rest z).sum < M.sum :=
  rest_lt z (fun e => h (Subtype.ext e))

def returnStep (B : Smaller n P Q M) :
    {y : State n Q Q M // ¬ emptyEnd y} ≃ {x : State n P Q M // ¬ emptyEnd x} :=
  (Equiv.subtypeSigmaEquiv (fun z : Spare Q M => Context n Q (rest z))
    (fun z => z ≠ emptySpare Q M)).trans <|
  (Equiv.sigmaCongrRight fun z : {z : Spare Q M // z ≠ emptySpare Q M} =>
    (B (rest z.val) (less z.property)).val.symm).trans
    (Equiv.subtypeSigmaEquiv (fun z : Spare Q M => Context n P (rest z))
      (fun z => z ≠ emptySpare Q M)).symm

lemma return_reach (B : Smaller n P Q M) (y : {y : State n Q Q M // ¬ emptyEnd y}) :
    Reach (births P Q (M.sum - 1)) M.sum (start y.val) (start (returnStep B y).val) := by
  have hl := less (z := y.val.1) y.property
  let e := B _ hl
  let w : Context n Q (rest y.val.1) := y.val.2
  have h := e.property (e.val.symm w)
  rw [e.val.apply_symm_apply w] at h
  exact reach_mono (births_mono (by omega)) hl.le (reach_symm h)

/-- The map obtained from a triple step and smaller matchings is supported on
actual forward trajectories beginning and ending at the empty spare. -/
theorem close_buffer (θ : Residual n P Q) (ht : M.sum < n) (B : Smaller n P Q M) :
    ∃ f : Matching n P Q M, ∀ x, ∃ z,
      ReflTransGen (Next (tripleStep θ ht) (returnStep B)) (enter n P Q M x).val z ∧
        tripleStep θ ht z = (enter n Q Q M (f.val x)).val := by
  let _ : Finite (State n P Q M) := finite_triple _ _ _ _
  let _ : Finite (State n Q Q M) := finite_triple _ _ _ _
  obtain ⟨e,h⟩ := boundary (I := emptyEnd) (O := emptyEnd) (tripleStep θ ht) (returnStep B)
  let f := (enter n P Q M).trans (e.trans (enter n Q Q M).symm)
  have hf (x : Context n P M) : enter n Q Q M (f x) = e (enter n P Q M x) :=
    Equiv.apply_symm_apply _ _
  have path (x z : State n P Q M)
      (p : ReflTransGen (Next (tripleStep θ ht) (returnStep B)) x z) :
      finest P Q M.sum (start x) (start z) := by
    induction p with
    | refl => exact ReflTransGen.refl
    | @tail y w _ g ih =>
      obtain ⟨hg,rfl⟩ := g
      exact reach_trans (reach_trans ih (step_reach θ ht y))
        (reach_mono (births_mono (Nat.sub_le _ _)) le_rfl (return_reach B ⟨_,hg⟩))
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x
    obtain ⟨z,p,g⟩ := h (enter n P Q M x)
    have hr := reach_trans (path _ _ p) (step_reach θ ht z)
    rw [g,← hf] at hr
    exact hr
  · intro x
    change ∃ z, _ ∧ _ = (enter n Q Q M (f x)).val
    rw [hf]; exact h _

/-- The recursion on exterior weight in `lem:buffer`, for any residual bijections. -/
def recursiveBuffer (θ : Residual n P Q) (M : Multiset ℕ) (ht : M.sum < n) :
    Matching n P Q M :=
  (close_buffer θ ht (fun N h => recursiveBuffer θ N (h.trans ht))).choose
termination_by M.sum

end
end SkewRibbonCuts.Exchange
