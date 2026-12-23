/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ActionDefs
import SkewRibbonCuts.Transport

/-!
# Gluing transitions along an ultrametric

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `thm:action` (abstract part).

`CoarMor` (`ActionDefs`) is closed under identity, composition and inverse.  A label function
`lab k` on the gap occurrences `(a, j)` (a level `k`) and two sets of coarsenings with the same
number of coarsenings for each multiset of labels give a transition preserving the labels
(`coarMor_of_counts`; this is `positions_bijection_of_labels` for an arbitrary labeling).

For a family of cut sets `P a` with a symmetric ultrametric level `m a b` and labels nested along
the levels (`hnest`), `glue` builds, one member after the other, transitions `g a` out of a fixed
member `e₀` that are coherent: the images of an occurrence under `g a` and `g b` have the same label
at the level `m a b`.  The new member is attached to the earlier member at the least level and the
coherence with the others follows from the ultrametric inequality and the nesting.
`exists_transitions` turns the family into transitions between all pairs, composing as a groupoid,
and preserving the labels at the level of the pair.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace CoarMor

variable {n : ℕ} {P Q R : Finset ℕ}

/-- The identity transition. -/
def refl (n : ℕ) (P : Finset ℕ) : CoarMor n P P where
  base := Equiv.refl _
  occ _ := Equiv.refl _
  len _ _ := rfl

/-- The composite of two transitions. -/
def comp (M₁ : CoarMor n P Q) (M₂ : CoarMor n Q R) : CoarMor n P R where
  base := M₁.base.trans M₂.base
  occ T := (M₁.occ T).trans (M₂.occ (M₁.base T))
  len T o := by
    show (M₂.occ (M₁.base T) (M₁.occ T o)).1.2 = o.1.2
    rw [M₂.len, M₁.len]

/-- The inverse of a transition. -/
def symm (M : CoarMor n P Q) : CoarMor n Q P where
  base := M.base.symm
  occ T' := (Equiv.subtypeEquivRight (fun o => by rw [M.base.apply_symm_apply])).trans
    (M.occ (M.base.symm T')).symm
  len T' o := by
    have := M.len (M.base.symm T') ((M.occ (M.base.symm T')).symm
      ((Equiv.subtypeEquivRight (fun o => by rw [M.base.apply_symm_apply])) o))
    simp only [Equiv.apply_symm_apply] at this
    simp only [Equiv.trans_apply]
    rw [← this]
    rfl

lemma toMark_comp (M₁ : CoarMor n P Q) (M₂ : CoarMor n Q R) :
    (M₁.comp M₂).toMark = M₁.toMark.trans M₂.toMark := by
  refine Equiv.ext fun x => ?_
  rfl

lemma toMark_symm (M : CoarMor n P Q) : M.symm.toMark = M.toMark.symm := by
  refine Equiv.ext fun x' => ?_
  rw [Equiv.eq_symm_apply]
  obtain ⟨T', o'⟩ := x'
  show (⟨M.base (M.base.symm T'), M.occ _ ((M.occ (M.base.symm T')).symm
      ((Equiv.subtypeEquivRight (fun o => by rw [M.base.apply_symm_apply])) o'))⟩ : Mark n Q) = _
  refine Sigma.ext (M.base.apply_symm_apply T') ?_
  dsimp only
  refine (heq_of_eq (Equiv.apply_symm_apply _ _)).trans ?_
  exact (Subtype.heq_iff_coe_eq (fun o => by rw [M.base.apply_symm_apply])).2 rfl

end CoarMor

/-! ### Transitions from label counts -/

/-- The multiset of the labels `lab` of the gap occurrences of the coarsening `T`. -/
noncomputable def labelsBy {Λ : Type*} (lab : ℕ × ℕ → Λ) (n : ℕ) (T : Finset ℕ) : Multiset Λ :=
  (occs n T).val.map lab

/-- If `P` and `Q` have the same number of coarsenings with each multiset of labels, and the label
determines the length, there is a transition preserving the labels of the gap occurrences. -/
theorem coarMor_of_counts {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    {Λ : Type*} [DecidableEq Λ] (lab : ℕ × ℕ → Λ) (hlen : ∀ o o', lab o = lab o' → o.2 = o'.2)
    (hL : ∀ M : Multiset Λ, (P.powerset.filter fun T => labelsBy lab n T = M).card =
      (Q.powerset.filter fun T => labelsBy lab n T = M).card) :
    ∃ M : CoarMor n P Q, ∀ T o, lab (M.occ T o).1 = lab o.1 := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_card P.powerset Q.powerset (labelsBy lab n)
    (labelsBy lab n) hL
  let f : {T // T ⊆ P} ≃ {T // T ⊆ Q} :=
    (Equiv.subtypeEquivRight fun T => (mem_powerset (s := T) (t := P)).symm).trans
      (e.trans (Equiv.subtypeEquivRight fun T => (mem_powerset (s := T) (t := Q))))
  have hf : ∀ T : {T // T ⊆ P}, labelsBy lab n (f T).1 = labelsBy lab n T.1 := fun T => he _
  have hocc : ∀ T : {T // T ⊆ P}, ∃ φ : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2} ≃
      {o : ℕ × ℕ // IsGap n (f T).1 o.1 o.2}, ∀ o, lab (φ o).1 = lab o.1 := by
    intro T
    have hTc : IsCutSet n T.1 := fun x hx => hP (T.2 hx)
    have hfc : IsCutSet n (f T).1 := fun x hx => hQ ((f T).2 hx)
    have hlab := hf T
    have hfib : ∀ c : Λ, ((occs n T.1).filter fun o => lab o = c).card =
        ((occs n (f T).1).filter fun o => lab o = c).card := by
      intro c
      have := congrArg (Multiset.count c) hlab
      simp only [labelsBy, Multiset.count_map] at this
      simpa [Finset.card_def, Finset.filter_val, eq_comm] using this
    obtain ⟨e2, he2⟩ := exists_equiv_of_fiber_card (occs n T.1) (occs n (f T).1) lab lab hfib
    refine ⟨(Equiv.subtypeEquivRight fun o => (mem_occs hTc).symm).trans
      (e2.trans (Equiv.subtypeEquivRight fun o => mem_occs hfc)), fun o => ?_⟩
    exact he2 ⟨o.1, (mem_occs hTc).2 o.2⟩
  choose φ hφ using hocc
  exact ⟨⟨f, φ, fun T o => hlen _ _ (hφ T o)⟩, hφ⟩

/-! ### Gluing a family of transitions -/

/-- The gap occurrence, as a pair `(start, length)`, that a transition assigns to an occurrence. -/
def CoarMor.img {n : ℕ} {P Q : Finset ℕ} (M : CoarMor n P Q) (T : {T // T ⊆ P})
    (o : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2}) : ℕ × ℕ := (M.occ T o).1

section Glue

variable {E : Type*} [DecidableEq E] {n : ℕ} {P : E → Finset ℕ} {Λ : Type*} [DecidableEq Λ]

/-- A family of transitions out of one member, coherent for the levels `m a b`: the labels of the
images of every gap occurrence under the transitions to `a` and to `b` agree at the level `m a b`.

The levels form an ultrametric (`hult`), the labels at a level are determined by those at a lower
level (`hnest`), and at each level the two members have the same number of coarsenings with each
multiset of labels (`hcount`). -/
theorem glue (lab : ℕ → ℕ × ℕ → Λ) (m : E → E → ℕ) (Kp : ℕ → Prop) (hKp : ∀ a b, a ≠ b → Kp (m a b))
    (hP : ∀ a, IsCutSet n (P a))
    (hlen : ∀ k o o', lab k o = lab k o' → o.2 = o'.2)
    (hsymm : ∀ a b, m a b = m b a)
    (hult : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → m a c ≤ max (m a b) (m b c))
    (hnest : ∀ k k', Kp k → Kp k' → k ≤ k' → ∀ o o', lab k o = lab k o' → lab k' o = lab k' o')
    (hcount : ∀ a b, a ≠ b → ∀ M : Multiset Λ,
      ((P a).powerset.filter fun T => labelsBy (lab (m a b)) n T = M).card =
        ((P b).powerset.filter fun T => labelsBy (lab (m a b)) n T = M).card)
    (e₀ : E) (S : Finset E) :
    ∃ g : ∀ a, CoarMor n (P e₀) (P a), ∀ a ∈ insert e₀ S, ∀ b ∈ insert e₀ S, a ≠ b →
      ∀ T o, lab (m a b) ((g a).img T o) = lab (m a b) ((g b).img T o) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hne : ∀ a, ∃ M : CoarMor n (P e₀) (P a), True := by
      intro a
      by_cases h : a = e₀
      · subst h; exact ⟨CoarMor.refl n _, trivial⟩
      · obtain ⟨M, _⟩ := coarMor_of_counts (hP e₀) (hP a) (lab (m e₀ a)) (hlen _) (hcount e₀ a
          (Ne.symm h))
        exact ⟨M, trivial⟩
    choose g _ using hne
    refine ⟨g, fun a ha b hb hab => ?_⟩
    simp only [insert_empty_eq, mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  | insert x S hx ih =>
    obtain ⟨g, hg⟩ := ih
    by_cases hx0 : x = e₀
    · subst hx0
      exact ⟨g, fun a ha b hb hab => hg a (by simpa using ha) b (by simpa using hb) hab⟩
    have hxS' : x ∉ insert e₀ S := by
      simp only [mem_insert, not_or]
      exact ⟨hx0, hx⟩
    obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (insert e₀ S) (fun b => m x b)
      ⟨e₀, mem_insert_self _ _⟩
    have hpx : p ≠ x := fun h => hxS' (h ▸ hp)
    obtain ⟨H, hH⟩ := coarMor_of_counts (hP p) (hP x) (lab (m p x)) (hlen _) (hcount p x hpx)
    refine ⟨Function.update g x ((g p).comp H), fun a ha b hb hab T o => ?_⟩
    have hmem : ∀ c, c ∈ insert e₀ (insert x S) → c ≠ x → c ∈ insert e₀ S := by
      intro c hc hcx
      simp only [mem_insert] at hc ⊢
      tauto
    -- the image under the new transition to `x`
    have key : ∀ b ∈ insert e₀ S, ∀ T o,
        lab (m x b) (((Function.update g x ((g p).comp H)) x).img T o) =
          lab (m x b) (((Function.update g x ((g p).comp H)) b).img T o) := by
      intro b hb T o
      have hbx : b ≠ x := fun h => hxS' (h ▸ hb)
      rw [Function.update_self, Function.update_of_ne hbx]
      have h1 : ((g p).comp H).img T o = H.img ((g p).base T) ((g p).occ T o) := rfl
      by_cases hbp : b = p
      · subst hbp
        rw [h1]
        have := hH ((g b).base T) ((g b).occ T o)
        rw [hsymm x b]
        exact this
      · have hk : m x p ≤ m x b := hpmin b hb
        have hpb := hult p x b hpx (Ne.symm hbx) (Ne.symm hbp)
        have h2 := hg p hp b hb (Ne.symm hbp) T o
        have h3 := hH ((g p).base T) ((g p).occ T o)
        have e1 : lab (m x b) (H.img ((g p).base T) ((g p).occ T o)) =
            lab (m x b) ((g p).img T o) :=
          hnest (m x p) (m x b) (hKp x p hpx.symm) (hKp x b (Ne.symm hbx)) hk _ _ (by rw [hsymm x p]; exact h3)
        have e2 : lab (m x b) ((g p).img T o) = lab (m x b) ((g b).img T o) :=
          hnest (m p b) (m x b) (hKp p b (Ne.symm hbp)) (hKp x b (Ne.symm hbx)) (by rw [hsymm p x] at hpb; simpa [hsymm p x, hk] using hpb) _ _ h2
        rw [h1]
        exact e1.trans e2
    by_cases hax : a = x
    · subst hax
      exact key b (hmem b hb (Ne.symm hab)) T o
    · by_cases hbx : b = x
      · subst hbx
        rw [hsymm a b]
        exact (key a (hmem a ha hax) T o).symm
      · rw [Function.update_of_ne hax, Function.update_of_ne hbx]
        exact hg a (hmem a ha hax) b (hmem b hb hbx) hab T o

end Glue

section Transitions

variable {n : ℕ} {P Q R : Finset ℕ}

/-- The image under `M.symm.comp N` of an occurrence, through the preimage under `M`. -/
lemma img_symm_comp (M : CoarMor n P Q) (N : CoarMor n P R) (T : {T // T ⊆ Q})
    (o : {o : ℕ × ℕ // IsGap n T.1 o.1 o.2}) :
    ∃ (T₀ : {T // T ⊆ P}) (o₀ : {o : ℕ × ℕ // IsGap n T₀.1 o.1 o.2}),
      M.img T₀ o₀ = o.1 ∧ (M.symm.comp N).img T o = N.img T₀ o₀ := by
  refine ⟨M.base.symm T, (M.occ (M.base.symm T)).symm
    ((Equiv.subtypeEquivRight (fun o => by rw [M.base.apply_symm_apply])) o), ?_, rfl⟩
  simp only [CoarMor.img, Equiv.apply_symm_apply]
  rfl

end Transitions

section Transitions2

variable {E : Type*} [DecidableEq E] {n : ℕ} {P : E → Finset ℕ} {Λ : Type*} [DecidableEq Λ]

/-- Transitions between all the members forming a groupoid, preserving the labels at the level of
each pair, from the coherent family of `glue`. -/
theorem exists_transitions (lab : ℕ → ℕ × ℕ → Λ) (m : E → E → ℕ) (Kp : ℕ → Prop)
    (hKp : ∀ a b, a ≠ b → Kp (m a b)) (hP : ∀ a, IsCutSet n (P a))
    (hlen : ∀ k o o', lab k o = lab k o' → o.2 = o'.2)
    (hsymm : ∀ a b, m a b = m b a)
    (hult : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → m a c ≤ max (m a b) (m b c))
    (hnest : ∀ k k', Kp k → Kp k' → k ≤ k' → ∀ o o', lab k o = lab k o' → lab k' o = lab k' o')
    (hcount : ∀ a b, a ≠ b → ∀ M : Multiset Λ,
      ((P a).powerset.filter fun T => labelsBy (lab (m a b)) n T = M).card =
        ((P b).powerset.filter fun T => labelsBy (lab (m a b)) n T = M).card)
    (e₀ : E) (S : Finset E) :
    ∃ M : ∀ a b, CoarMor n (P a) (P b),
      (∀ a, (M a a).toMark = Equiv.refl _) ∧
      (∀ a b c, (M a c).toMark = (M a b).toMark.trans (M b c).toMark) ∧
      (∀ a ∈ insert e₀ S, ∀ b ∈ insert e₀ S, ∀ T o,
        lab (m a b) ((M a b).img T o) = lab (m a b) o.1) ∧
      (∀ a T o, (M a a).img T o = o.1) := by
  obtain ⟨g, hg⟩ := glue lab m Kp hKp hP hlen hsymm hult hnest hcount e₀ S
  refine ⟨fun a b => (g a).symm.comp (g b), fun a => ?_, fun a b c => ?_, fun a ha b hb T o => ?_,
    fun a T o => ?_⟩
  · rw [CoarMor.toMark_comp, CoarMor.toMark_symm]
    exact Equiv.symm_trans_self _
  · simp only [CoarMor.toMark_comp, CoarMor.toMark_symm]
    refine Equiv.ext fun x => ?_
    simp
  · obtain ⟨T₀, o₀, h1, h2⟩ := img_symm_comp (g a) (g b) T o
    rw [h2, ← h1]
    by_cases hab : a = b
    · subst hab; rfl
    · exact (hg a ha b hb hab T₀ o₀).symm
  · obtain ⟨T₀, o₀, h1, h2⟩ := img_symm_comp (g a) (g a) T o
    rw [h2, h1]

end Transitions2

end SkewRibbonCuts
