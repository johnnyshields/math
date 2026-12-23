/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ActionDefs
import SkewRibbonCuts.ActionGlue
import SkewRibbonCuts.ActionLayer

/-!
# Commuting reversals

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `thm:action` (statements: `SkewRibbonCuts.ActionDefs`).

The transitions `M ε ε'` between the members of the Schur class of a canonical list are built by
`ActionGlue.exists_transitions` from the labels `ActionLayer.labF` of the levels.  The levels `m`
form an ultrametric on the members (`m ε ε' = max (ε Δ ε')`); the labels are nested along the
levels (`gam_mono`, the graphs of the other moves refine the graph of the innermost one), the
births of a pair depend only on its level (`layer_pair`, `finest_eq_gam`), and the pairs at a
level have the same number of coarsenings with each multiset of labels (`Hybrid.labels_count`).
The reversals `σ_i`, their commutation, the multiset of gap lengths, the classes of a single
reversal and of a product of reversals are consequences of the composition law
(`sigma_involutive`, `sigma_comm`, `sigma_gaps`, `sigma_classes`, `chain_classes`).
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings SkewRibbonAYB Finset ActionLayer

open Classical in
/-- The multiset of the gap lengths of a coarsening is that of the lengths of its gap occurrences. -/
lemma gaps_eq_occs {n : ℕ} (hn : 0 < n) {T : Finset ℕ} (hT : IsCutSet n T) :
    gaps n T = (occs n T).val.map Prod.snd := by
  ext j
  rw [count_gaps hn hT, Multiset.count_map]
  unfold consecCount
  have : Multiset.filter (fun a => j = a.2) (occs n T).val = ((occs n T).filter fun a => j = a.2).val := rfl
  rw [this, ← Finset.card_def]
  refine Finset.card_nbij' (fun b => (b, j)) (fun o => o.1) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨(mem_occs hT).2 ((isGap_iff_isConsec hT _ _).2 hb.2), by simp⟩
  · intro o ho
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ho
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    have hg := (isGap_iff_isConsec hT _ _).1 ((mem_occs hT).1 ho.1)
    rw [← ho.2] at hg
    exact ⟨hg.2.1, hg⟩
  · intro b _
    rfl
  · intro o ho
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ho
    ext
    · rfl
    · exact ho.2

/-- Occurrence bijections preserving the length give the same multiset of gap lengths. -/
lemma gaps_eq_of_occ_equiv {n : ℕ} (hn : 0 < n) {T T' : Finset ℕ} (hT : IsCutSet n T)
    (hT' : IsCutSet n T') (φ : {o : ℕ × ℕ // IsGap n T o.1 o.2} ≃ {o : ℕ × ℕ // IsGap n T' o.1 o.2})
    (hφ : ∀ o, (φ o).1.2 = o.1.2) : gaps n T' = gaps n T := by
  classical
  rw [gaps_eq_occs hn hT, gaps_eq_occs hn hT']
  ext j
  simp only [Multiset.count_map]
  have e : ∀ S : Finset ℕ, Multiset.card (Multiset.filter (fun a => j = a.2) (occs n S).val) =
      ((occs n S).filter fun a => j = a.2).card := fun S => rfl
  rw [e, e]
  symm
  refine Finset.card_bij (fun o ho => (φ ⟨o, (mem_occs hT).1 (mem_filter.1 ho).1⟩).1) ?_ ?_ ?_
  · intro o ho
    obtain ⟨h1, h2⟩ := mem_filter.1 ho
    refine mem_filter.2 ⟨(mem_occs hT').2 (φ ⟨o, _⟩).2, ?_⟩
    rw [hφ]; exact h2
  · intro o ho o' ho' h
    have := φ.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · intro o' ho'
    obtain ⟨h1, h2⟩ := mem_filter.1 ho'
    have hg' : IsGap n T' o'.1 o'.2 := (mem_occs hT').1 h1
    refine ⟨(φ.symm ⟨o', hg'⟩).1, mem_filter.2 ⟨(mem_occs hT).2 (φ.symm ⟨o', hg'⟩).2, ?_⟩, ?_⟩
    · have := hφ (φ.symm ⟨o', hg'⟩)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact h2
    · simp


noncomputable instance cubeFintype (L : List Rib) : Fintype (Cube L) :=
  Fintype.ofFinite _

/-- `thm:action`: coherent class-preserving correspondences on the whole Schur class.

  **Differs from the paper's route.** This proof glues the transitions by nested labels.
  `TreeAction` separately reindexes children by the occurrence maps of the near powers;
  no identification of the two choices of bijections is asserted. -/
theorem action_system {L : List Rib} (hL : Rib.IsCanonicalList L) :
    ∃ M : ∀ ε ε' : Cube L, CoarMor (Rib.prod L).w (memberRib L ε.1).c (memberRib L ε'.1).c,
      IsActionSystem L M := by
  classical
  set n := (Rib.prod L).w with hn_def
  have hn : 0 < n := (prod_valid hL).1
  have hP : ∀ a : Cube L, IsCutSet n (memberRib L a.1).c := fun a => by
    have := (member_valid hL a.1).2
    rwa [member_w] at this
  have hne : ∀ a b : Cube L, a ≠ b → a.1 ≠ b.1 := fun a b h h' => h (Subtype.ext h')
  have hfin : ∀ a b : Cube L, a ≠ b → ∀ t ≤ n - 1, ∀ x y,
      finest (memberRib L a.1).c (memberRib L b.1).c t x y ↔
        Gam L ((symmDiff a.1 b.1).sup id) t x y := fun a b hab t ht x y =>
    finest_eq_gam hL a.2 b.2 (hne a b hab) ht x y
  obtain ⟨M, h1, h2, h3, h4⟩ := exists_transitions (P := fun a : Cube L => (memberRib L a.1).c)
    (labF L n) (fun a b => (symmDiff a.1 b.1).sup id) (· ∈ nonpalPos L)
    (fun a b hab => (layer_pair hL a.2 b.2 (hne a b hab)).1) hP
    (fun k o o' h => congrArg Prod.fst h)
    (fun a b => by rw [symmDiff_comm])
    (fun a b c _ _ _ => by
      calc (symmDiff a.1 c.1).sup id ≤ (symmDiff a.1 b.1 ∪ symmDiff b.1 c.1).sup id :=
            Finset.sup_mono (symmDiff_triangle a.1 b.1 c.1)
        _ = max _ _ := by rw [Finset.sup_union])
    (fun k k' _ hk' hkk o o' h => labF_nest hL hn rfl hk' hkk o o' h)
    (fun a b hab M => by
      have e1 : ∀ R : Finset ℕ, IsCutSet n R →
          ((R.powerset).filter fun T => labelsBy (labF L n ((symmDiff a.1 b.1).sup id)) n T = M) =
            ((R.powerset).filter fun T => labels (memberRib L a.1).c (memberRib L b.1).c n T = M) := by
        intro R hR
        refine Finset.filter_congr fun T hT => ?_
        rw [labelsBy_labF hn (hfin a b hab) (fun x hx => hR (mem_powerset.1 hT hx))]
      rw [e1 _ (hP a), e1 _ (hP b)]
      exact Hybrid.labels_count (hP a) (hP b) (member_G hL a.1 b.1) hn M)
    ⟨∅, Finset.empty_subset _⟩ Finset.univ
  refine ⟨M, h1, h2, fun a b T o => ?_⟩
  by_cases hab : a = b
  · subst hab
    have := h4 a T o
    show finest _ _ _ _ _
    unfold CoarMor.img at this
    rw [this]
    exact Relation.ReflTransGen.refl
  · have h := h3 a (Finset.mem_insert_of_mem (Finset.mem_univ _)) b
      (Finset.mem_insert_of_mem (Finset.mem_univ _)) T o
    have hlen := (M a b).len T o
    have hj : o.1.2 ≠ 0 := by have := o.2.1; omega
    unfold CoarMor.img at h
    simp only [labF, hlen, hj, ↓reduceIte, Prod.mk.injEq, true_and] at h
    have hg : Gam L ((symmDiff a.1 b.1).sup id) (n - o.1.2) ((M a b).occ T o).1.1 o.1.1 :=
      reach_of_sInf_eq h
    exact (hfin a b hab (n - o.1.2) (by omega) _ _).2 (reach_symm hg)


section Consequences

variable {L : List Rib} {M : ∀ ε ε' : Cube L,
  CoarMor (Rib.prod L).w (memberRib L ε.1).c (memberRib L ε'.1).c}

/-- The transitions `M ε ε'` and `M ε' ε` compose to the identity: the reversal of a factor is an
involution. -/
theorem sigma_involutive (hM : IsActionSystem L M) (ε ε' : Cube L) :
    (M ε ε').toMark.trans (M ε' ε).toMark = Equiv.refl _ :=
  (hM.2.1 ε ε' ε).symm.trans (hM.1 ε)

/-- The reversals of two factors `i, j` commute: reversing `i` then `j` and reversing `j` then `i`
give the same bijection of the marked coarsenings.  (`ε1 = ε Δ {i}`, `ε2 = ε Δ {j}`,
`ε12 = ε Δ {i, j}`.) -/
theorem sigma_comm (hM : IsActionSystem L M) {ε ε1 ε2 ε12 : Cube L} {i j : ℕ}
    (_h1 : ε1.1 = symmDiff ε.1 {i}) (_h2 : ε2.1 = symmDiff ε.1 {j})
    (_h12 : ε12.1 = symmDiff ε1.1 {j}) (_h12' : ε12.1 = symmDiff ε2.1 {i}) :
    (M ε ε1).toMark.trans (M ε1 ε12).toMark = (M ε ε2).toMark.trans (M ε2 ε12).toMark :=
  (hM.2.1 ε ε1 ε12).symm.trans (hM.2.1 ε ε2 ε12)

/-- The reversals preserve the multiset of gap lengths of the coarsenings. -/
theorem sigma_gaps (hL : Rib.IsCanonicalList L) (_hM : IsActionSystem L M) (ε ε' : Cube L)
    (T : {T // T ⊆ (memberRib L ε.1).c}) :
    gaps (Rib.prod L).w ((M ε ε').base T).1 = gaps (Rib.prod L).w T.1 := by
  have hn : 0 < (Rib.prod L).w := (ActionLayer.prod_valid hL).1
  have hP : ∀ a : Cube L, IsCutSet (Rib.prod L).w (memberRib L a.1).c := fun a => by
    have := (ActionLayer.member_valid hL a.1).2
    rwa [ActionLayer.member_w] at this
  exact gaps_eq_of_occ_equiv hn (fun x hx => hP ε (T.2 hx))
    (fun x hx => hP ε' (((M ε ε').base T).2 hx)) ((M ε ε').occ T) ((M ε ε').len T)

/-- The reversal of the factor `i` preserves the finest start classes of the pair of the two
members, at `t = n - j` for every gap of length `j`. -/
theorem sigma_classes (hM : IsActionSystem L M) {ε ε' : Cube L} {i : ℕ}
    (_h : ε'.1 = symmDiff ε.1 {i}) :
    (M ε ε').PreservesClasses (finest (memberRib L ε.1).c (memberRib L ε'.1).c) :=
  hM.2.2 ε ε'

/-- The last member of a sequence of members starting from `ε`. -/
def lastOf : Cube L → List (Cube L) → Cube L
  | ε, [] => ε
  | _, b :: l => lastOf b l

/-- The composite of the transitions along a sequence of members. -/
def chain (M : ∀ ε ε' : Cube L,
    CoarMor (Rib.prod L).w (memberRib L ε.1).c (memberRib L ε'.1).c) :
    ∀ (ε : Cube L) (l : List (Cube L)),
      Mark (Rib.prod L).w (memberRib L ε.1).c ≃
        Mark (Rib.prod L).w (memberRib L (lastOf ε l).1).c
  | _, [] => Equiv.refl _
  | ε, b :: l => (M ε b).toMark.trans (chain M b l)

lemma chain_eq (hM : IsActionSystem L M) (l : List (Cube L)) :
    ∀ ε : Cube L, chain M ε l = (M ε (lastOf ε l)).toMark := by
  induction l with
  | nil => intro ε; exact (hM.1 ε).symm
  | cons b l ih =>
    intro ε
    show (M ε b).toMark.trans (chain M b l) = (M ε (lastOf b l)).toMark
    rw [ih b]
    exact (hM.2.1 ε b (lastOf b l)).symm

/-- A product of reversals (more generally the composite along any sequence of members) preserves
the length of every gap and the finest start classes of the pair formed by the first and the last
member, at `t = n - j` for every gap of length `j`. -/
theorem chain_classes (hM : IsActionSystem L M) (ε : Cube L) (l : List (Cube L))
    (x : Mark (Rib.prod L).w (memberRib L ε.1).c) :
    (chain M ε l x).2.1.2 = x.2.1.2 ∧
      finest (memberRib L ε.1).c (memberRib L (lastOf ε l).1).c ((Rib.prod L).w - x.2.1.2)
        x.2.1.1 (chain M ε l x).2.1.1 := by
  rw [chain_eq hM l ε]
  obtain ⟨T, o⟩ := x
  exact ⟨(M ε (lastOf ε l)).len T o, hM.2.2 ε (lastOf ε l) T o⟩

end Consequences

/-- The empty list has a single member (the unit ribbon), and its action system exists. -/
example : ∃ M : ∀ ε ε' : Cube ([] : List Rib), CoarMor (Rib.prod ([] : List Rib)).w
    (memberRib [] ε.1).c (memberRib [] ε'.1).c, IsActionSystem ([] : List Rib) M :=
  action_system Rib.IsCanonicalList.nil

/-- A single nonpalindromic entry gives a cube of two members. -/
example : nonpalPos [(⟨3, {1}⟩ : Rib)] = {0} := by decide

end SkewRibbonCuts
