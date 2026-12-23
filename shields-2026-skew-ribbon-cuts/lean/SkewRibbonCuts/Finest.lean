/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Unit

/-!
# The family of components is the finest coherent balanced family

Formalizes `shields-2026-skew-ribbon-cuts.tex`, the proof of `thm:positions`(i), converse part.

A coherent family balanced through `T` identifies the endpoints of every birth `t ≤ T`: by
induction on `t`, coherence puts every component of `H_t^-` in one class; at a birth, the unit
discrepancy of `lem:unit` and the bridge `eq:bridge` give unequal context counts on the class of `0`
at the exterior `M_t` unless `0` and `t` share a class.

Sorry-free.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- The difference of the coefficients at `M` of `J_P(S)` and `J_Q(S)`, as an integer. -/
noncomputable def joinDisc (P Q : Finset ℕ) (t : ℕ) (M : Multiset ℕ) (S : Finset ℕ) : ℤ :=
  ((joinPoly P Q t S).coeff M : ℤ) - ((joinPoly Q P t S).coeff M : ℤ)

lemma joinDisc_union {P Q : Finset ℕ} {t : ℕ} {M : Multiset ℕ} {S₁ S₂ : Finset ℕ}
    (h : Disjoint S₁ S₂) :
    joinDisc P Q t M (S₁ ∪ S₂) = joinDisc P Q t M S₁ + joinDisc P Q t M S₂ := by
  unfold joinDisc joinPoly
  rw [Finset.sum_union h, Finset.sum_union h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add]
  ring

open Classical in
/-- Summing the unit discrepancy over a union of components of `H_t^-`. -/
lemma joinDisc_closed {P Q : Finset ℕ} {t : ℕ} (ht : t ∈ births P Q t)
    (ht' : t ∉ births P Q (t - 1)) :
    ∀ S : Finset ℕ, IsClosed (births P Q (t - 1)) t S →
      joinDisc P Q t (birthData P Q t).1 S =
        (if 0 ∈ S then -(birthData P Q t).2 else 0) + (if t ∈ S then (birthData P Q t).2 else 0) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, haS⟩
    · simp [joinDisc, joinPoly]
    have hat : a ≤ t := by
      have := hS.1 haS
      simp only [mem_range] at this
      omega
    set comp : Finset ℕ := (range (t + 1)).filter fun b => Reach (births P Q (t - 1)) t a b
      with hcomp
    have hsub : comp ⊆ S := by
      intro b hb
      simp only [hcomp, mem_filter, mem_range] at hb
      exact hS.2 a haS b (by omega) hb.2
    have haC : a ∈ comp := by
      simp only [hcomp, mem_filter, mem_range]
      exact ⟨by omega, Relation.ReflTransGen.refl⟩
    have hclosed' : IsClosed (births P Q (t - 1)) t (S \ comp) := by
      refine ⟨fun x hx => hS.1 (mem_sdiff.mp hx).1, ?_⟩
      intro x hx y hy hxy
      have hxS := (mem_sdiff.mp hx).1
      have hxc := (mem_sdiff.mp hx).2
      refine mem_sdiff.mpr ⟨hS.2 x hxS y hy hxy, fun hyc => hxc ?_⟩
      simp only [hcomp, mem_filter, mem_range] at hyc ⊢
      exact ⟨by have := hS.1 hxS; simpa using this,
        reach_trans hyc.2 (reach_symm hxy)⟩
    have hdisj : Disjoint comp (S \ comp) := disjoint_sdiff
    have hunion : comp ∪ (S \ comp) = S := union_sdiff_of_subset hsub
    have hlt : S \ comp ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h haS)).2 haC
    have ih' := ih (S \ comp) hlt hclosed'
    have hu := unit_discrepancy ht hat
    have hnot : ¬ (Reach (births P Q (t - 1)) t 0 t) := birth_not_reach ht ht'
    have h0 : (0 ∈ comp) ↔ Reach (births P Q (t - 1)) t a 0 := by
      simp [hcomp]
    have htc : (t ∈ comp) ↔ Reach (births P Q (t - 1)) t a t := by
      simp [hcomp]
    have hdec : joinDisc P Q t (birthData P Q t).1 S =
        joinDisc P Q t (birthData P Q t).1 comp + joinDisc P Q t (birthData P Q t).1 (S \ comp) := by
      rw [← joinDisc_union hdisj, hunion]
    rw [hdec, ih']
    have hcompDisc : joinDisc P Q t (birthData P Q t).1 comp =
        if Reach (births P Q (t - 1)) t a 0 then -(birthData P Q t).2
        else if Reach (births P Q (t - 1)) t a t then (birthData P Q t).2 else 0 := hu
    rw [hcompDisc]
    have hmemC : ∀ x, x ∈ S \ comp ↔ x ∈ S ∧ x ∉ comp := fun x => mem_sdiff
    by_cases hr0 : Reach (births P Q (t - 1)) t a 0
    · have h0c : 0 ∈ comp := h0.mpr hr0
      have htn : t ∉ comp := fun htc' => hnot (reach_trans (reach_symm hr0) (htc.mp htc'))
      have h0S' : 0 ∉ S \ comp := fun h => (mem_sdiff.mp h).2 h0c
      have h0S : 0 ∈ S := hsub h0c
      rw [ite_eq_left hr0, ite_eq_right h0S', ite_eq_left h0S]
      by_cases hts : t ∈ S
      · rw [ite_eq_left hts, ite_eq_left ((hmemC t).mpr ⟨hts, htn⟩)]; ring
      · rw [ite_eq_right hts, ite_eq_right (fun h => hts ((hmemC t).mp h).1)]; ring
    · by_cases hrt : Reach (births P Q (t - 1)) t a t
      · have htc' : t ∈ comp := htc.mpr hrt
        have h0n : 0 ∉ comp := fun h => hr0 (h0.mp h)
        have htS' : t ∉ S \ comp := fun h => (mem_sdiff.mp h).2 htc'
        have htS : t ∈ S := hsub htc'
        rw [ite_eq_right hr0, ite_eq_left hrt, ite_eq_right htS', ite_eq_left htS]
        by_cases h0s : 0 ∈ S
        · rw [ite_eq_left h0s, ite_eq_left ((hmemC 0).mpr ⟨h0s, h0n⟩)]; ring
        · rw [ite_eq_right h0s, ite_eq_right (fun h => h0s ((hmemC 0).mp h).1)]; ring
      · have h0n : 0 ∉ comp := fun h => hr0 (h0.mp h)
        have htn : t ∉ comp := fun h => hrt (htc.mp h)
        rw [ite_eq_right hr0, ite_eq_right hrt]
        by_cases h0s : 0 ∈ S
        · by_cases hts : t ∈ S
          · rw [ite_eq_left h0s, ite_eq_left hts, ite_eq_left ((hmemC 0).mpr ⟨h0s, h0n⟩),
              ite_eq_left ((hmemC t).mpr ⟨hts, htn⟩)]; ring
          · rw [ite_eq_left h0s, ite_eq_right hts, ite_eq_left ((hmemC 0).mpr ⟨h0s, h0n⟩),
              ite_eq_right (fun h => hts ((hmemC t).mp h).1)]; ring
        · by_cases hts : t ∈ S
          · rw [ite_eq_right h0s, ite_eq_left hts, ite_eq_right (fun h => h0s ((hmemC 0).mp h).1),
              ite_eq_left ((hmemC t).mpr ⟨hts, htn⟩)]; ring
          · rw [ite_eq_right h0s, ite_eq_right hts, ite_eq_right (fun h => h0s ((hmemC 0).mp h).1),
              ite_eq_right (fun h => hts ((hmemC t).mp h).1)]; ring

open Classical in
/-- At a birth the parity test on the class of zero forces the endpoints together
provided every earlier edge has already been identified. -/
lemma key_birth {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {R : Fam} {T : ℕ} (hR : IsPartitionThrough R T) {t : ℕ} (htT : t ≤ T)
    (htn : t < n)
    (hb : classCount n P R t (birthData P Q t).1 0 % 2 =
      classCount n Q R t (birthData P Q t).1 0 % 2)
    (ht : t ∈ births P Q t) (ht' : t ∉ births P Q (t - 1))
    (hedge : ∀ d ∈ births P Q (t - 1), ∀ a, a + d ≤ t → R t a (a + d)) : R t 0 t := by
  by_contra hn
  obtain ⟨hrefl, hsymm, htrans⟩ := hR t htT
  set C0 : Finset ℕ := (range (t + 1)).filter (R t 0) with hC0
  have hclosed : IsClosed (births P Q (t - 1)) t C0 := by
    refine ⟨filter_subset _ _, ?_⟩
    intro a ha b hbt hab
    have ha' : R t 0 a := (mem_filter.mp ha).2
    have hat : a ≤ t := by
      have := (mem_filter.mp ha).1
      simp only [mem_range] at this
      omega
    simp only [hC0, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    induction hab with
    | refl => exact ha'
    | tail _ hstep ih' =>
      rename_i x y hax
      obtain ⟨hxt, hyt, d, hd, hxy⟩ := hstep
      have hxR : R t 0 x := ih' (by
        rcases hxy with h | h <;> omega)
      rcases hxy with h | h
      · have := hedge d hd x (by omega)
        rw [h] at this
        exact htrans 0 (by omega) x hxt y hyt hxR this
      · have := hedge d hd y (by omega)
        rw [h] at this
        exact htrans 0 (by omega) x hxt y hyt hxR (hsymm y hyt x hxt this)
  rw [classCount_eq_ctx hP htn, classCount_eq_ctx hQ htn] at hb
  change (ctxPoly n P t C0).coeff (birthData P Q t).1 % 2 =
    (ctxPoly n Q t C0).coeff (birthData P Q t).1 % 2 at hb
  have hbr := congrArg (fun p : Poly => p.coeff (birthData P Q t).1)
    (bridge hP hQ hG htn hclosed)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hbr
  have hD := joinDisc_closed ht ht' C0 hclosed
  have h0 : (0 : ℕ) ∈ C0 := by
    simp only [hC0, mem_filter, mem_range]
    exact ⟨by omega, hrefl 0 (Nat.zero_le _)⟩
  have htn' : t ∉ C0 := by
    simp only [hC0, mem_filter, mem_range]
    exact fun h => hn h.2
  rw [ite_eq_left h0, ite_eq_right htn'] at hD
  unfold joinDisc at hD
  rcases birthData_eps ht with h | h <;> omega

/-- The single parity comparison per birth following `thm:positions`(i). -/
def BirthParity (n : ℕ) (P Q : Finset ℕ) (R : Fam) (T : ℕ) : Prop :=
  ∀ t ≤ T, t ∈ births P Q t → classCount n P R t (birthData P Q t).1 0 % 2 =
    classCount n Q R t (birthData P Q t).1 0 % 2

/-- Every earlier edge can be translated by coherence; only the new edge needs a test. -/
theorem finest_le_of_parity {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {T : ℕ} (hT : T < n) {R : Fam} (hR : IsPartitionThrough R T)
    (hc : CoherentThrough R T) (hb : BirthParity n P Q R T) :
    FinerThrough (finest P Q) R T := by
  have key : ∀ t, t ≤ T → ∀ a ≤ t, ∀ b ≤ t, finest P Q t a b → R t a b := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htT
      obtain ⟨hrefl, hsymm, htrans⟩ := hR t htT
      have hlt : ∀ d ∈ births P Q t, d < t → ∀ a, a + d ≤ t → R t a (a + d) := by
        intro d hd hdt a had
        have hdd : d ∈ births P Q d := (mem_births_iff_le (le_of_lt hdt)).mpr ⟨hd, le_refl d⟩
        have hd1 := (births_subset hd).1
        have hfin : finest P Q d 0 d :=
          Relation.ReflTransGen.single ⟨Nat.zero_le _, le_refl d, d, hdd, Or.inl (by simp)⟩
        have hRd : R d 0 d := ih d hdt (by omega) 0 (Nat.zero_le _) d (le_refl d) hfin
        have := hc d (by omega) t htT (le_of_lt hdt) 0 (Nat.zero_le _) d (le_refl d) hRd a
          (by omega)
        simpa [Nat.zero_add, Nat.add_comm] using this
      have hedge : ∀ d ∈ births P Q t, ∀ a, a + d ≤ t → R t a (a + d) := by
        intro d hd a had
        by_cases hdt : d < t
        · exact hlt d hd hdt a had
        · have hdteq : d = t := by have := (births_subset hd).2; omega
          subst hdteq
          have ha0 : a = 0 := by omega
          subst ha0
          have ht1 : 1 ≤ d := (births_subset hd).1
          have hnew : d ∉ births P Q (d - 1) := by
            intro h
            have := (births_subset h).2
            omega
          have := key_birth hP hQ hG hR htT (by omega)
            (hb d htT hd) hd hnew (fun d' hd' a had' =>
              hlt d' (births_mono (Nat.sub_le d 1) hd') (by
                have := (births_subset hd').2; omega) a had')
          simpa using this
      intro a ha b hb' hab
      have hRa : R t a a := hrefl a ha
      induction hab with
      | refl => exact hRa
      | tail _ hstep ih' =>
        rename_i x y hax
        obtain ⟨hxt, hyt, d, hd, hxy⟩ := hstep
        have hxR : R t a x := ih' (by rcases hxy with h | h <;> omega)
        rcases hxy with h | h
        · have := hedge d hd x (by omega)
          rw [h] at this
          exact htrans a ha x hxt y hyt hxR this
        · have := hedge d hd y (by omega)
          rw [h] at this
          exact htrans a ha x hxt y hyt hxR (hsymm y hyt x hxt this)
  intro t htT a ha b hb' hab
  exact key t htT a ha b hb' hab

lemma BalancedThrough.parity {n T : ℕ} {P Q : Finset ℕ} {R : Fam}
    (h : BalancedThrough n P Q R T) : BirthParity n P Q R T :=
  fun t ht _ => congrArg (· % 2) (h t ht _ 0 (Nat.zero_le _))

/-- `thm:positions`(i), finest at every horizon. -/
theorem finest_le_of_balanced {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {T : ℕ} (hT : T < n) {R : Fam} (hR : IsPartitionThrough R T)
    (hc : CoherentThrough R T) (hb : BalancedThrough n P Q R T) :
    FinerThrough (finest P Q) R T :=
  finest_le_of_parity hP hQ hG hT hR hc hb.parity

/-- For a coherent partition family it is enough to test parity at the births. -/
theorem balanced_iff_parity {n T : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) (hT : T < n)
    {R : Fam} (hR : IsPartitionThrough R T) (hc : CoherentThrough R T) :
    BalancedThrough n P Q R T ↔ BirthParity n P Q R T := by
  classical
  refine ⟨BalancedThrough.parity, fun hb t ht M a ha => ?_⟩
  have htn := ht.trans_lt hT
  rw [classCount_eq_ctx h.hP htn, classCount_eq_ctx h.hQ htn]
  apply congrArg (fun p : Poly => p.coeff M)
  apply ctx_balanced h.hP h.hQ h.hG htn
  refine ⟨filter_subset _ _, fun x hx y hy hxy => ?_⟩
  obtain ⟨hx,hax⟩ := mem_filter.mp hx
  have hxt := Nat.le_of_lt_succ (mem_range.mp hx)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy),
    (hR t ht).2.2 a ha x hxt y hy hax
      (finest_le_of_parity h.hP h.hQ h.hG hT hR hc hb t ht x hxt y hy hxy)⟩

end SkewRibbonCuts
