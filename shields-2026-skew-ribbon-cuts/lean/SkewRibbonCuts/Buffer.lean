/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Positions
import SkewRibbonCuts.Finest
import SkewRibbonCuts.Bridge
import SkewRibbonCuts.TransportLabels

/-!
# The bijection of contexts

Formalizes the statement of `shields-2026-skew-ribbon-cuts.tex`, `lem:buffer`.

A context of `P` with exterior `M` at the total `t < n` is a coarsening `T ⊆ P` with a marked gap of
length `n - t` starting at `a ≤ t`, the other gaps forming `M` (`ctxSet`, as pairs `(T, a)`).
`buffer_bijection`: for ribbons of equal inventories the contexts of `P` and `Q` are in bijection by
a map preserving the component of the start in `H_t`.  `buffer_birth`: at a birth `t`, with the
exterior `M_t` of `eq:birth`, after removing one context on each side the contexts are in bijection
by a map preserving the components of `H_t^-`; the removed contexts have starts in the components of
`t` and `0` (`P`, `Q`) when `ε_t = 1` and of `0` and `t` when `ε_t = -1`, the discrepancies of
`lem:unit`.

The proofs count: for a class (a component of `H_t`, resp. `H_t^-`) the numbers of contexts of `P`
and `Q` are equal (`finest_balanced'`), resp. differ by the discrepancy of `lem:unit` through
`eq:bridge` (`birth_ctx_disc`), and equally large fibers are in bijection
(`exists_equiv_of_class_counts`). The separate `RecursiveBuffer` and `PuncturedBuffer`
constructions follow the paths of `eq:buffer` on pairs of lists.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace Buffer

open Classical in
/-- The contexts of `P` with exterior `M` at the total `t`: the coarsenings `T ⊆ P` with a marked gap
of length `n - t` starting at `a ≤ t`, whose other gaps form `M`. -/
noncomputable def ctxSet (n : ℕ) (P : Finset ℕ) (t : ℕ) (M : Multiset ℕ) :
    Finset (Finset ℕ × ℕ) :=
  (P.powerset ×ˢ range (t + 1)).filter fun x => IsGap n x.1 x.2 (n - t) ∧
    (gaps n x.1).erase (n - t) = M

lemma mem_ctxSet {n t : ℕ} {P : Finset ℕ} {M : Multiset ℕ} {x : Finset ℕ × ℕ} :
    x ∈ ctxSet n P t M ↔ x.1 ⊆ P ∧ x.2 ≤ t ∧ IsGap n x.1 x.2 (n - t) ∧
      (gaps n x.1).erase (n - t) = M := by
  classical
  unfold ctxSet
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_range,
    Nat.lt_succ_iff]
  tauto

lemma snd_le {n t : ℕ} {P : Finset ℕ} {M : Multiset ℕ} {x : Finset ℕ × ℕ}
    (hx : x ∈ ctxSet n P t M) : x.2 ≤ t := by
  classical
  unfold ctxSet at hx
  have := (mem_product.1 (mem_filter.1 hx).1).2
  exact Nat.lt_succ_iff.1 (mem_range.1 this)

open Classical in
/-- The contexts with start satisfying `ψ` are counted by the marked counts. -/
lemma card_ctxSet_filter (n : ℕ) (P : Finset ℕ) (t : ℕ) (M : Multiset ℕ) (ψ : ℕ → Prop)
    [DecidablePred ψ] :
    ((ctxSet n P t M).filter fun x => ψ x.2).card =
      ∑ a ∈ (range (t + 1)).filter ψ, markedCount n P t M a := by
  unfold ctxSet markedCount
  rw [Finset.filter_filter, Finset.card_filter]
  rw [Finset.sum_product_right, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hψ : ψ a
  · simp only [hψ, ite_true, and_true]
    rw [Finset.card_filter]
  · simp [hψ]

open Classical in
/-- The component of `a` in the graph on `{0, …, t}` with edge distances `A`. -/
noncomputable def comp (A : Finset ℕ) (t a : ℕ) : Finset ℕ :=
  (range (t + 1)).filter fun b => Reach A t a b

lemma comp_eq_iff {A : Finset ℕ} {t a b : ℕ} (_ha : a ≤ t) (hb : b ≤ t) :
    comp A t a = comp A t b ↔ Reach A t a b := by
  classical
  unfold comp
  constructor
  · intro h
    have : b ∈ (range (t + 1)).filter fun z => Reach A t a z := by
      rw [h]; exact mem_filter.2 ⟨mem_range.2 (by omega), Relation.ReflTransGen.refl⟩
    exact (mem_filter.1 this).2
  · intro h
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h' => reach_trans (reach_symm h) h',
      fun h' => reach_trans h h'⟩

open Classical in
/-- Two sets of contexts with equally many elements in every component of the graph are in bijection
by a map preserving the component of the start. -/
lemma exists_equiv_of_class_counts {A : Finset ℕ} {t : ℕ} {X Y : Finset (Finset ℕ × ℕ)}
    (hX : ∀ x ∈ X, x.2 ≤ t) (hY : ∀ y ∈ Y, y.2 ≤ t)
    (h : ∀ a₀ ≤ t, (X.filter fun (x : Finset ℕ × ℕ) => Reach A t a₀ x.2).card =
      (Y.filter fun (y : Finset ℕ × ℕ) => Reach A t a₀ y.2).card) :
    ∃ B : X ≃ Y, ∀ x, Reach A t x.1.2 (B x).1.2 := by
  classical
  have hfib : ∀ c : Finset ℕ, (X.filter fun x => comp A t x.2 = c).card =
      (Y.filter fun y => comp A t y.2 = c).card := by
    intro c
    by_cases hc : ∃ a₀ ≤ t, comp A t a₀ = c
    · obtain ⟨a₀, ha₀, rfl⟩ := hc
      have e1 : (X.filter fun x => comp A t x.2 = comp A t a₀) =
          X.filter fun x => Reach A t a₀ x.2 :=
        Finset.filter_congr fun (x : Finset ℕ × ℕ) hx => by rw [comp_eq_iff (hX x hx) ha₀]; exact ⟨reach_symm, reach_symm⟩
      have e2 : (Y.filter fun y => comp A t y.2 = comp A t a₀) =
          Y.filter fun y => Reach A t a₀ y.2 :=
        Finset.filter_congr fun (y : Finset ℕ × ℕ) hy => by rw [comp_eq_iff (hY y hy) ha₀]; exact ⟨reach_symm, reach_symm⟩
      rw [e1, e2]
      exact h a₀ ha₀
    · have e1 : (X.filter fun x => comp A t x.2 = c) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun (x : Finset ℕ × ℕ) hx hxc => hc ⟨x.2, hX x hx, hxc⟩
      have e2 : (Y.filter fun y => comp A t y.2 = c) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun (y : Finset ℕ × ℕ) hy hyc => hc ⟨y.2, hY y hy, hyc⟩
      rw [e1, e2]
  obtain ⟨B, hB⟩ := exists_equiv_of_fiber_card X Y (fun x => comp A t x.2) (fun y => comp A t y.2) hfib
  refine ⟨B, fun x => ?_⟩
  have hx := hX x.1 x.2
  have hy := hY (B x).1 (B x).2
  have := hB x
  exact (comp_eq_iff hx hy).1 this.symm

/-- `lem:buffer`, the bijection at every total: for ribbons of equal inventories, each total
`t < n` and each exterior `M`, the contexts of `P` and of `Q` are in bijection by a map preserving
the component in `H_t` of the start of the marked gap.

  **Differs from the paper's route.** The paper builds `\mathcal B_t` by the three-prefix
  recursion `eq:buffer`, using a given bijection `\Theta` of coarsenings; here the bijection
  exists by fiberwise equality of the class counts (`finest_balanced'`), `\Theta` is not used, and
  no recursion is carried out. -/
theorem buffer_bijection {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht : t < n) (M : Multiset ℕ) :
    ∃ B : ctxSet n P t M ≃ ctxSet n Q t M, ∀ x, finest P Q t x.1.2 (B x).1.2 := by
  classical
  have hbal := finest_balanced' hP hQ hG
  refine exists_equiv_of_class_counts (fun x hx => snd_le hx) (fun y hy => snd_le hy) fun a₀ ha₀ => ?_
  have e1 := card_ctxSet_filter n P t M (fun a => Reach (births P Q t) t a₀ a)
  have e2 := card_ctxSet_filter n Q t M (fun a => Reach (births P Q t) t a₀ a)
  have := hbal t (by omega) M a₀ ha₀
  unfold classCount at this
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact this

open Classical in
/-- Removing one context from each side: the counts in the component of `a` after the removal. -/
lemma erase_counts {A : Finset ℕ} {t : ℕ} {X Y : Finset (Finset ℕ × ℕ)} (u v : ℕ)
    (huv : ¬ Reach A t u v) {x₀ y₀ : Finset ℕ × ℕ} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y)
    (hxu : Reach A t u x₀.2) (hyv : Reach A t v y₀.2)
    (hdisc : ∀ a ≤ t, ((X.filter fun x => Reach A t a x.2).card : ℤ) -
      (Y.filter fun y => Reach A t a y.2).card =
        if Reach A t a v then -1 else if Reach A t a u then 1 else 0) :
    ∀ a ≤ t, ((X.erase x₀).filter fun x => Reach A t a x.2).card =
      ((Y.erase y₀).filter fun y => Reach A t a y.2).card := by
  intro a ha
  have key : ∀ (Z : Finset (Finset ℕ × ℕ)) (z₀ : Finset ℕ × ℕ), z₀ ∈ Z →
      ((Z.erase z₀).filter fun z => Reach A t a z.2).card + (if Reach A t a z₀.2 then 1 else 0) =
        (Z.filter fun z => Reach A t a z.2).card := by
    intro Z z₀ hz
    rw [Finset.filter_erase]
    by_cases h : Reach A t a z₀.2
    · rw [if_pos h, Finset.card_erase_of_mem (mem_filter.2 ⟨hz, h⟩)]
      have : 0 < (Z.filter fun z => Reach A t a z.2).card :=
        Finset.card_pos.2 ⟨z₀, mem_filter.2 ⟨hz, h⟩⟩
      omega
    · rw [if_neg h, Finset.erase_eq_of_notMem (a := z₀) (fun h' => h (mem_filter.1 h').2)]
      rfl
  have k1 := key X x₀ hx₀
  have k2 := key Y y₀ hy₀
  have hd := hdisc a ha
  have ex : Reach A t a x₀.2 ↔ Reach A t a u :=
    ⟨fun h => reach_trans h (reach_symm hxu), fun h => reach_trans h hxu⟩
  have ey : Reach A t a y₀.2 ↔ Reach A t a v :=
    ⟨fun h => reach_trans h (reach_symm hyv), fun h => reach_trans h hyv⟩
  by_cases hv : Reach A t a v
  · have hu : ¬ Reach A t a u := fun h => huv (reach_trans (reach_symm h) hv)
    rw [if_pos hv] at hd
    rw [if_neg (fun h => hu (ex.1 h))] at k1
    rw [if_pos (ey.2 hv)] at k2
    omega
  · rw [if_neg hv] at hd
    rw [if_neg (fun h => hv (ey.1 h))] at k2
    by_cases hu : Reach A t a u
    · rw [if_pos hu] at hd
      rw [if_pos (ex.2 hu)] at k1
      omega
    · rw [if_neg hu] at hd
      rw [if_neg (fun h => hu (ex.1 h))] at k1
      omega

open Classical in
/-- At a birth, the difference of the numbers of contexts in the component of `a` of `H_t^-`. -/
lemma birth_ctx_disc {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht1 : t ∈ births P Q t) (htn : t < n) {a : ℕ} (ha : a ≤ t) :
    (((ctxSet n P t (birthData P Q t).1).filter fun x => Reach (births P Q (t - 1)) t a x.2).card :
        ℤ) -
      ((ctxSet n Q t (birthData P Q t).1).filter fun x => Reach (births P Q (t - 1)) t a x.2).card =
      if Reach (births P Q (t - 1)) t a 0 then -(birthData P Q t).2
      else if Reach (births P Q (t - 1)) t a t then (birthData P Q t).2 else 0 := by
  have ht2 : t ∉ births P Q (t - 1) := fun h => by
    have := births_subset h
    have := births_subset ht1
    omega
  set A := births P Q (t - 1) with hA
  set M := (birthData P Q t).1 with hM
  have e : ∀ X : Finset ℕ, IsCutSet n X →
      (((ctxSet n X t M).filter fun x => Reach A t a x.2).card : ℕ) =
        (ctxPoly n X t ((range (t + 1)).filter fun b => Reach A t a b)).coeff M := by
    intro X hX
    rw [card_ctxSet_filter n X t M (fun b => Reach A t a b)]
    have := classCount_eq_ctx hX htn (fun _ b c => Reach A t b c) M a
    unfold classCount at this
    exact this
  have hclosed := isClosed_component A t a
  have hb := bridge hP hQ hG htn hclosed
  have hc := congrArg (fun p : Poly => (p.coeff M : ℤ)) hb
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add] at hc
  have hu := unit_discrepancy ht1 ha
  rw [e P hP, e Q hQ]
  have : ((ctxPoly n P t ((range (t + 1)).filter fun b => Reach A t a b)).coeff M : ℤ) -
      (ctxPoly n Q t ((range (t + 1)).filter fun b => Reach A t a b)).coeff M =
      ((joinPoly P Q t ((range (t + 1)).filter fun b => Reach A t a b)).coeff M : ℤ) -
      (joinPoly Q P t ((range (t + 1)).filter fun b => Reach A t a b)).coeff M := by
    linarith
  rw [this]
  exact hu

/-- `lem:buffer`, the partial bijection at a birth: at a birth `t` and the exterior `M_t` of
`eq:birth`, the contexts of `P` and `Q` are in bijection after removing one context on each side, by
a map preserving the component of the start in `H_t^-`; the removed contexts have starts in the
component of `t` (in `P`) and of `0` (in `Q`) when `ε_t = 1`, and in the component of `0` (in `P`)
and of `t` (in `Q`) when `ε_t = -1`, which are the discrepancies of `lem:unit`.  This formalizes the
statement of `lem:buffer`, not its constructive proof by the three-prefix exchange; the bijection
`Θ` of the coarsenings is not needed. -/
theorem buffer_birth {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {t : ℕ} (ht1 : t ∈ births P Q t) (htn : t < n) :
    ∃ x₀ ∈ ctxSet n P t (birthData P Q t).1, ∃ y₀ ∈ ctxSet n Q t (birthData P Q t).1,
      (∃ B : ((ctxSet n P t (birthData P Q t).1).erase x₀) ≃
          ((ctxSet n Q t (birthData P Q t).1).erase y₀),
        ∀ x, Reach (births P Q (t - 1)) t x.1.2 (B x).1.2) ∧
      (((birthData P Q t).2 = 1 ∧ Reach (births P Q (t - 1)) t t x₀.2 ∧
          Reach (births P Q (t - 1)) t 0 y₀.2) ∨
        ((birthData P Q t).2 = -1 ∧ Reach (births P Q (t - 1)) t 0 x₀.2 ∧
          Reach (births P Q (t - 1)) t t y₀.2)) := by
  classical
  have hnr := birth_not_reach' ht1
  set A := births P Q (t - 1) with hA
  set M := (birthData P Q t).1 with hM
  have ht1' : 1 ≤ t := births_birth_pos ht1
  have hd := fun a (ha : a ≤ t) => birth_ctx_disc hP hQ hG ht1 htn ha
  simp only [← hA, ← hM] at hd
  have hε := birthData_eps ht1
  have hrt0 : ¬ Reach A t t 0 := fun h => hnr (reach_symm h)
  -- the counts at `0` and at `t`
  have d0 := hd 0 (Nat.zero_le _)
  have dt := hd t le_rfl
  have h00 : Reach A t 0 0 := Relation.ReflTransGen.refl
  have htt : Reach A t t t := Relation.ReflTransGen.refl
  rw [if_pos h00] at d0
  rw [if_neg hrt0, if_pos htt] at dt
  have hsx : ∀ (X : Finset ℕ) (a : ℕ), 0 < ((ctxSet n X t M).filter fun x => Reach A t a x.2).card →
      ∃ x ∈ ctxSet n X t M, Reach A t a x.2 := by
    intro X a h
    obtain ⟨x, hx⟩ := Finset.card_pos.1 h
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have hxle : ∀ (X : Finset ℕ) (x : Finset ℕ × ℕ), x ∈ ctxSet n X t M → x.2 ≤ t := fun X x hx =>
    snd_le hx
  rcases hε with h1 | h1
  · -- `ε = 1`: `P` has an extra context at `t`, `Q` at `0`
    rw [h1] at d0 dt
    obtain ⟨x₀, hx₀, hxr⟩ := hsx P t (by omega)
    obtain ⟨y₀, hy₀, hyr⟩ := hsx Q 0 (by omega)
    refine ⟨x₀, hx₀, y₀, hy₀, ?_, Or.inl ⟨h1, hxr, hyr⟩⟩
    refine exists_equiv_of_class_counts (A := A) (t := t) (fun x hx => hxle P x (mem_of_mem_erase hx))
      (fun y hy => hxle Q y (mem_of_mem_erase hy)) ?_
    refine erase_counts t 0 hrt0 hx₀ hy₀ hxr hyr ?_
    intro a ha
    have := hd a ha
    rw [h1] at this
    exact this
  · rw [h1] at d0 dt
    obtain ⟨x₀, hx₀, hxr⟩ := hsx P 0 (by omega)
    obtain ⟨y₀, hy₀, hyr⟩ := hsx Q t (by omega)
    refine ⟨x₀, hx₀, y₀, hy₀, ?_, Or.inr ⟨h1, hxr, hyr⟩⟩
    refine exists_equiv_of_class_counts (A := A) (t := t) (fun x hx => hxle P x (mem_of_mem_erase hx))
      (fun y hy => hxle Q y (mem_of_mem_erase hy)) ?_
    refine erase_counts 0 t (fun h => hnr h) hx₀ hy₀ hxr hyr ?_
    intro a ha
    have := hd a ha
    rw [h1] at this
    by_cases h0 : Reach A t a 0
    · have hnt : ¬ Reach A t a t := fun h => hnr (reach_trans (reach_symm h0) h)
      simp only [h0, hnt, ite_true, ite_false] at this ⊢
      omega
    · by_cases ht' : Reach A t a t
      · simp only [h0, ht', ite_true, ite_false] at this ⊢
        omega
      · simp only [h0, ht', ite_false] at this ⊢
        omega

end Buffer

end SkewRibbonCuts
