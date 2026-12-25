/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Lists and multisets with prescribed classes, and the power-of-two tests

The counting lemmas behind `eq:component-count` and `subsec:component-counts`: for a
classification `s : α → β` with finite fibers inside a predicate `P`, the number of lists whose
classes form the multiset `M` is the multinomial coefficient times the product of the class sizes,
the number of multisets is a product of multichoose numbers, and the two criteria for these
numbers to be powers of two.
-/

namespace SkewExistenceAyb.Components

open Finset
open scoped Nat

variable {α β : Type*} [DecidableEq α] [DecidableEq β] (P : α → Prop) (s : α → β)

/-- The members of the class `b`. -/
def fiberSet (b : β) : Set α := {x | P x ∧ s x = b}

/-- The lists of admissible elements whose classes form `M`. -/
def listSet (M : Multiset β) : Set (List α) := {L | (∀ x ∈ L, P x) ∧ (L.map s : Multiset β) = M}

theorem listSet_zero : listSet P s 0 = {[]} := by
  ext L
  simp only [listSet, Set.mem_setOf_eq, Multiset.coe_eq_zero, List.map_eq_nil_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h => h.2, fun h => by simp [h]⟩

theorem listSet_eq_biUnion {M : Multiset β} (hM : M ≠ 0) :
    listSet P s M = ⋃ b ∈ M.toFinset,
      Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b)) := by
  ext L
  simp only [Set.mem_iUnion, Set.mem_image2, exists_prop, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hP, hL⟩
    rcases L with _ | ⟨x, L⟩
    · exact absurd hL.symm (by simpa using hM)
    rw [List.map_cons, ← Multiset.cons_coe] at hL
    refine ⟨s x, hL ▸ Multiset.mem_cons_self _ _, x, ⟨hP _ List.mem_cons_self, rfl⟩, L,
      ⟨fun y hy => hP _ (List.mem_cons_of_mem _ hy), ?_⟩, rfl⟩
    rw [← hL, Multiset.erase_cons_head]
  · rintro ⟨b, hb, x, ⟨hx, rfl⟩, L', ⟨hL', e⟩, rfl⟩
    refine ⟨List.forall_mem_cons.2 ⟨hx, hL'⟩, ?_⟩
    rw [List.map_cons, ← Multiset.cons_coe, e, Multiset.cons_erase hb]

theorem prod_factorial_count_erase {M : Multiset β} {b : β} (hb : b ∈ M) (f : β → ℕ) :
    (∏ a ∈ M.toFinset, (M.count a)! * f a ^ M.count a)
      = M.count b * f b *
        ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)! * f a ^ (M.erase b).count a := by
  have hsub : (M.erase b).toFinset ⊆ M.toFinset := fun a ha =>
    Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.1 ha))
  have hbM : b ∈ M.toFinset := Multiset.mem_toFinset.2 hb
  rw [prod_subset hsub (f := fun a => ((M.erase b).count a)! * f a ^ (M.erase b).count a)
    (fun a _ ha => by
      rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 ha)]
      simp),
    ← mul_prod_erase _ _ hbM, ← mul_prod_erase _ _ hbM, ← mul_assoc]
  congr 1
  · obtain ⟨n, hn⟩ : ∃ n, M.count b = n + 1 :=
      ⟨M.count b - 1, by have := Multiset.count_pos.2 hb; omega⟩
    rw [Multiset.count_erase_self, hn, Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
    ring
  · refine prod_congr rfl fun a ha => ?_
    rw [Multiset.count_erase_of_ne (mem_erase.1 ha).1]

/-- **The ordered count**: the lists with classes `M` are finitely many, and their number times
`∏ m_b!` is `|M|! ∏ c_b ^ m_b`. -/
theorem ncard_listSet_mul (M : Multiset β) (hfin : ∀ b ∈ M, (fiberSet P s b).Finite) :
    (listSet P s M).Finite ∧
      (listSet P s M).ncard * ∏ b ∈ M.toFinset, (M.count b)!
        = (Multiset.card M)! * ∏ b ∈ M.toFinset, (fiberSet P s b).ncard ^ M.count b := by
  induction hn : Multiset.card M generalizing M with
  | zero =>
    rw [Multiset.card_eq_zero] at hn
    subst hn
    simp [listSet_zero]
  | succ n ih =>
    have hM : M ≠ 0 := by rintro rfl; simp at hn
    have step : ∀ b ∈ M.toFinset,
        (Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).Finite ∧
        (Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).ncard *
            ∏ a ∈ M.toFinset, (M.count a)!
          = n ! * M.count b * ∏ a ∈ M.toFinset, (fiberSet P s a).ncard ^ M.count a := by
      intro b hb
      rw [Multiset.mem_toFinset] at hb
      obtain ⟨h1, h2⟩ := ih (M.erase b) (fun a ha => hfin a (Multiset.mem_of_mem_erase ha))
        (by rw [Multiset.card_erase_of_mem hb, hn]; rfl)
      refine ⟨(hfin b hb).image2 _ h1, ?_⟩
      have hcard : (Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).ncard
          = (fiberSet P s b).ncard * (listSet P s (M.erase b)).ncard := by
        rw [← Set.image_uncurry_prod, Set.ncard_image_of_injective, Set.ncard_prod]
        rintro ⟨x, L⟩ ⟨y, K⟩ h
        simpa [Function.uncurry] using h
      have e1 := prod_factorial_count_erase hb (fun _ => 1)
      simp only [one_pow, mul_one] at e1
      have e2 := prod_factorial_count_erase hb (fun a => (fiberSet P s a).ncard)
      rw [prod_mul_distrib, prod_mul_distrib] at e2
      rw [hcard, e1]
      have hpos : 0 < ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)! :=
        prod_pos fun a _ => Nat.factorial_pos _
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      calc (fiberSet P s b).ncard * (listSet P s (M.erase b)).ncard *
            (M.count b * ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!) *
            ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!
          = M.count b * (fiberSet P s b).ncard *
              ((listSet P s (M.erase b)).ncard *
                ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!) *
              ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)! := by ring
        _ = n ! * (M.count b * (fiberSet P s b).ncard *
              ((∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!) *
                ∏ a ∈ (M.erase b).toFinset,
                  (fiberSet P s a).ncard ^ (M.erase b).count a)) := by rw [h2]; ring
        _ = n ! * (M.count b *
              ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!) *
              ∏ a ∈ M.toFinset, (fiberSet P s a).ncard ^ M.count a *
              1 ^ 0 := by
            have := e2
            simp only [one_pow, mul_one, pow_zero] at this ⊢
            rw [e1] at this
            have h3 : (∏ a ∈ M.toFinset, (fiberSet P s a).ncard ^ M.count a) *
                (M.count b * ∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!)
                = M.count b * (fiberSet P s b).ncard *
                  ((∏ a ∈ (M.erase b).toFinset, ((M.erase b).count a)!) *
                    ∏ a ∈ (M.erase b).toFinset,
                      (fiberSet P s a).ncard ^ (M.erase b).count a) := by
              rw [mul_comm]; exact this
            rw [← h3]; ring
        _ = _ := by simp only [pow_zero, mul_one]; ring
    have hdisj : (M.toFinset : Set β).PairwiseDisjoint fun b =>
        Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b)) := by
      intro a _ b _ hab
      refine Set.disjoint_left.2 ?_
      rintro L ⟨x, hx, K, -, rfl⟩ ⟨y, hy, K', -, h⟩
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact hab (hx.2.symm.trans hy.2)
    rw [listSet_eq_biUnion P s hM]
    refine ⟨(M.toFinset.finite_toSet).biUnion fun b hb => (step b hb).1, ?_⟩
    have hU : (⋃ b ∈ M.toFinset,
          Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).ncard
        = ∑ b ∈ M.toFinset,
          (Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).ncard := by
      classical
      set F : β → Finset (List α) := fun b =>
        if h : (Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b))).Finite
        then h.toFinset else ∅ with hF
      have hFc : ∀ b ∈ M.toFinset,
          (F b : Set (List α)) = Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b)) := by
        intro b hb
        simp only [hF, dite_eq_left (step b hb).1, Set.Finite.coe_toFinset]
      have e : (⋃ b ∈ M.toFinset,
            Set.image2 List.cons (fiberSet P s b) (listSet P s (M.erase b)))
          = (M.toFinset.biUnion F : Set (List α)) := by
        rw [coe_biUnion]
        exact Set.iUnion₂_congr fun b hb => (hFc b hb).symm
      rw [e, Set.ncard_coe_finset, card_biUnion]
      · exact sum_congr rfl fun b hb => by rw [← hFc b hb, Set.ncard_coe_finset]
      · intro a ha b hb hab
        rw [Function.onFun, ← disjoint_coe, hFc a ha, hFc b hb]
        exact hdisj ha hb hab
    rw [hU, sum_mul, sum_congr rfl fun b hb => (step b hb).2, ← sum_mul, ← mul_sum,
      Multiset.toFinset_sum_count_eq, hn, Nat.factorial_succ]
    ring

/-- The ordered count as a multinomial coefficient. -/
theorem ncard_listSet (M : Multiset β) (hfin : ∀ b ∈ M, (fiberSet P s b).Finite) :
    (listSet P s M).ncard = Nat.multinomial M.toFinset (fun b => M.count b) *
      ∏ b ∈ M.toFinset, (fiberSet P s b).ncard ^ M.count b := by
  have h := (ncard_listSet_mul P s M hfin).2
  have h2 := Nat.multinomial_spec M.toFinset (fun b => M.count b)
  rw [Multiset.toFinset_sum_count_eq] at h2
  have hpos : 0 < ∏ b ∈ M.toFinset, (M.count b)! := prod_pos fun a _ => Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [h, ← h2]
  ring

/-! ### Multisets -/

/-- The multisets of admissible elements whose classes form `M`. -/
def msetSet (M : Multiset β) : Set (Multiset α) := {S | (∀ x ∈ S, P x) ∧ S.map s = M}

theorem card_finsetSym (t : Finset α) (k : ℕ) : (t.sym k).card = t.card.multichoose k := by
  classical
  have : t.sym k = (univ : Finset (Sym t k)).image (Sym.map Subtype.val) := by
    ext m
    simp only [mem_sym_iff, mem_image, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨m.attach.map fun x => ⟨x.1, h _ x.2⟩, ?_⟩
      rw [Sym.map_map]
      exact Sym.attach_map_coe m
    · rintro ⟨n, rfl⟩ a ha
      obtain ⟨x, -, rfl⟩ := Sym.mem_map.1 ha
      exact x.2
  rw [this, card_image_of_injective _ (Sym.map_injective Subtype.val_injective _), card_univ,
    Sym.card_sym_eq_multichoose, Fintype.card_coe]

/-- **The unordered count** `∏ ((c_b, m_b))`, a product of multichoose numbers. -/
theorem ncard_msetSet (M : Multiset β) (hfin : ∀ b ∈ M, (fiberSet P s b).Finite) :
    (msetSet P s M).ncard
      = ∏ b ∈ M.toFinset, (fiberSet P s b).ncard.multichoose (M.count b) := by
  classical
  let F : β → Finset α := fun b => if h : (fiberSet P s b).Finite then h.toFinset else ∅
  have hF : ∀ b ∈ M, ∀ x, x ∈ F b ↔ P x ∧ s x = b := by
    intro b hb x
    simp only [F, dite_eq_left (hfin b hb), Set.Finite.mem_toFinset]
    rfl
  have hFc : ∀ b ∈ M, (F b).card = (fiberSet P s b).ncard := by
    intro b hb
    simp only [F, dite_eq_left (hfin b hb), ← Set.ncard_eq_toFinset_card _ (hfin b hb)]
  have part : ∀ S ∈ msetSet P s M, ∀ b, (S.filter fun x => s x = b).map s
      = Multiset.replicate (M.count b) b := by
    intro S hS b
    rw [← hS.2, Multiset.count_map]
    refine Multiset.eq_replicate.2 ⟨?_, fun c hc => ?_⟩
    · rw [Multiset.card_map]
      exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm)
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hc
      exact (Multiset.mem_filter.1 hx).2
  set t : Finset (∀ b ∈ M.toFinset, Sym α (M.count b)) :=
    M.toFinset.pi fun b => (F b).sym (M.count b) with ht
  let glue : (∀ b ∈ M.toFinset, Sym α (M.count b)) → Multiset α := fun g =>
    ∑ b ∈ M.toFinset.attach, (g b.1 b.2 : Multiset α)
  have mem_g : ∀ g ∈ t, ∀ b (hb : b ∈ M.toFinset), ∀ x ∈ (g b hb : Multiset α),
      P x ∧ s x = b := by
    intro g hg b hb x hx
    have := mem_sym_iff.1 (mem_pi.1 hg b hb) x hx
    exact (hF b (Multiset.mem_toFinset.1 hb) x).1 this
  have filter_glue : ∀ g ∈ t, ∀ b (hb : b ∈ M.toFinset),
      (glue g).filter (fun x => s x = b) = (g b hb : Multiset α) := by
    intro g hg b hb
    simp only [glue]
    have fs : ∀ (u : Finset M.toFinset) (f : M.toFinset → Multiset α),
        (∑ c ∈ u, f c).filter (fun x => s x = b) = ∑ c ∈ u, (f c).filter fun x => s x = b := by
      intro u f
      induction u using Finset.cons_induction with
      | empty => simp
      | cons c u hc ih => rw [sum_cons, sum_cons, Multiset.filter_add, ih]
    rw [fs, sum_eq_single_of_mem ⟨b, hb⟩ (mem_attach _ _)]
    · exact Multiset.filter_eq_self.2 fun x hx => (mem_g g hg b hb x hx).2
    · intro c _ hc
      refine Multiset.filter_eq_nil.2 fun x hx h => hc (Subtype.ext ?_)
      exact (mem_g g hg c.1 c.2 x hx).2.symm.trans h
  have image : msetSet P s M = glue '' (t : Set _) := by
    ext S
    constructor
    · intro hS
      have hcard : ∀ b, Multiset.card (S.filter fun x => s x = b) = M.count b := by
        intro b
        have := congrArg Multiset.card (part S hS b)
        rwa [Multiset.card_map, Multiset.card_replicate] at this
      refine ⟨fun b _ => ⟨S.filter fun x => s x = b, hcard b⟩, ?_, ?_⟩
      · refine mem_pi.2 fun b hb => mem_sym_iff.2 fun x hx => ?_
        have hx' := Multiset.mem_filter.1 hx
        exact (hF b (Multiset.mem_toFinset.1 hb) x).2 ⟨hS.1 _ hx'.1, hx'.2⟩
      · change (∑ b ∈ M.toFinset.attach, S.filter fun x => s x = b.1) = S
        rw [sum_attach M.toFinset fun b => S.filter fun x => s x = b]
        ext x
        rw [Multiset.count_sum']
        simp only [Multiset.count_filter]
        rw [sum_ite_eq]
        split_ifs with h
        · rfl
        · refine (Multiset.count_eq_zero.2 fun hx => h (Multiset.mem_toFinset.2 ?_)).symm
          rw [← hS.2]
          exact Multiset.mem_map_of_mem _ hx
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨b, -, hb⟩ := Multiset.mem_sum.1 hx
        exact (mem_g g hg b.1 b.2 x hb).1
      · have h1 : ∀ b : M.toFinset, (g b.1 b.2 : Multiset α).map s
            = Multiset.replicate (M.count b.1) b.1 := by
          intro b
          refine Multiset.eq_replicate.2 ⟨by rw [Multiset.card_map]; exact (g b.1 b.2).2,
            fun c hc => ?_⟩
          obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hc
          exact (mem_g g hg b.1 b.2 x hx).2
        change (Multiset.mapAddMonoidHom s) (∑ b ∈ M.toFinset.attach, _) = M
        rw [map_sum]
        simp only [Multiset.coe_mapAddMonoidHom, h1]
        rw [sum_attach M.toFinset fun b => Multiset.replicate (M.count b) b]
        simp only [← Multiset.nsmul_singleton]
        exact Multiset.toFinset_sum_count_nsmul_eq M
  rw [image, Set.InjOn.ncard_image, Set.ncard_coe_finset, ht, card_pi]
  · refine prod_congr rfl fun b hb => ?_
    rw [card_finsetSym, hFc b (Multiset.mem_toFinset.1 hb)]
  · intro g hg g' hg' h
    funext b hb
    refine Sym.coe_injective ?_
    rw [← filter_glue g hg b hb, ← filter_glue g' hg' b hb, h]

/-! ### Powers of two -/

/-- A binomial coefficient `C(n, j)` with `2 ≤ j ≤ n - 2` is not a power of two. -/
theorem choose_ne_two_pow {n j a : ℕ} (h2 : 2 ≤ j) (hj : j + 2 ≤ n) : n.choose j ≠ 2 ^ a := by
  intro h
  have ha : a ≤ Nat.log 2 n := by
    have := Nat.factorization_choose_le_log (p := 2) (n := n) (k := j)
    rwa [h, Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at this
  have hle : n.choose j ≤ n := by
    rw [h]
    exact (Nat.pow_le_pow_right two_pos ha).trans (Nat.pow_log_le_self 2 (by omega))
  have hlt : n < n.choose 2 := by
    rw [Nat.choose_two_right, Nat.lt_div_iff_mul_lt two_pos]
    have : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have hmono : n.choose 2 ≤ n.choose j := by
    have up : ∀ k, 2 ≤ k → k ≤ n / 2 → n.choose 2 ≤ n.choose k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih =>
        intro h
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    rcases le_or_gt j (n / 2) with hc | hc
    · exact up j h2 hc
    · rw [← Nat.choose_symm (show j ≤ n by omega)]
      exact up (n - j) (by omega) (by omega)
  omega

theorem two_pow_of_dvd {x a : ℕ} (h : x ∣ 2 ^ a) : ∃ b, x = 2 ^ b := by
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨b, hb⟩

/-- With at least two types, a multinomial coefficient which is a power of two has a type of
multiplicity one, the total is a power of two, and the multinomial splits off that type. -/
theorem multinomial_two_pow_split {ι : Type*} [DecidableEq ι] {t : Finset ι} {m : ι → ℕ}
    (hm : ∀ i ∈ t, 0 < m i) (ht : 2 ≤ t.card) {a : ℕ} (h : Nat.multinomial t m = 2 ^ a) :
    ∃ i ∈ t, m i = 1 ∧ (∃ b, ∑ j ∈ t, m j = 2 ^ b) ∧
      ∃ c, Nat.multinomial (t.erase i) m = 2 ^ c := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image t m (card_pos.1 (by omega))
  refine ⟨i, hi, ?_⟩
  have hsum : ∑ j ∈ t, m j = m i + ∑ j ∈ t.erase i, m j := (add_sum_erase _ _ hi).symm
  have hrest : m i ≤ ∑ j ∈ t.erase i, m j := by
    obtain ⟨j, hj⟩ : (t.erase i).Nonempty :=
      card_pos.1 (by rw [card_erase_of_mem hi]; omega)
    exact (hmin j (mem_of_mem_erase hj)).trans (single_le_sum (fun _ _ => Nat.zero_le _) hj)
  have hsplit : Nat.multinomial t m
      = (∑ j ∈ t, m j).choose (m i) * Nat.multinomial (t.erase i) m := by
    conv_lhs => rw [← insert_erase hi]
    rw [Nat.multinomial_insert (notMem_erase _ _), ← hsum]
  rw [hsplit] at h
  obtain ⟨b, hb⟩ := two_pow_of_dvd (h ▸ dvd_mul_right _ _)
  have h1 : m i = 1 := by
    by_contra hc
    have := hm i hi
    exact choose_ne_two_pow (by omega) (by omega) hb
  refine ⟨h1, ⟨b, ?_⟩, two_pow_of_dvd (h ▸ dvd_mul_left _ _)⟩
  rwa [h1, Nat.choose_one_right] at hb

/-- **When the ordered factor is a power of two** (`subsec:component-counts`): exactly for one
type, or two types of multiplicities `1, k - 1` with `k` a power of two. -/
theorem multinomial_two_pow_iff {ι : Type*} [DecidableEq ι] {t : Finset ι} {m : ι → ℕ}
    (hm : ∀ i ∈ t, 0 < m i) (ht : t.Nonempty) :
    (∃ a, Nat.multinomial t m = 2 ^ a) ↔
      t.card = 1 ∨ (t.card = 2 ∧ (∃ i ∈ t, m i = 1) ∧ ∃ b, ∑ j ∈ t, m j = 2 ^ b) := by
  have one : ∀ i, Nat.multinomial {i} m = 1 := fun i => Nat.multinomial_singleton _ _
  constructor
  · rintro ⟨a, ha⟩
    have hpos : 0 < t.card := card_pos.2 ht
    rcases eq_or_lt_of_le (show 1 ≤ t.card by omega) with h1 | h2
    · exact .inl h1.symm
    obtain ⟨i, hi, hmi, ⟨b, hb⟩, c, hc⟩ := multinomial_two_pow_split hm h2 ha
    refine .inr ⟨?_, ⟨i, hi, hmi⟩, b, hb⟩
    by_contra h3
    have h3' : 2 ≤ (t.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨j, hj, -, ⟨d, hd⟩, -⟩ := multinomial_two_pow_split
      (fun j hj => hm j (mem_of_mem_erase hj)) h3' hc
    have hsum : ∑ j ∈ t, m j = 1 + ∑ j ∈ t.erase i, m j := by rw [← hmi, add_sum_erase _ _ hi]
    have h2le : 2 ≤ ∑ j ∈ t.erase i, m j :=
      h3'.trans (by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun j hj => hm j (mem_of_mem_erase hj))
    rw [hb, hd] at hsum
    rw [hd] at h2le
    have even : ∀ e, 2 ≤ 2 ^ e → 2 ∣ 2 ^ e := by
      intro e he
      exact dvd_pow_self 2 (by rintro rfl; simp at he)
    have e1 := even d h2le
    have e2 := even b (by omega)
    omega
  · rintro (h1 | ⟨h2, ⟨i, hi, hmi⟩, b, hb⟩)
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      exact ⟨0, by rw [one, pow_zero]⟩
    · refine ⟨b, ?_⟩
      obtain ⟨j, hj⟩ := card_eq_one.1 (show (t.erase i).card = 1 by
        rw [card_erase_of_mem hi]; omega)
      conv_lhs => rw [← insert_erase hi]
      rw [Nat.multinomial_insert (notMem_erase _ _), add_sum_erase _ _ hi, hj, one, mul_one,
        hmi, Nat.choose_one_right, hb]

/-- **When a multichoose factor of a class of size `2 ^ r` is a power of two**: exactly when the
class is a singleton, the multiplicity is one, or the class has two members and `m + 1` is a
power of two. -/
theorem multichoose_two_pow_iff {r m : ℕ} (hm : 0 < m) :
    (∃ a, (2 ^ r).multichoose m = 2 ^ a) ↔
      2 ^ r = 1 ∨ m = 1 ∨ (2 ^ r = 2 ∧ ∃ b, m + 1 = 2 ^ b) := by
  have hc : 0 < 2 ^ r := Nat.two_pow_pos r
  rw [Nat.multichoose_eq]
  constructor
  · rintro ⟨a, ha⟩
    by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3⟩ := h
    by_cases h4 : 2 ^ r = 2
    · rw [h4, show 2 + m - 1 = m + 1 by omega, Nat.choose_succ_self_right] at ha
      exact h3 h4 a ha
    · exact choose_ne_two_pow (n := 2 ^ r + m - 1) (j := m) (a := a) (by omega) (by omega) ha
  · rintro (h1 | rfl | ⟨h2, b, hb⟩)
    · refine ⟨0, ?_⟩
      rw [h1, show 1 + m - 1 = m by omega, Nat.choose_self, pow_zero]
    · exact ⟨r, by rw [show 2 ^ r + 1 - 1 = 2 ^ r by omega, Nat.choose_one_right]⟩
    · refine ⟨b, ?_⟩
      rw [h2, show 2 + m - 1 = m + 1 by omega, Nat.choose_succ_self_right, hb]

end SkewExistenceAyb.Components
