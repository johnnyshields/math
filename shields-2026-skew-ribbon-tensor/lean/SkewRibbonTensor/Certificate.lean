/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Birth graphs, distinguishing certificate, and independent basis selection

Formalizes `shields-2026-skew-ribbon-tensor.tex`, section `sec:certificate` (`eq:birth`,
`lem:births`, `eq:birth-coefficient`, `eq:certificate`, `thm:certificate`, `cor:basis`).

Defines the birth graphs `birthAdj`, `birthReach`, birth sets `birthSet`, `isBirth`, and the
recursive exterior and sign data `birthExt`, `birthSign` (`eq:birth`).  Using weighted homogeneity
of `sampleU`, `sampleV`, `sampleR` and the hereditary component property (`hcp_births`), it proves
`lem:births` and `eq:birth-coefficient` and the discrepancy and part-count bounds used in
`eq:certificate` and `thm:certificate`.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings Finset MvPolynomial

/-! ### Birth graphs and recursion (`eq:birth`) -/

/-- Adjacency in the graph on `{0, …, t}` with edge distances `B`. -/
def birthAdj (B : Finset ℕ) (t a b : ℕ) : Prop :=
  a ≤ t ∧ b ≤ t ∧ ∃ d ∈ B, a + d = b ∨ b + d = a

/-- Reachability in the graph on `{0, …, t}` with edge distances `B`. -/
def birthReach (B : Finset ℕ) (t : ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (birthAdj B t)

lemma birthAdj_symm {B : Finset ℕ} {t a b : ℕ} (h : birthAdj B t a b) : birthAdj B t b a :=
  ⟨h.2.1, h.1, let ⟨d, hd, hxy⟩ := h.2.2; ⟨d, hd, hxy.symm⟩⟩

lemma birthReach_symm {B : Finset ℕ} {t a b : ℕ} (h : birthReach B t a b) : birthReach B t b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact Relation.ReflTransGen.head (birthAdj_symm hcb) ih

lemma birthReach_trans {B : Finset ℕ} {t a b c : ℕ} (h : birthReach B t a b)
    (h' : birthReach B t b c) : birthReach B t a c := Relation.ReflTransGen.trans h h'

lemma birthReach_mono {B B' : Finset ℕ} {t t' a b : ℕ} (hB : B ⊆ B') (ht : t ≤ t')
    (h : birthReach B t a b) : birthReach B' t' a b :=
  Relation.ReflTransGen.mono
    (fun _ _ ⟨hx, hy, d, hd, hxy⟩ => ⟨hx.trans ht, hy.trans ht, d, hB hd, hxy⟩) a b h

lemma birthReach_reflect {B : Finset ℕ} {t a b : ℕ} (h : birthReach B t a b) :
    birthReach B t (t - a) (t - b) := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih =>
    obtain ⟨hx, hy, d, hd, hxy⟩ := hxy
    exact ih.tail ⟨by omega, by omega, d, hd, by omega⟩

private def birthAdjPos (B : Finset ℕ) (t a b : ℕ) : Prop := 0 < a ∧ 0 < b ∧ birthAdj B t a b
private def birthReachPos (B : Finset ℕ) (t : ℕ) := Relation.ReflTransGen (birthAdjPos B t)

private lemma exists_pos_tail_of_birthReach {B : Finset ℕ} {t y : ℕ}
    (hB : ∀ d ∈ B, 0 < d) (hy : 0 < y) (h : birthReach B t 0 y) :
    ∃ b ∈ B, 0 < b ∧ b ≤ t ∧ birthReachPos B t b y := by
  revert hy; induction h with
  | refl => intro hy; omega
  | @tail x y' _ hxy ih =>
    intro hy'; by_cases hx0 : x = 0
    · subst hx0; obtain ⟨_, hy', d, hd, hxy'⟩ := hxy
      have hd0 := hB d hd; have hyd : y' = d := by omega
      subst hyd; exact ⟨y', hd, hd0, hy', Relation.ReflTransGen.refl⟩
    · obtain ⟨b, hbB, hb0, hbt, hreach⟩ := ih (by omega)
      exact ⟨b, hbB, hb0, hbt, hreach.tail ⟨by omega, hy', hxy⟩⟩

private lemma birthReachPos_reflect_shift {B B' : Finset ℕ} {i a b : ℕ}
    (hB : B ⊆ B') (hia : i < a) (h : birthReachPos B i b i) :
    birthReach B' (a - 1) (a - b) (a - i) := by
  have key : ∀ c, birthReachPos B i b c → birthReach B' (a - 1) (a - b) (a - c) := by
    intro c hc
    induction hc with
    | refl => exact .refl
    | tail _ hxy ih =>
      obtain ⟨hx0, hy0, hxi, hyi, d, hd, hxy⟩ := hxy
      exact ih.tail ⟨by omega, by omega, d, hB hd, by omega⟩
  exact key i h

open Classical in
/-- The set of birth distances `≤ a` for cut sets `P, Q`. -/
noncomputable def birthSet (P Q : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 =>
    if ¬ birthReach (birthSet P Q n) (n + 1) 0 (n + 1) ∧
        ((n + 1 ∈ P) ≠ (n + 1 ∈ Q) ∨
          ∃ s ∈ birthSet P Q n, s < n + 1 ∧ (n + 1 - s ∈ P) ≠ (n + 1 ∈ P))
    then insert (n + 1) (birthSet P Q n)
    else birthSet P Q n

/-- `a` is a birth for `(P, Q)` (`eq:birth`). -/
def isBirth (P Q : Finset ℕ) (a : ℕ) : Prop :=
  0 < a ∧ ¬ birthReach (birthSet P Q (a - 1)) a 0 a ∧
    ((a ∈ P) ≠ (a ∈ Q) ∨ ∃ s ∈ birthSet P Q (a - 1), s < a ∧ (a - s ∈ P) ≠ (a ∈ P))

open Classical in
/-- The exterior multiset `ℳ_a` associated to a birth `a` (`eq:birth`). -/
noncomputable def birthExt (P Q : Finset ℕ) (a : ℕ) : Multiset ℕ :=
  if _h1 : (a ∈ P) ≠ (a ∈ Q) then {a}
  else
    let S := (birthSet P Q (a - 1)).filter (fun s => s < a ∧ (a - s ∈ P) ≠ (a ∈ P))
    if h2 : S.Nonempty then birthExt P Q (S.min' h2) + {a - S.min' h2} else {a}
termination_by a
decreasing_by exact (Finset.mem_filter.mp (Finset.min'_mem _ h2)).2.1

open Classical in
/-- The sign `ε_a ∈ {±1}` associated to a birth `a` (`eq:birth`). -/
noncomputable def birthSign (P Q : Finset ℕ) (a : ℕ) : ℤ :=
  if _h1 : (a ∈ P) ≠ (a ∈ Q) then cutBit P a - cutBit Q a
  else
    let S := (birthSet P Q (a - 1)).filter (fun s => s < a ∧ (a - s ∈ P) ≠ (a ∈ P))
    if h2 : S.Nonempty then (2 * cutBit P a - 1) * birthSign P Q (S.min' h2) else 0
termination_by a
decreasing_by exact (Finset.mem_filter.mp (Finset.min'_mem _ h2)).2.1

@[simp] lemma birthSet_zero (P Q : Finset ℕ) : birthSet P Q 0 = ∅ := by simp [birthSet]

lemma birthSet_succ_subset (P Q : Finset ℕ) (t : ℕ) : birthSet P Q t ⊆ birthSet P Q (t + 1) := by
  rw [birthSet]; split_ifs; exacts [Finset.subset_insert _ _, Finset.Subset.refl _]

lemma mem_birthSet_succ {P Q : Finset ℕ} {t s : ℕ} (h : s ∈ birthSet P Q (t + 1)) :
    s = t + 1 ∨ s ∈ birthSet P Q t := by
  rw [birthSet] at h; split_ifs at h; exacts [Finset.mem_insert.mp h, Or.inr h]

lemma birthSet_subset {P Q : Finset ℕ} {t s : ℕ} (h : s ∈ birthSet P Q t) : 0 < s ∧ s ≤ t := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    rcases mem_birthSet_succ h with rfl | h
    · exact ⟨Nat.zero_lt_succ t, le_rfl⟩
    · have := ih h; exact ⟨this.1, by omega⟩

lemma birthSet_mono {P Q : Finset ℕ} {t t' : ℕ} (h : t ≤ t') :
    birthSet P Q t ⊆ birthSet P Q t' := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (birthSet_succ_subset P Q _)

lemma isBirth_iff_mem_birthSet {P Q : Finset ℕ} {a : ℕ} :
    isBirth P Q a ↔ a ∈ birthSet P Q a := by
  cases a with
  | zero => simp [isBirth]
  | succ n =>
    unfold isBirth; rw [birthSet]; simp only [Nat.add_sub_cancel, Nat.zero_lt_succ, true_and]
    split_ifs with h; exacts [⟨fun _ => Finset.mem_insert_self _ _, fun _ => h⟩,
      ⟨fun h' => absurd h' h, fun ha => by have := birthSet_subset ha; omega⟩]

lemma mem_birthSet_iff_le {P Q : Finset ℕ} {t t' s : ℕ} (h : t ≤ t') :
    s ∈ birthSet P Q t ↔ s ∈ birthSet P Q t' ∧ s ≤ t := by
  refine ⟨fun hs => ⟨birthSet_mono h hs, (birthSet_subset hs).2⟩, fun ⟨hs, hst⟩ => ?_⟩
  have key : ∀ n, t ≤ n → s ∈ birthSet P Q n → s ∈ birthSet P Q t := by
    intro n
    induction n with
    | zero => intro h0 hs0; rw [show t = 0 by omega]; exact hs0
    | succ m ih =>
      intro hm hsm
      by_cases htm : t = m + 1
      · rwa [htm]
      · rcases mem_birthSet_succ hsm with rfl | h'
        · omega
        · exact ih (by omega) h'
  exact key t' h hs

lemma mem_birthSet_self {P Q : Finset ℕ} {t s : ℕ} (h : s ∈ birthSet P Q t) : isBirth P Q s := by
  rw [isBirth_iff_mem_birthSet]; exact (mem_birthSet_iff_le (birthSet_subset h).2).mpr ⟨h, le_rfl⟩

lemma birthReach_birthSet_restrict {P Q : Finset ℕ} {tt t a b : ℕ} (h : tt ≤ t) :
    birthReach (birthSet P Q t) tt a b ↔ birthReach (birthSet P Q tt) tt a b := by
  have hadj : birthAdj (birthSet P Q t) tt = birthAdj (birthSet P Q tt) tt := by
    funext x y; apply propext; constructor
    · rintro ⟨hx, hy, d, hd, hxy⟩
      exact ⟨hx, hy, d, (mem_birthSet_iff_le h).mpr ⟨hd, by omega⟩, hxy⟩
    · rintro ⟨hx, hy, d, hd, hxy⟩; exact ⟨hx, hy, d, birthSet_mono h hd, hxy⟩
  unfold birthReach; rw [hadj]

lemma birthExt_case1 {P Q : Finset ℕ} {a : ℕ} (h1 : (a ∈ P) ≠ (a ∈ Q)) : birthExt P Q a = {a} := by
  rw [birthExt, dite_eq_left h1]

lemma birthSign_case1 {P Q : Finset ℕ} {a : ℕ} (h1 : (a ∈ P) ≠ (a ∈ Q)) :
    birthSign P Q a = cutBit P a - cutBit Q a := by rw [birthSign, dite_eq_left h1]

lemma exists_least_birth_witness {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a)
    (h1 : ¬ ((a ∈ P) ≠ (a ∈ Q))) :
    ∃ s, s ∈ birthSet P Q (a - 1) ∧ s < a ∧ (a - s ∈ P) ≠ (a ∈ P) ∧
      (∀ s' ∈ birthSet P Q (a - 1), s' < a → (a - s' ∈ P) ≠ (a ∈ P) → s ≤ s') ∧
      birthExt P Q a = birthExt P Q s + {a - s} ∧
      birthSign P Q a = (2 * cutBit P a - 1) * birthSign P Q s := by
  classical
  obtain ⟨s₀, hs₀, hs₀lt, hs₀w⟩ := hb.2.2.resolve_left h1
  set S := (birthSet P Q (a - 1)).filter (fun s => s < a ∧ (a - s ∈ P) ≠ (a ∈ P))
  have hne : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hs₀lt, hs₀w⟩⟩
  have hs_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
  refine ⟨S.min' hne, hs_mem.1, hs_mem.2.1, hs_mem.2.2,
    fun s' hs' hslt hsw => Finset.min'_le S s' (Finset.mem_filter.mpr ⟨hs', hslt, hsw⟩), ?_, ?_⟩
  · rw [birthExt]; simp only [h1, dite_false]; exact dite_eq_left hne
  · rw [birthSign]; simp only [h1, dite_false]; exact dite_eq_left hne

lemma birthExt_pos {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) :
    ∀ p ∈ birthExt P Q a, 0 < p := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro p hp; by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthExt_case1 h1, Multiset.mem_singleton] at hp; rw [hp]; exact hb.1
    · obtain ⟨s, hs, hslt, _, _, hExt, _⟩ := exists_least_birth_witness hb h1
      rw [hExt, Multiset.mem_add] at hp; rcases hp with hp | hp
      · exact ih s hslt (mem_birthSet_self hs) p hp
      · rw [Multiset.mem_singleton.mp hp]; omega

lemma birthExt_sum {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) : (birthExt P Q a).sum = a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthExt_case1 h1, Multiset.sum_singleton]
    · obtain ⟨s, hs, hslt, _, _, hExt, _⟩ := exists_least_birth_witness hb h1
      rw [hExt, Multiset.sum_add, Multiset.sum_singleton, ih s hslt (mem_birthSet_self hs)]; omega

lemma birthExt_card_pos {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) : 0 < (birthExt P Q a).card :=
  by by_contra h0; have he := Multiset.card_eq_zero.mp (by omega : (birthExt P Q a).card = 0)
     have hs := birthExt_sum hb; rw [he, Multiset.sum_zero] at hs; have := hb.1; omega

lemma abs_birthSign {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) : |birthSign P Q a| = 1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthSign_case1 h1]; unfold cutBit
      by_cases haP : a ∈ P <;> by_cases haQ : a ∈ Q <;> simp_all
    · obtain ⟨s, hs, hslt, _, _, _, hSign⟩ := exists_least_birth_witness hb h1
      rw [hSign, abs_mul, ih s hslt (mem_birthSet_self hs), mul_one]
      rcases cutBit_eq_zero_or_one P a with h | h <;> simp [h]

/-! ### Monomials, homogeneity, and boundary series recurrences -/

/-- The exponent vector in `ℕ →₀ ℕ` corresponding to a multiset `M : Multiset ℕ`. -/
noncomputable def monomialOfMultiset (M : Multiset ℕ) : ℕ →₀ ℕ := M.toFinsupp

/-- Weighted homogeneity of degree `a` with positive variable indices in `GridRing`. -/
def IsWeightedHomog (a : ℕ) (f : GridRing) : Prop :=
  ∀ d ∈ f.support, (∑ j ∈ d.support, j * d j = a) ∧ ∀ j ∈ d.support, 0 < j

private lemma toFinsupp_toMultiset_eq (d : ℕ →₀ ℕ) :
    Multiset.toFinsupp (Finsupp.toMultiset d) = d := by
  ext n; rw [Multiset.toFinsupp_apply, Finsupp.count_toMultiset]

private lemma toMultiset_toFinsupp_eq (M : Multiset ℕ) :
    Finsupp.toMultiset (Multiset.toFinsupp M) = M := by
  ext n; rw [Finsupp.count_toMultiset, Multiset.toFinsupp_apply]

private lemma toMultiset_add (d₁ d₂ : ℕ →₀ ℕ) :
    Finsupp.toMultiset (d₁ + d₂) = Finsupp.toMultiset d₁ + Finsupp.toMultiset d₂ := by
  ext n; rw [Multiset.count_add, Finsupp.count_toMultiset, Finsupp.count_toMultiset,
    Finsupp.count_toMultiset, Finsupp.add_apply]

private lemma toMultiset_eq_zero_iff (d : ℕ →₀ ℕ) : Finsupp.toMultiset d = 0 ↔ d = 0 :=
  ⟨fun h => by rw [← toFinsupp_toMultiset_eq d, h]; simp, fun h => by subst h; simp⟩

private lemma weightedDeg_add (d₁ d₂ : ℕ →₀ ℕ) :
    (∑ j ∈ (d₁ + d₂).support, j * (d₁ + d₂) j) =
      (∑ j ∈ d₁.support, j * d₁ j) + (∑ j ∈ d₂.support, j * d₂ j) := by
  set U := d₁.support ∪ d₂.support
  have hs12 := Finset.sum_subset Finsupp.support_add
    (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj] : ∀ j ∈ U, j ∉ (d₁ + d₂).support →
      j * (d₁ + d₂) j = 0)
  have hs1 := Finset.sum_subset Finset.subset_union_left
    (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj] : ∀ j ∈ U, j ∉ d₁.support →
      j * d₁ j = 0)
  have hs2 := Finset.sum_subset Finset.subset_union_right
    (fun j _ hj => by simp [Finsupp.notMem_support_iff.mp hj] : ∀ j ∈ U, j ∉ d₂.support →
      j * d₂ j = 0)
  rw [hs12, hs1, hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_; simp [Finsupp.add_apply, mul_add]

lemma monomialOfMultiset_mem_support_iff (M : Multiset ℕ) (j : ℕ) :
    j ∈ (monomialOfMultiset M).support ↔ j ∈ M := by
  rw [monomialOfMultiset, Finsupp.mem_support_iff, Multiset.toFinsupp_apply,
    Multiset.count_ne_zero]

lemma monomialOfMultiset_weightedDeg (M : Multiset ℕ) :
    (∑ j ∈ (monomialOfMultiset M).support, j * (monomialOfMultiset M) j) = M.sum := by
  induction M using Multiset.induction with
  | empty => simp [monomialOfMultiset]
  | cons a M ih =>
    have hadd : monomialOfMultiset (a ::ₘ M) = Finsupp.single a 1 + monomialOfMultiset M := by
      rw [monomialOfMultiset, ← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
      rfl
    rw [hadd, weightedDeg_add, ih, Multiset.sum_cons,
      Finsupp.support_single (a := a) one_ne_zero, Finset.sum_singleton]
    simp

private lemma weightedDeg_toMultiset (d : ℕ →₀ ℕ) :
    (Finsupp.toMultiset d).sum = ∑ j ∈ d.support, j * d j := by
  have h := monomialOfMultiset_weightedDeg (Finsupp.toMultiset d)
  rw [monomialOfMultiset, toFinsupp_toMultiset_eq] at h; exact h.symm

lemma isWeightedHomog_zero (a : ℕ) : IsWeightedHomog a 0 := fun d hd => by simp at hd

lemma isWeightedHomog_one : IsWeightedHomog 0 1 := by
  intro d hd; rw [← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial] at hd
  split_ifs at hd
  · simp at hd
  · rw [Finset.mem_singleton.mp hd]; simp

lemma isWeightedHomog_X {l : ℕ} (hl : 0 < l) : IsWeightedHomog l (MvPolynomial.X l) := by
  intro d hd; rw [MvPolynomial.X, MvPolynomial.support_monomial] at hd
  simp only [one_ne_zero, ite_false, Finset.mem_singleton] at hd
  subst hd; rw [Finsupp.support_single (a := l) one_ne_zero]; simp [hl]

lemma isWeightedHomog_add {a : ℕ} {f g : GridRing} (hf : IsWeightedHomog a f)
    (hg : IsWeightedHomog a g) : IsWeightedHomog a (f + g) := fun d hd => by
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h; exacts [hf d h, hg d h]

lemma isWeightedHomog_neg {a : ℕ} {f : GridRing} (hf : IsWeightedHomog a f) :
    IsWeightedHomog a (-f) := fun d hd => hf d (by rwa [MvPolynomial.support_neg] at hd)

lemma isWeightedHomog_sum {ι : Type*} {a : ℕ} (s : Finset ι) (f : ι → GridRing)
    (h : ∀ i ∈ s, IsWeightedHomog a (f i)) : IsWeightedHomog a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isWeightedHomog_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]; exact isWeightedHomog_add
      (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma isWeightedHomog_mul {a b : ℕ} {f g : GridRing}
    (hf : IsWeightedHomog a f) (hg : IsWeightedHomog b g) : IsWeightedHomog (a + b) (f * g) := by
  intro d hd; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  obtain ⟨hd1, hp1⟩ := hf x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  obtain ⟨hd2, hp2⟩ := hg x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hx']; refine ⟨by rw [weightedDeg_add, hd1, hd2], fun j hj => ?_⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h; exacts [hp1 j h, hp2 j h]

lemma uSeries_X_homogeneous (P : Finset ℕ) (i : ℕ) :
    IsWeightedHomog i (uSeries (fun l => MvPolynomial.X l) P i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    cases i with
    | zero => rw [uSeries_zero]; exact isWeightedHomog_one
    | succ k =>
      by_cases hk : k + 1 ∈ P
      · rw [uSeries_of_mem _ (Nat.zero_lt_succ k) hk]
        refine isWeightedHomog_neg (isWeightedHomog_sum _ _ fun l hl => ?_)
        have hl' := Finset.mem_Ioc.mp hl
        rw [show k + 1 = l + (k + 1 - l) by omega]
        exact isWeightedHomog_mul (isWeightedHomog_X hl'.1) (ih (k + 1 - l) (by omega))
      · rw [uSeries_of_notMem _ (Nat.zero_lt_succ k) hk]; exact isWeightedHomog_zero _

lemma vSeries_X_homogeneous (P : Finset ℕ) (i : ℕ) :
    IsWeightedHomog i (vSeries (fun l => MvPolynomial.X l) P i) := by
  unfold vSeries; refine isWeightedHomog_sum _ _ fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  by_cases hl0 : l = 0
  · subst hl0; simp only [ite_true, Nat.sub_zero, one_mul]; exact uSeries_X_homogeneous P i
  · simp only [hl0, ite_false]; conv_lhs => rw [show i = l + (i - l) by omega]
    exact isWeightedHomog_mul (isWeightedHomog_X (Nat.pos_of_ne_zero hl0))
      (uSeries_X_homogeneous P (i - l))

lemma sampleU_homogeneous (m : ℕ) (P : Finset ℕ) {a : ℕ} (ha : a < m) :
    IsWeightedHomog a (sampleU m P ⟨a, ha⟩) := uSeries_X_homogeneous P a

lemma sampleV_eq_vSeries (m : ℕ) (P : Finset ℕ) (i : Fin m) :
    sampleV m P i = vSeries (fun l => MvPolynomial.X l) P i.val := by
  unfold sampleV tMul vSeries sampleH sampleU
  rw [show (∑ j : Fin m, (if h : j.val ≤ i.val then
        (if i.val - j.val = 0 then (1 : GridRing) else MvPolynomial.X (i.val - j.val)) *
          uSeries (fun l => MvPolynomial.X l) P j.val else 0)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ i.val),
        (if i.val - j.val = 0 then (1 : GridRing) else MvPolynomial.X (i.val - j.val)) *
          uSeries (fun l => MvPolynomial.X l) P j.val by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val ≤ i.val
    · rw [dite_eq_left h, ite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h]]
  refine Finset.sum_bij (fun j _ => i.val - j.val)
    (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
    (fun j₁ h₁ j₂ h₂ heq => Fin.ext (by
      have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
    (fun l hl => ⟨⟨i.val - l, by have := Finset.mem_range.mp hl; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := Finset.mem_range.mp hl; dsimp only; omega⟩,
      by have := Finset.mem_range.mp hl; dsimp only; omega⟩)
    (fun j hj => by
      have := (Finset.mem_filter.mp hj).2; rw [show i.val - (i.val - j.val) = j.val by omega])

private lemma tInvAux_sampleU_homogeneous (m : ℕ) (P : Finset ℕ) {a : ℕ} (ha : a < m) :
    IsWeightedHomog a (tInvAux (sampleU m P) 1 a ha) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero => simp only [tInvAux]; exact isWeightedHomog_one
    | succ k =>
      simp only [tInvAux, neg_mul, one_mul]
      refine isWeightedHomog_neg (isWeightedHomog_sum _ _ fun j _ => ?_)
      have hj' := Finset.mem_range.mp j.2
      convert isWeightedHomog_mul (sampleU_homogeneous m P (a := k + 1 - j.1) (by omega))
        (ih j.1 (by omega) (by omega)) using 1
      omega

/-- Every monomial in `sampleR m P Q ⟨a, ha⟩` has weighted degree `a` and positive indices. -/
theorem sampleR_homogeneous (m : ℕ) (P Q : Finset ℕ) {a : ℕ} (ha : a < m) :
    IsWeightedHomog a (sampleR m P Q ⟨a, ha⟩) := by
  unfold sampleR tMul; refine isWeightedHomog_sum _ _ fun j _ => ?_
  by_cases hj : j.val ≤ a
  · rw [dite_eq_left hj]
    convert isWeightedHomog_mul (sampleU_homogeneous m Q (a := a - j.val) (by omega))
      (tInvAux_sampleU_homogeneous m P j.isLt) using 1
    · omega
    · rfl
  · rw [dite_eq_right hj]; exact isWeightedHomog_zero a

private noncomputable def sampleRCoeff (m : ℕ) (P Q : Finset ℕ) (i : ℕ) : GridRing :=
  if hi : i < m then sampleR m P Q ⟨i, hi⟩ else 0

private lemma sampleRCoeff_of_lt {m : ℕ} (P Q : Finset ℕ) {i : ℕ} (hi : i < m) :
    sampleRCoeff m P Q i = sampleR m P Q ⟨i, hi⟩ := dite_eq_left hi

private lemma sampleRCoeff_homogeneous (m : ℕ) (P Q : Finset ℕ) (i : ℕ) :
    IsWeightedHomog i (sampleRCoeff m P Q i) := by
  unfold sampleRCoeff; split_ifs with hi
  · exact sampleR_homogeneous m P Q hi
  · exact isWeightedHomog_zero i

private noncomputable def sampleZ (P Q : Finset ℕ) (a i : ℕ) : GridRing :=
  if a ∈ Q then vSeries (fun l => MvPolynomial.X l) P i else uSeries (fun l => MvPolynomial.X l) P i

private lemma sampleZ_homogeneous (P Q : Finset ℕ) (a i : ℕ) :
    IsWeightedHomog i (sampleZ P Q a i) := by
  unfold sampleZ; split_ifs
  · exact vSeries_X_homogeneous P i
  · exact uSeries_X_homogeneous P i

private lemma sampleZ_eq_zero_of_eq {P Q : Finset ℕ} {a i : ℕ} (hi : 0 < i)
    (ha : (a ∈ P) ↔ (a ∈ Q)) (hiP : (i ∈ P) ↔ (a ∈ P)) : sampleZ P Q a i = 0 := by
  unfold sampleZ; by_cases haQ : a ∈ Q
  · rw [ite_eq_left haQ]; exact vSeries_of_mem _ hi (hiP.mpr (ha.mpr haQ))
  · rw [ite_eq_right haQ]; exact uSeries_of_notMem _ hi (fun h => haQ (ha.mp (hiP.mp h)))

private lemma vSeries_of_notMem {B : Type*} [CommRing B] (h : ℕ → B) {S : Finset ℕ} {i : ℕ}
    (hi : 0 < i) (hS : i ∉ S) :
    vSeries h S i = ∑ l ∈ Finset.Ioc 0 i, h l * uSeries h S (i - l) := by
  unfold vSeries; rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, ite_true, one_mul, uSeries_of_notMem h hi hS, add_zero,
    Nat.add_one_ne_zero, ite_false]
  exact (Finset.sum_bij (fun l _ => l - 1)
    (fun l hl => Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hl; omega))
    (fun _ h₁ _ h₂ heq => by have := Finset.mem_Ioc.mp h₁; have := Finset.mem_Ioc.mp h₂; omega)
    (fun k hk => ⟨k + 1, Finset.mem_Ioc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      by omega⟩)
    (fun l hl => by have := Finset.mem_Ioc.mp hl; rw [show l - 1 + 1 = l by omega])).symm

private lemma coeff_X_mul_uSeries_singleton {P : Finset ℕ} {b : ℕ} (hb : 0 < b) :
    (∑ l ∈ Finset.Ioc 0 b,
      (MvPolynomial.X l : GridRing) *
        uSeries (fun k => (MvPolynomial.X k : GridRing)) P (b - l)).coeff
        (monomialOfMultiset {b}) = (1 : ℚ) := by
  rw [MvPolynomial.coeff_sum, ← Finset.add_sum_erase _ _ (Finset.mem_Ioc.mpr ⟨hb, le_rfl⟩)]
  have hmain : ((MvPolynomial.X b : GridRing) *
      uSeries (fun k => (MvPolynomial.X k : GridRing)) P (b - b)).coeff
      (monomialOfMultiset {b}) = 1 := by
    rw [Nat.sub_self, uSeries_zero, mul_one, MvPolynomial.X, monomialOfMultiset,
      Multiset.toFinsupp_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  have hrest : ∑ l ∈ (Finset.Ioc 0 b).erase b,
      ((MvPolynomial.X l : GridRing) *
        uSeries (fun k => (MvPolynomial.X k : GridRing)) P (b - l)).coeff
        (monomialOfMultiset {b}) = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl_ne : l ≠ b := (Finset.mem_erase.mp hl).1
    by_contra hcoeff; rw [MvPolynomial.coeff_mul] at hcoeff
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hx' : x.1 + x.2 = monomialOfMultiset {b} :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx1 : x.1 ∈ (MvPolynomial.X l : GridRing).support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne)
    rw [MvPolynomial.X, MvPolynomial.support_monomial] at hx1
    have h1 : (1 : ℚ) ≠ 0 := one_ne_zero
    simp only [h1, ite_false, Finset.mem_singleton] at hx1
    have hl_in : l ∈ (monomialOfMultiset {b}).support := by
      rw [← hx', hx1]; refine Finsupp.mem_support_iff.mpr ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega
    rw [monomialOfMultiset_mem_support_iff, Multiset.mem_singleton] at hl_in; exact hl_ne hl_in
  rw [hmain, hrest, add_zero]

private lemma coeff_neg_sampleZ_self {P Q : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (h1 : (a ∈ P) ≠ (a ∈ Q)) :
    (-sampleZ P Q a a).coeff (monomialOfMultiset {a}) = (cutBit P a - cutBit Q a : ℚ) := by
  unfold sampleZ; by_cases haQ : a ∈ Q
  · have haP : a ∉ P := fun h => h1 (propext ⟨fun _ => haQ, fun _ => h⟩)
    rw [ite_eq_left haQ, vSeries_of_notMem _ ha haP, MvPolynomial.coeff_neg,
      coeff_X_mul_uSeries_singleton ha]; simp [cutBit, haP, haQ]
  · have haP : a ∈ P := by
      by_contra h; exact h1 (propext ⟨fun hp => absurd hp h, fun hq => absurd hq haQ⟩)
    rw [ite_eq_right haQ, uSeries_of_mem _ ha haP, neg_neg, coeff_X_mul_uSeries_singleton ha]
    simp [cutBit, haP, haQ]

private lemma coeff_sampleZ_step {P Q : Finset ℕ} {a b : ℕ} (hb : 0 < b)
    (h1 : ¬ ((a ∈ P) ≠ (a ∈ Q))) (hbP : (b ∈ P) ≠ (a ∈ P)) :
    (sampleZ P Q a b).coeff (monomialOfMultiset {b}) = ((2 * cutBit P a - 1 : ℤ) : ℚ) := by
  have ha_iff : a ∈ P ↔ a ∈ Q := by by_contra hne; exact h1 (fun heq => hne (Eq.to_iff heq))
  unfold sampleZ; by_cases haQ : a ∈ Q
  · have haP := ha_iff.mpr haQ
    have hbnotP : b ∉ P := fun h => hbP (propext ⟨fun _ => haP, fun _ => h⟩)
    rw [ite_eq_left haQ, vSeries_of_notMem _ hb hbnotP, coeff_X_mul_uSeries_singleton hb]
    simp [cutBit, haP]
  · have haP : a ∉ P := fun h => haQ (ha_iff.mp h)
    have hbinP : b ∈ P := by
      by_contra h; exact hbP (propext ⟨fun hb' => absurd hb' h, fun ha' => absurd ha' haP⟩)
    rw [ite_eq_right haQ, uSeries_of_mem _ hb hbinP, MvPolynomial.coeff_neg,
      coeff_X_mul_uSeries_singleton hb]; simp [cutBit, haP]

private lemma sampleR_recurrence {m : ℕ} (P Q : Finset ℕ) {a : ℕ} (ha0 : 0 < a) (ha : a < m) :
    sampleRCoeff m P Q a =
      -sampleZ P Q a a -
        ∑ i ∈ Finset.Ioo 0 a, sampleRCoeff m P Q i * sampleZ P Q a (a - i) := by
  have hm : 0 < m := by omega
  have hmul : tMul (sampleR m P Q) (fun j : Fin m => sampleZ P Q a j.val) ⟨a, ha⟩ = 0 := by
    by_cases haQ : a ∈ Q
    · have hv := congrFun (sampleR_mul_sampleV (m := m) P Q) ⟨a, ha⟩
      rw [sampleV_eq_vSeries, vSeries_of_mem _ ha0 haQ] at hv
      rw [← hv]; simp only [tMul]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [sampleV_eq_vSeries, sampleZ, haQ]
    · have hu := congrFun (sampleR_mul_sampleU (m := m) P Q) ⟨a, ha⟩
      change tMul (sampleR m P Q) (sampleU m P) ⟨a, ha⟩ =
        uSeries (fun l => MvPolynomial.X l) Q a at hu
      rw [uSeries_of_notMem _ ha0 haQ] at hu
      rw [← hu]; simp only [tMul]; refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [sampleU, sampleZ, haQ]
  have hZ0 : sampleZ P Q a 0 = 1 := by
    unfold sampleZ; split_ifs <;> simp [uSeries_zero, vSeries_zero]
  have hflt : tMul (sampleR m P Q) (fun j : Fin m => sampleZ P Q a j.val) ⟨a, ha⟩ =
      ∑ j ∈ Finset.Icc 0 a, sampleRCoeff m P Q (a - j) * sampleZ P Q a j := by
    simp only [tMul]
    rw [show (∑ j : Fin m, (if h : j.val ≤ a then
          sampleR m P Q ⟨a - j.val, by omega⟩ * sampleZ P Q a j.val else 0)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ a),
          sampleR m P Q ⟨a - j.val, by omega⟩ * sampleZ P Q a j.val by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val ≤ a
      · rw [dite_eq_left hj, ite_eq_left hj]
      · rw [dite_eq_right hj, ite_eq_right hj]]
    exact Finset.sum_bij (fun j _ => j.val)
      (fun j hj => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ heq => Fin.ext heq)
      (fun j hj => ⟨⟨j, by have := Finset.mem_Icc.mp hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hj).2⟩, rfl⟩)
      (fun j hj => by have := (Finset.mem_filter.mp hj).2
                      rw [sampleRCoeff_of_lt P Q (by omega : a - j.val < m)])
  have hrev : ∑ j ∈ Finset.Icc 0 a, sampleRCoeff m P Q (a - j) * sampleZ P Q a j =
      ∑ i ∈ Finset.Icc 0 a, sampleRCoeff m P Q i * sampleZ P Q a (a - i) :=
    Finset.sum_bij (fun j _ => a - j)
      (fun j hj => Finset.mem_Icc.mpr ⟨Nat.zero_le _, by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun _ h₁ _ h₂ heq => by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
      (fun i hi => ⟨a - i, Finset.mem_Icc.mpr
        ⟨Nat.zero_le _, by have := Finset.mem_Icc.mp hi; omega⟩,
        by have := Finset.mem_Icc.mp hi; omega⟩)
      (fun j hj => by have := Finset.mem_Icc.mp hj; rw [show a - (a - j) = j by omega])
  have h0mem : 0 ∈ (Finset.Icc 0 a).erase a :=
    Finset.mem_erase.mpr ⟨ha0.ne, Finset.mem_Icc.mpr ⟨le_rfl, ha0.le⟩⟩
  rw [hflt, hrev, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩),
    ← Finset.add_sum_erase _ _ h0mem, show ((Finset.Icc 0 a).erase a).erase 0 = Finset.Ioo 0 a by
      ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_Ioo]; omega,
    Nat.sub_zero, Nat.sub_self, sampleRCoeff_of_lt P Q hm, sampleR_zero P Q hm, hZ0, one_mul,
    mul_one] at hmul
  rw [add_eq_zero_iff_eq_neg.mp hmul, neg_add, ← sub_eq_add_neg]

/-! ### Hereditary component property and `lem:births` (`eq:birth-coefficient`) -/

private lemma hcp_birth_key (P Q : Finset ℕ) (u : ℕ) :
    ∀ a, 1 ≤ a → a ≤ u → ¬ birthReach (birthSet P Q u) u 0 a →
      (a ∈ P ↔ a ∈ Q) ∧ ∀ b, birthAdj (birthSet P Q u) u a b → (a ∈ P ↔ b ∈ P) := by
  induction u with
  | zero => intro a h1 h2; omega
  | succ tt ih =>
    set u := tt + 1 with hu; intro a h1 hau hna
    have hred : ∀ a, 1 ≤ a → a ≤ tt → ¬ birthReach (birthSet P Q tt) u 0 a →
        (a ∈ P ↔ a ∈ Q) ∧ ∀ b, b ≤ tt → birthAdj (birthSet P Q tt) u a b → (a ∈ P ↔ b ∈ P) :=
      fun a h1 hatt hna' =>
        let hna'' : ¬ birthReach (birthSet P Q tt) tt 0 a :=
          fun h => hna' (birthReach_mono (Finset.Subset.refl _) (by omega) h)
        ⟨(ih a h1 hatt hna'').1, fun b hb ⟨_, _, d, hd, hd'⟩ =>
          (ih a h1 hatt hna'').2 b ⟨hatt, hb, d, hd, hd'⟩⟩
    by_cases hr : birthReach (birthSet P Q tt) u 0 u
    · have hb : birthSet P Q u = birthSet P Q tt := by
        rw [hu, birthSet, ite_eq_right]; exact fun h => h.1 hr
      rw [hb] at hna ⊢; have hau' : a ≠ u := by rintro rfl; exact hna hr
      obtain ⟨h1', h2'⟩ := hred a h1 (by omega) hna
      refine ⟨h1', fun b hab => ?_⟩
      by_cases hbu : b = u
      · subst hbu
        exact absurd (birthReach_trans hr (birthReach_symm (Relation.ReflTransGen.single hab))) hna
      · exact h2' b (by have := hab.2.1; omega) hab
    · by_cases hbirth : u ∈ birthSet P Q u
      · have hc : ¬ birthReach (birthSet P Q tt) u 0 u ∧ ((u ∈ P) ≠ (u ∈ Q) ∨
            ∃ s ∈ birthSet P Q tt, s < u ∧ (u - s ∈ P) ≠ (u ∈ P)) := by
          rw [hu, birthSet] at hbirth; split_ifs at hbirth with hc'
          · exact hc'
          · have := birthSet_subset hbirth; omega
        have hb : birthSet P Q u = insert u (birthSet P Q tt) := by
          rw [hu, birthSet, ite_eq_left hc]
        have h0u : birthReach (birthSet P Q u) u 0 u := Relation.ReflTransGen.single
          ⟨by omega, le_rfl, u, by rw [hb]; exact Finset.mem_insert_self _ _, Or.inl (by omega)⟩
        have hau' : a ≠ u := by rintro rfl; exact hna h0u
        obtain ⟨h1', h2'⟩ := hred a h1 (by omega) fun h =>
          hna (birthReach_mono (by rw [hb]; exact Finset.subset_insert _ _) le_rfl h)
        refine ⟨h1', fun b hab => ?_⟩
        have hbu : b ≠ u := by
          rintro rfl
          exact hna (birthReach_trans h0u (birthReach_symm (Relation.ReflTransGen.single hab)))
        obtain ⟨_, hbt, d, hd, hd'⟩ := hab; rw [hb, Finset.mem_insert] at hd
        rcases hd with rfl | hd
        · omega
        · exact h2' b (by omega) ⟨by omega, by omega, d, hd, hd'⟩
      · have hb : birthSet P Q u = birthSet P Q tt := by
          rw [hu, birthSet, ite_eq_right]; intro hcond; apply hbirth
          rw [hu, birthSet, ite_eq_left hcond]; exact Finset.mem_insert_self _ _
        have hcond : (u ∈ P ↔ u ∈ Q) ∧
            ∀ s ∈ birthSet P Q tt, s < u → (u - s ∈ P ↔ u ∈ P) := by
          refine ⟨?_, fun s hs hslt => ?_⟩ <;> by_contra hne <;> apply hbirth
          · rw [hu, birthSet, ite_eq_left ⟨hr, Or.inl (fun h => hne (Eq.to_iff h))⟩]
            exact Finset.mem_insert_self _ _
          · rw [hu, birthSet, ite_eq_left ⟨hr, Or.inr ⟨s, hs, hslt, fun h => hne (Eq.to_iff h)⟩⟩]
            exact Finset.mem_insert_self _ _
        rw [hb] at hna ⊢
        have hedge : ∀ x, birthAdj (birthSet P Q tt) u u x → (u ∈ P ↔ x ∈ P) := by
          rintro x ⟨_, hx, d, hd, hxd⟩; have := birthSet_subset hd
          rw [show x = u - d by omega]; exact (hcond.2 d hd (by omega)).symm
        by_cases hau' : a = u
        · subst hau'; exact ⟨hcond.1, hedge⟩
        · obtain ⟨h1', h2'⟩ := hred a h1 (by omega) hna; refine ⟨h1', fun b hab => ?_⟩
          by_cases hbu : b = u
          · subst hbu; exact (hedge a (birthAdj_symm hab)).symm
          · exact h2' b (by have := hab.2.1; omega) hab

/-- Hereditary component property of `birthSet`: on every component of `ℋ_{tt}` missing `0`
(`tt ≤ t`), `P` and `Q` agree and are constant. -/
theorem hcp_births (P Q : Finset ℕ) (t : ℕ) :
    ∀ tt ≤ t, ∀ a b : ℕ, 1 ≤ a → a ≤ tt → b ≤ tt →
      ¬ birthReach (birthSet P Q t) tt 0 a → birthReach (birthSet P Q t) tt a b →
        (a ∈ P ↔ b ∈ P) ∧ (a ∈ P ↔ a ∈ Q) := by
  intro tt htt a b h1 hat hbt hn hab
  rw [birthReach_birthSet_restrict htt] at hn hab
  have key : ∀ c, birthReach (birthSet P Q tt) tt a c → (a ∈ P ↔ c ∈ P) := fun c hc => by
    induction hc with
    | refl => exact Iff.rfl
    | tail hac hcd ih =>
      rename_i c d
      have hnc : ¬ birthReach (birthSet P Q tt) tt 0 c := fun h =>
        hn (birthReach_trans h (birthReach_symm hac))
      have hc0 : 1 ≤ c := by
        by_contra h0; have : c = 0 := by omega
        subst this; exact hnc Relation.ReflTransGen.refl
      exact ih.trans ((hcp_birth_key P Q tt c hc0 hcd.1 hnc).2 d hcd)
  exact ⟨key b hab, (hcp_birth_key P Q tt a h1 hat hn).1⟩

/-- Specialization of `hcp_births` to stage `a` (`ℋ_a`). -/
theorem hcp_birthSet_at (P Q : Finset ℕ) {a a' b' : ℕ} (ha'0 : 0 < a') (ha' : a' ≤ a)
    (hb' : b' ≤ a) (h0 : ¬ birthReach (birthSet P Q a) a 0 a')
    (hab : birthReach (birthSet P Q a) a a' b') : (a' ∈ P ↔ b' ∈ P) ∧ (a' ∈ P ↔ a' ∈ Q) :=
  hcp_births P Q a a le_rfl a' b' ha'0 ha' hb' h0 hab

private lemma multiset_sum_le_of_le {N M : Multiset ℕ} (h : N ≤ M) : N.sum ≤ M.sum := by
  obtain ⟨C, rfl⟩ := Multiset.le_iff_exists_add.mp h; simp

private lemma multiset_le_of_le_add_singleton {M₁ M : Multiset ℕ} {x : ℕ}
    (hle : M₁ ≤ M + {x}) (hx : x ∉ M₁) : M₁ ≤ M := by
  rw [Multiset.le_iff_count] at hle ⊢; intro y; have hy := hle y
  rw [Multiset.count_add, Multiset.count_singleton] at hy
  by_cases hyx : y = x
  · subst hyx; have := Multiset.count_eq_zero.mpr hx; omega
  · simp only [hyx, ite_false, add_zero] at hy; exact hy

private lemma multiset_eq_of_le_of_sum_eq {N M : Multiset ℕ} (h : N ≤ M)
    (hpos : ∀ p ∈ M, 0 < p) (hsum : N.sum = M.sum) : N = M := by
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.mp h
  have hCsum : C.sum = 0 := by
    have := congrArg Multiset.sum hC; rw [Multiset.sum_add] at this; omega
  have hC0 : C = 0 := by
    cases C using Multiset.induction with
    | empty => rfl
    | cons c C' =>
      have := hpos c (by rw [hC]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
      simp at hCsum; omega
  rw [hC, hC0, add_zero]

/-- All subset sums of `birthExt P Q a` are connected to `0` in `ℋ_a`. -/
theorem birthExt_powerset_reach {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) :
    ∀ N ∈ (birthExt P Q a).powerset, birthReach (birthSet P Q a) a 0 N.sum := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro N hN
    have h0a : birthReach (birthSet P Q a) a 0 a := Relation.ReflTransGen.single
      ⟨Nat.zero_le _, le_rfl, a, isBirth_iff_mem_birthSet.mp hb, Or.inl (by omega)⟩
    by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthExt_case1 h1, show ({a} : Multiset ℕ).powerset = 0 ::ₘ {{a}} by
        rw [show ({a} : Multiset ℕ) = a ::ₘ 0 from rfl, Multiset.powerset_cons,
          Multiset.powerset_zero]; simp, Multiset.mem_cons, Multiset.mem_singleton] at hN
      rcases hN with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · simpa using h0a
    · obtain ⟨s, hs, hslt, _, _, hExt, _⟩ := exists_least_birth_witness hb h1
      have hsb := mem_birthSet_self hs
      rw [hExt, add_comm, Multiset.singleton_add, Multiset.powerset_cons, Multiset.mem_add] at hN
      rcases hN with hN | hN
      · exact birthReach_mono (birthSet_mono hslt.le) hslt.le (ih s hslt hsb N hN)
      · obtain ⟨N', hN', rfl⟩ := Multiset.mem_map.mp hN
        have hN'le := Multiset.mem_powerset.mp hN'
        obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.mp hN'le
        have hrefl := birthReach_reflect (birthReach_mono (birthSet_mono hslt.le) hslt.le
          (ih s hslt hsb C (Multiset.mem_powerset.mpr
            (by rw [hC]; exact Multiset.le_add_left _ _))))
        have hsum_s := birthExt_sum hsb; have := multiset_sum_le_of_le hN'le
        have hC_sum : C.sum = s - N'.sum := by
          have := congrArg Multiset.sum hC; rw [Multiset.sum_add, hsum_s] at this; omega
        rw [Nat.sub_zero, hC_sum, show a - (s - N'.sum) = a - s + N'.sum by omega] at hrefl
        rw [Multiset.sum_cons]; exact birthReach_trans h0a hrefl

/-- The subset sums of `birthExt P Q a` are distinct (`lem:births`). -/
theorem birthExt_sums_nodup {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) :
    ((birthExt P Q a).powerset.map Multiset.sum).Nodup := by
  classical
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthExt_case1 h1, show ({a} : Multiset ℕ).powerset = 0 ::ₘ {{a}} by
        rw [show ({a} : Multiset ℕ) = a ::ₘ 0 from rfl, Multiset.powerset_cons,
          Multiset.powerset_zero]; simp]
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_zero,
        Multiset.sum_singleton, Multiset.nodup_cons, Multiset.mem_singleton,
        Multiset.nodup_singleton, and_true]; exact hb.1.ne
    · obtain ⟨s, hs, hslt, _, _, hExt, _⟩ := exists_least_birth_witness hb h1
      have hsb := mem_birthSet_self hs; have ihs := ih s hslt hsb; have hsum_s := birthExt_sum hsb
      rw [hExt, add_comm, Multiset.singleton_add, Multiset.powerset_cons, Multiset.map_add,
        Multiset.map_map, show (Multiset.sum ∘ Multiset.cons (a - s)) =
          (fun x => (a - s) + x) ∘ Multiset.sum from by funext N; simp [Multiset.sum_cons],
        ← Multiset.map_map, Multiset.nodup_add]
      refine ⟨ihs, ihs.map (fun _ _ h => by omega), ?_⟩
      rw [Multiset.disjoint_left]; intro x hx hx'
      obtain ⟨N₁, hN₁, hx1⟩ := Multiset.mem_map.mp hx
      obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx'
      obtain ⟨N₂, hN₂, hy2⟩ := Multiset.mem_map.mp hy
      have hN₂' := Multiset.mem_powerset.mp hN₂
      have hmono : ∀ u v, birthReach (birthSet P Q s) s u v →
          birthReach (birthSet P Q (a - 1)) a u v := fun u v h =>
        birthReach_mono (birthSet_mono (by omega)) (by omega) h
      have h0x := hmono _ _ (birthExt_powerset_reach hsb N₁ hN₁); rw [hx1] at h0x
      obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.mp hN₂'
      have hCs : C.sum = s - N₂.sum := by
        have := congrArg Multiset.sum hC; rw [Multiset.sum_add, hsum_s] at this; omega
      have := multiset_sum_le_of_le hN₂'
      have hrefl := birthReach_reflect (hmono _ _ (birthExt_powerset_reach hsb C
        (Multiset.mem_powerset.mpr (by rw [hC]; exact Multiset.le_add_left _ _))))
      rw [Nat.sub_zero, hCs, show a - (s - N₂.sum) = (a - s) + N₂.sum by omega, hy2, hxy] at hrefl
      exact hb.2.1 (birthReach_trans h0x (birthReach_symm hrefl))

/-- `2 ^ #ℳ_a ≤ a + 1` at every birth `a` (`lem:births`). -/
theorem two_pow_birthExt_card_le {P Q : Finset ℕ} {a : ℕ} (hb : isBirth P Q a) :
    2 ^ (birthExt P Q a).card ≤ a + 1 := by
  classical
  have hnd := birthExt_sums_nodup hb; set A := (birthExt P Q a).powerset.map Multiset.sum
  have hle := Finset.card_le_card (show A.toFinset ⊆ Finset.range (a + 1) from fun x hx => by
    obtain ⟨N, hN, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
    have := multiset_sum_le_of_le (Multiset.mem_powerset.mp hN); rw [birthExt_sum hb] at this
    exact Finset.mem_range.mpr (by omega))
  rwa [Multiset.toFinset_card_of_nodup hnd, Finset.card_range, Multiset.card_map,
    Multiset.card_powerset] at hle

private lemma sampleZ_eq_zero_of_reach_and_const {P Q : Finset ℕ} {a i : ℕ}
    (hi0 : 0 < i) (hia : i < a) (hreach : ¬ birthReach (birthSet P Q (a - 1)) a 0 a)
    (h1 : (a ∈ P) ↔ (a ∈ Q)) (hir : birthReach (birthSet P Q i) i 0 i)
    (hconst : ∀ b ∈ birthSet P Q (a - 1), b ≤ i → ((a - b ∈ P) ↔ (a ∈ P))) :
    sampleZ P Q a (a - i) = 0 := by
  obtain ⟨b, hbB, hb0, hbi, hpos⟩ :=
    exists_pos_tail_of_birthReach (fun d hd => (birthSet_subset hd).1) hi0 hir
  have hb_mem : b ∈ birthSet P Q (a - 1) := birthSet_mono (by omega) hbB
  have hnb : ¬ birthReach (birthSet P Q (a - 1)) (a - 1) 0 (a - b) := fun h0b => hreach
    ((birthReach_mono (Finset.Subset.refl _) (Nat.sub_le a 1) h0b).tail
      ⟨by omega, le_rfl, b, hb_mem, Or.inl (by omega)⟩)
  exact sampleZ_eq_zero_of_eq (by omega) h1
    ((hcp_birthSet_at P Q (by omega) (by omega) (by omega) hnb
      (birthReachPos_reflect_shift (birthSet_mono (by omega)) hia hpos)).1.symm.trans
      (hconst b hb_mem hbi))

private lemma birthExt_split_sub_contra {P Q : Finset ℕ} {a s i : ℕ}
    (hb : isBirth P Q a) (hs : s ∈ birthSet P Q (a - 1)) (hslt : s < a)
    (hreach_i : birthReach (birthSet P Q i) i 0 i) (hi_le : i ≤ a - 1)
    {M₁ M₂ : Multiset ℕ} (hM_sum : M₁ + M₂ = birthExt P Q s + {a - s})
    (hM1_sum : M₁.sum = i) (has : a - s ∈ M₁) : False := by
  have hsb := mem_birthSet_self hs; obtain ⟨N, hN⟩ := Multiset.exists_cons_of_mem has
  have hN_le : N ≤ birthExt P Q s := by
    rw [← add_right_cancel (by rw [← hM_sum, hN, ← Multiset.singleton_add]; ac_rfl :
      (N + M₂) + {a - s} = birthExt P Q s + {a - s})]
    exact Multiset.le_add_right _ _
  obtain ⟨C, hC⟩ := Multiset.le_iff_exists_add.mp hN_le
  have := congrArg Multiset.sum hN; rw [Multiset.sum_cons] at this
  have hC_sum : C.sum = a - i := by
    have := congrArg Multiset.sum hC; rw [Multiset.sum_add, birthExt_sum hsb] at this
    have := multiset_sum_le_of_le hN_le; rw [birthExt_sum hsb] at this; omega
  have hrefl := birthReach_reflect (birthReach_mono (birthSet_mono (by omega)) (by omega)
    (birthExt_powerset_reach hsb C (Multiset.mem_powerset.mpr
      (by rw [hC]; exact Multiset.le_add_left _ _))) : birthReach (birthSet P Q (a - 1)) a 0 C.sum)
  rw [Nat.sub_zero, hC_sum, show a - (a - i) = i by omega] at hrefl
  exact hb.2.1 (birthReach_trans (birthReach_mono (birthSet_mono hi_le) (by omega) hreach_i)
    (birthReach_symm hrefl))

private lemma births_main_aux {m : ℕ} (P Q : Finset ℕ) (a : ℕ) (ha : a < m) :
    (0 < a → sampleRCoeff m P Q a ≠ 0 → birthReach (birthSet P Q a) a 0 a) ∧
    (isBirth P Q a →
      (sampleRCoeff m P Q a).coeff (monomialOfMultiset (birthExt P Q a)) =
        (-1 : ℚ) ^ ((birthExt P Q a).card - 1) * (birthSign P Q a : ℚ)) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    have hcon : 0 < a → sampleRCoeff m P Q a ≠ 0 → birthReach (birthSet P Q a) a 0 a := by
      intro ha0 hR
      by_cases hreach : birthReach (birthSet P Q (a - 1)) a 0 a
      · exact birthReach_mono (birthSet_mono (Nat.sub_le a 1)) le_rfl hreach
      · by_cases hb : isBirth P Q a
        · exact Relation.ReflTransGen.single
            ⟨Nat.zero_le _, le_rfl, a, isBirth_iff_mem_birthSet.mp hb, Or.inl (by omega)⟩
        · exfalso; apply hR
          have h1 : (a ∈ P) ↔ (a ∈ Q) := by
            by_contra hne; exact hb ⟨ha0, hreach, Or.inl (fun h => hne (Eq.to_iff h))⟩
          rw [sampleR_recurrence P Q ha0 ha, sampleZ_eq_zero_of_eq ha0 h1 Iff.rfl, neg_zero,
            zero_sub, neg_eq_zero]
          refine Finset.sum_eq_zero fun i hi => ?_; have hi' := Finset.mem_Ioo.mp hi
          by_cases hRi : sampleRCoeff m P Q i = 0
          · rw [hRi, zero_mul]
          · have hconst : ∀ b ∈ birthSet P Q (a - 1), b ≤ i → ((a - b ∈ P) ↔ (a ∈ P)) :=
              fun b hbB _ => by by_contra hne; exact hb ⟨ha0, hreach,
                Or.inr ⟨b, hbB, by omega, fun h => hne (Eq.to_iff h)⟩⟩
            rw [sampleZ_eq_zero_of_reach_and_const hi'.1 hi'.2 hreach h1
              ((ih i hi'.2 (by omega)).1 hi'.1 hRi) hconst, mul_zero]
    refine ⟨hcon, ?_⟩
    intro hb; have ha0 : 0 < a := hb.1
    by_cases h1 : (a ∈ P) ≠ (a ∈ Q)
    · rw [birthExt_case1 h1, birthSign_case1 h1]
      simp only [Multiset.card_singleton, Nat.sub_self, pow_zero, one_mul]
      rw [sampleR_recurrence P Q ha0 ha, MvPolynomial.coeff_sub, coeff_neg_sampleZ_self ha0 h1,
        MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_zero (fun i hi => by
        have hi' := Finset.mem_Ioo.mp hi; rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases hc1 : (sampleRCoeff m P Q i).coeff x.1 = 0
        · rw [hc1, zero_mul]
        · by_cases hc2 : (sampleZ P Q a (a - i)).coeff x.2 = 0
          · rw [hc2, mul_zero]
          · exfalso
            have hd1 :=
              (sampleRCoeff_homogeneous m P Q i x.1 (MvPolynomial.mem_support_iff.mpr hc1)).1
            have hd2 :=
              (sampleZ_homogeneous P Q a (a - i) x.2 (MvPolynomial.mem_support_iff.mpr hc2)).1
            have hs : (Finsupp.toMultiset x.1).card + (Finsupp.toMultiset x.2).card = 1 := by
              rw [← Multiset.card_add, ← toMultiset_add, hx', monomialOfMultiset,
                toMultiset_toFinsupp_eq, Multiset.card_singleton]
            have := Multiset.card_pos.mpr fun h0 => by
              rw [(toMultiset_eq_zero_iff x.1).mp h0] at hd1; simp at hd1; omega
            have := Multiset.card_pos.mpr fun h0 => by
              rw [(toMultiset_eq_zero_iff x.2).mp h0] at hd2; simp at hd2; omega
            omega), sub_zero]; push_cast; rfl
    · obtain ⟨s, hs, hslt, hsw, hleast, hExt, hSign⟩ := exists_least_birth_witness hb h1
      have hsb := mem_birthSet_self hs
      have h1iff : (a ∈ P) ↔ (a ∈ Q) := by by_contra hne; exact h1 (fun h => hne (Eq.to_iff h))
      rw [sampleR_recurrence P Q ha0 ha, sampleZ_eq_zero_of_eq ha0 h1iff Iff.rfl,
        neg_zero, zero_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_Ioo.mpr ⟨hsb.1, hslt⟩)]
      have hrest : ∑ i ∈ (Finset.Ioo 0 a).erase s,
          (sampleRCoeff m P Q i * sampleZ P Q a (a - i)).coeff
            (monomialOfMultiset (birthExt P Q a)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_ne := (Finset.mem_erase.mp hi).1
        have hi' := Finset.mem_Ioo.mp (Finset.mem_erase.mp hi).2
        rcases lt_or_gt_of_ne hi_ne with hilt | higt
        · by_cases hRi : sampleRCoeff m P Q i = 0
          · rw [hRi, zero_mul]; simp
          · have hir := (ih i hi'.2 (by omega)).1 hi'.1 hRi
            have hconst : ∀ b ∈ birthSet P Q (a - 1), b ≤ i → ((a - b ∈ P) ↔ (a ∈ P)) :=
              fun b hbB _ => by
                by_contra hne; have := hleast b hbB (by omega) (fun h => hne (Eq.to_iff h)); omega
            rw [sampleZ_eq_zero_of_reach_and_const hi'.1 hi'.2 hb.2.1 h1iff hir hconst, mul_zero]
            simp
        · rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx => ?_
          have hx' : x.1 + x.2 = monomialOfMultiset (birthExt P Q a) :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          by_cases hc1 : (sampleRCoeff m P Q i).coeff x.1 = 0
          · rw [hc1, zero_mul]
          · by_cases hc2 : (sampleZ P Q a (a - i)).coeff x.2 = 0
            · rw [hc2, mul_zero]
            · exfalso
              have hdeg1 := (sampleRCoeff_homogeneous m P Q i x.1
                (MvPolynomial.mem_support_iff.mpr hc1)).1
              have hir := (ih i hi'.2 (by omega)).1 hi'.1 (fun h => by rw [h] at hc1; simp at hc1)
              set M₁ := Finsupp.toMultiset x.1; set M₂ := Finsupp.toMultiset x.2
              have hM_sum : M₁ + M₂ = birthExt P Q s + {a - s} := by
                have := congrArg Finsupp.toMultiset hx'
                rwa [toMultiset_add, monomialOfMultiset, toMultiset_toFinsupp_eq, hExt] at this
              by_cases has : a - s ∈ M₁
              · exact birthExt_split_sub_contra hb hs hslt hir (by omega) hM_sum
                  (by rw [weightedDeg_toMultiset, hdeg1]) has
              · have := multiset_sum_le_of_le (multiset_le_of_le_add_singleton
                  (by rw [← hM_sum]; exact Multiset.le_add_right _ _) has)
                have hM1_sum : M₁.sum = i := by rw [weightedDeg_toMultiset, hdeg1]
                rw [birthExt_sum hsb, hM1_sum] at this; omega
      rw [hrest, add_zero, MvPolynomial.coeff_mul]
      have hsingle : (monomialOfMultiset (birthExt P Q s), monomialOfMultiset {a - s}) ∈
          Finset.HasAntidiagonal.antidiagonal (monomialOfMultiset (birthExt P Q a)) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal, monomialOfMultiset, monomialOfMultiset,
          monomialOfMultiset, ← map_add, hExt]
      rw [← Finset.add_sum_erase _ _ hsingle]
      have hdiag_rest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal
            (monomialOfMultiset (birthExt P Q a))).erase
            (monomialOfMultiset (birthExt P Q s), monomialOfMultiset {a - s}),
          (sampleRCoeff m P Q s).coeff x.1 * (sampleZ P Q a (a - s)).coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx_ne := (Finset.mem_erase.mp hx).1
        have hx' : x.1 + x.2 = monomialOfMultiset (birthExt P Q a) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        by_cases hc1 : (sampleRCoeff m P Q s).coeff x.1 = 0
        · rw [hc1, zero_mul]
        · by_cases hc2 : (sampleZ P Q a (a - s)).coeff x.2 = 0
          · rw [hc2, mul_zero]
          · exfalso
            have hdeg1 := (sampleRCoeff_homogeneous m P Q s x.1
              (MvPolynomial.mem_support_iff.mpr hc1)).1
            have hdeg2 := (sampleZ_homogeneous P Q a (a - s) x.2
              (MvPolynomial.mem_support_iff.mpr hc2)).1
            set M₁ := Finsupp.toMultiset x.1; set M₂ := Finsupp.toMultiset x.2
            have hM_sum : M₁ + M₂ = birthExt P Q s + {a - s} := by
              have := congrArg Finsupp.toMultiset hx'
              rwa [toMultiset_add, monomialOfMultiset, toMultiset_toFinsupp_eq, hExt] at this
            by_cases has : a - s ∈ M₁
            · exact birthExt_split_sub_contra hb hs hslt
                ((ih s hslt (by omega)).1 hsb.1 (fun h => by rw [h] at hc1; simp at hc1))
                (by omega) hM_sum (by rw [weightedDeg_toMultiset, hdeg1]) has
            · have hM1_eq : M₁ = birthExt P Q s :=
                multiset_eq_of_le_of_sum_eq (multiset_le_of_le_add_singleton
                    (by rw [← hM_sum]; exact Multiset.le_add_right _ _) has)
                  (birthExt_pos hsb) (by rw [weightedDeg_toMultiset, hdeg1, birthExt_sum hsb])
              have hM2_eq : M₂ = {a - s} := add_left_cancel
                (by rw [← hM_sum, hM1_eq] : birthExt P Q s + M₂ = birthExt P Q s + {a - s})
              refine hx_ne (Prod.ext ?_ ?_)
              · rw [← toFinsupp_toMultiset_eq x.1]; exact congrArg Multiset.toFinsupp hM1_eq
              · rw [← toFinsupp_toMultiset_eq x.2]; exact congrArg Multiset.toFinsupp hM2_eq
      rw [hdiag_rest, add_zero, (ih s hslt (by omega)).2 hsb,
        coeff_sampleZ_step (by omega : 0 < a - s) h1 hsw, hSign, hExt]
      have hcard_s := birthExt_card_pos hsb
      rw [show (birthExt P Q s + {a - s}).card - 1 = (birthExt P Q s).card by
        simp [Multiset.card_add]]
      have hpow : (-1 : ℚ) ^ (birthExt P Q s).card =
          -((-1 : ℚ) ^ ((birthExt P Q s).card - 1)) := by
        conv_lhs => rw [show (birthExt P Q s).card = ((birthExt P Q s).card - 1) + 1 by omega,
          pow_succ]
        ring
      rw [hpow]; push_cast; ring

/-- Every supported displacement `0 < a < m` is connected to `0` in `ℋ_a` (`lem:births`). -/
theorem sampleR_ne_zero_reach {m : ℕ} (P Q : Finset ℕ) {a : ℕ} (ha0 : 0 < a) (ha : a < m)
    (hR : sampleR m P Q ⟨a, ha⟩ ≠ 0) : birthReach (birthSet P Q a) a 0 a := by
  have h := (births_main_aux P Q a ha).1 ha0; rw [sampleRCoeff_of_lt P Q ha] at h; exact h hR

/-- `eq:birth-coefficient`: `[x_{ℳ_a}] R_a = (-1) ^ (#ℳ_a - 1) ε_a` at every birth `a < m`. -/
theorem birth_coeff_sampleR {m : ℕ} (P Q : Finset ℕ) {a : ℕ} (ha : a < m)
    (hb : isBirth P Q a) :
    (sampleR m P Q ⟨a, ha⟩).coeff (monomialOfMultiset (birthExt P Q a)) =
      (-1 : ℚ) ^ ((birthExt P Q a).card - 1) * (birthSign P Q a : ℚ) := by
  have h := (births_main_aux P Q a ha).2 hb; rwa [sampleRCoeff_of_lt P Q ha] at h

/-- Every birth `a < m` is supported (`R_a ≠ 0`). -/
theorem birth_supported {m : ℕ} (P Q : Finset ℕ) {a : ℕ} (ha : a < m) (hb : isBirth P Q a) :
    sampleR m P Q ⟨a, ha⟩ ≠ 0 := by
  intro h0; have hc := birth_coeff_sampleR P Q ha hb
  have h0c : (0 : GridRing).coeff (monomialOfMultiset (birthExt P Q a)) = 0 := by simp
  rw [h0, h0c] at hc
  have hsign := abs_birthSign hb
  exact (mul_ne_zero (pow_ne_zero ((birthExt P Q a).card - 1) (by norm_num))
    (by exact_mod_cast (fun h => by rw [h, abs_zero] at hsign; norm_num at hsign :
      birthSign P Q a ≠ 0))) hc.symm

/-- Packaged form of `lem:births` and `eq:birth-coefficient`. -/
theorem lem_births {m : ℕ} (P Q : Finset ℕ) {a : ℕ} (ha : a < m) :
    (0 < a → sampleR m P Q ⟨a, ha⟩ ≠ 0 → birthReach (birthSet P Q a) a 0 a) ∧
    (isBirth P Q a →
      (∀ N ∈ (birthExt P Q a).powerset, birthReach (birthSet P Q a) a 0 N.sum) ∧
      ((birthExt P Q a).powerset.map Multiset.sum).Nodup ∧
      2 ^ (birthExt P Q a).card ≤ a + 1 ∧
      (sampleR m P Q ⟨a, ha⟩).coeff (monomialOfMultiset (birthExt P Q a)) =
        (-1 : ℚ) ^ ((birthExt P Q a).card - 1) * (birthSign P Q a : ℚ) ∧
      sampleR m P Q ⟨a, ha⟩ ≠ 0) :=
  ⟨fun ha0 hR => sampleR_ne_zero_reach P Q ha0 ha hR,
   fun hb => ⟨birthExt_powerset_reach hb, birthExt_sums_nodup hb, two_pow_birthExt_card_le hb,
     birth_coeff_sampleR P Q ha hb, birth_supported P Q ha hb⟩⟩

/-! ### Discrepancy and part-count bounds (`eq:certificate`, `thm:certificate`) -/

/-- Multiplicity factorial `μ_B = ∏_{x ∈ B} (count_B x)!`. -/
def multFactorial (B : Multiset ℕ) : ℕ := ∏ x ∈ B.toFinset, Nat.factorial (B.count x)

lemma multFactorial_pos (B : Multiset ℕ) : 0 < multFactorial B :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- Part-count bound from `2 ^ #ℳ_k ≤ k + 1 ≤ m - 1` (`thm:certificate`, `cor:basis`). -/
theorem birthExt_card_bound {M : Multiset ℕ} {k m : ℕ} (hm : 3 ≤ m) (hk : k ≤ m - 2)
    (hpow : 2 ^ M.card ≤ k + 1) : 3 + M.card ≤ 3 + Nat.log 2 (m - 1) := by
  have h1 : 2 ^ M.card ≤ m - 1 := le_trans hpow (by omega)
  have h2 := Nat.lt_pow_succ_log_self one_lt_two (m - 1)
  have : M.card < Nat.log 2 (m - 1) + 1 := by
    by_contra hle; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
      (by omega : Nat.log 2 (m - 1) + 1 ≤ M.card); omega
  omega

/-- The certificate multiset `B_{r,k,j} ⊔ d ℳ_k` has at most `3 + ⌊log₂(m - 1)⌋` parts. -/
theorem certificate_card_parts {N d u v r k j m : ℕ} {P Q : Finset ℕ}
    (hm : 3 ≤ m) (hk : k ≤ m - 2) (hb : isBirth P Q k) :
    (Bfamily N d u v r k j + (birthExt P Q k).map (d * ·)).card ≤ 3 + Nat.log 2 (m - 1) := by
  rw [Multiset.card_add, Multiset.card_map, show (Bfamily N d u v r k j).card = 3 by simp [Bfamily]]
  exact birthExt_card_bound hm hk (two_pow_birthExt_card_le hb)

lemma abs_colDelta_le_one (d : ℕ) (S : Finset ℕ) (i j k : ℕ) : |colDelta d S i j k| ≤ 1 := by
  unfold colDelta colBit; rcases cutBit_eq_zero_or_one S (i + d * (j + k)) with h1 | h1 <;>
    rcases cutBit_eq_zero_or_one S (i + d * j) with h2 | h2 <;> simp [h1, h2]

theorem abs_selector_le_two_of_cases {d : ℕ} {γ : ZMod d → ℤ} {F : Finset ℕ} {u r k j : ℕ}
    (hcase : γ (u : ZMod d) = 0 ∨ (|γ (u : ZMod d)| = 1 ∧ colDelta d F u 0 k = 0)) :
    |selector d γ F u r k j| ≤ 2 := by
  unfold selector; have := abs_colDelta_le_one d F r j k; have := abs_colDelta_le_one d F u 0 k
  rcases hcase with hu0 | ⟨hu1, hdel0⟩
  · rw [hu0, abs_zero, add_zero, one_mul]
    linarith [abs_sub (colDelta d F r j k) (colDelta d F u 0 k)]
  · rw [hu1, hdel0, sub_zero]; norm_num [abs_mul]; linarith

theorem abs_selector_le_two {N d m p u v r k j : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r)
    (hk : k < m) : |selector d γ F u r k j| ≤ 2 := by
  refine abs_selector_le_two_of_cases ?_
  rcases hchoice.2.2.2.2.2 with hu0 | huv
  · exact Or.inl hu0
  · have hγv : γ (v : ZMod d) = -1 ∨ γ (v : ZMod d) = 1 := by
      rcases hprof.γ_vals (v : ZMod d) with h | h | h
      · exact Or.inl h
      · exact absurd h hchoice.2.2.2.2.1
      · exact Or.inr h
    have hud : u < d := by
      have := hchoice.2.1; have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
    have hact0 := hprof.active_colBit hchoice.1 hud (by omega : 0 < m)
    have hactk := hprof.active_colBit hchoice.1 hud hk
    refine Or.inr ⟨by rw [huv]; rcases hγv with h | h <;> simp [h], ?_⟩
    unfold colDelta; rw [zero_add, huv] at *; rcases hγv with h | h
    · rw [hactk.2 h, hact0.2 h, sub_self]
    · rw [hactk.1 h, hact0.1 h, sub_self]

/-- Any nonzero integer discrepancy satisfying `μ_B * ΔI = γ_v * ε * Λ` with `μ_B ≥ 1`,
`|γ_v| = 1`, `|ε| = 1`, and `|Λ| ≤ 2` satisfies `|ΔI| ∈ {1, 2}` (`eq:certificate`,
`thm:certificate`). -/
theorem discrepancy_abs_one_or_two {μB ΔI γv ε Λ : ℤ} (hμ : 1 ≤ μB) (hγ : |γv| = 1)
    (hε : |ε| = 1) (hΛ0 : Λ ≠ 0) (hΛ2 : |Λ| ≤ 2) (heq : μB * ΔI = γv * ε * Λ) :
    |ΔI| = 1 ∨ |ΔI| = 2 := by
  have habs : μB * |ΔI| = |Λ| := by
    rw [← abs_of_nonneg (by omega : 0 ≤ μB), ← abs_mul, heq, abs_mul, abs_mul, hγ, hε,
      one_mul, one_mul]
  have h1 := Int.one_le_abs hΛ0; have := abs_nonneg ΔI
  rcases le_or_gt |ΔI| 2 with h2 | h3
  · have : |ΔI| ≠ 0 := fun h => by rw [h, mul_zero] at habs; omega
    omega
  · exfalso; have : 3 ≤ μB * |ΔI| := by nlinarith
    omega

/-- Derives `eq:certificate` from `eq:grid-count`, `prop:diagonal`, and `eq:birth-coefficient`. -/
theorem certificate_discrepancy_eq {m k : ℕ} (hk : k < m) {P Q : Finset ℕ} (hb : isBirth P Q k)
    {J_entry : GridRing} {γv μB ΔI Λ : ℤ} (hγ : |γv| = 1)
    (hgrid : J_entry.coeff (monomialOfMultiset (birthExt P Q k)) =
      (γv : ℚ) * (-1 : ℚ) ^ ((birthExt P Q k).card + 2) * (μB : ℚ) * (ΔI : ℚ))
    (hdiag : J_entry = -sampleR m P Q ⟨k, hk⟩ * MvPolynomial.C (Λ : ℚ)) :
    μB * ΔI = γv * birthSign P Q k * Λ := by
  have hdiag_coeff : J_entry.coeff (monomialOfMultiset (birthExt P Q k)) =
      -((sampleR m P Q ⟨k, hk⟩).coeff (monomialOfMultiset (birthExt P Q k)) * (Λ : ℚ)) := by
    rw [hdiag, neg_mul, MvPolynomial.coeff_neg, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  rw [birth_coeff_sampleR P Q hk hb, hgrid] at hdiag_coeff
  have hcard := birthExt_card_pos hb
  set p := (-1 : ℚ) ^ ((birthExt P Q k).card - 1)
  have hp : p ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (-1 : ℚ) ^ ((birthExt P Q k).card + 2) = -p by
    rw [show (birthExt P Q k).card + 2 = ((birthExt P Q k).card - 1) + 3 by omega, pow_add]; ring]
    at hdiag_coeff
  have hcancel : (γv : ℚ) * (μB : ℚ) * (ΔI : ℚ) = (birthSign P Q k : ℚ) * (Λ : ℚ) :=
    mul_left_cancel₀ hp (by
      calc p * ((γv : ℚ) * (μB : ℚ) * (ΔI : ℚ))
          = -((γv : ℚ) * (-p) * (μB : ℚ) * (ΔI : ℚ)) := by ring
        _ = -(-(p * (birthSign P Q k : ℚ) * (Λ : ℚ))) := by rw [hdiag_coeff]
        _ = p * ((birthSign P Q k : ℚ) * (Λ : ℚ)) := by ring)
  have hcancel_int : γv * μB * ΔI = birthSign P Q k * Λ := by exact_mod_cast hcancel
  have hγsq : γv * γv = 1 := by
    rcases le_or_gt 0 γv with h | h
    · rw [abs_of_nonneg h] at hγ; rw [hγ]; norm_num
    · rw [abs_of_neg h] at hγ; rw [show γv = -1 by omega]; norm_num
  calc μB * ΔI = (γv * γv) * (μB * ΔI) := by rw [hγsq, one_mul]
    _ = γv * (γv * μB * ΔI) := by ring
    _ = γv * birthSign P Q k * Λ := by rw [hcancel_int]; ring

/-- Combined discrepancy and part-count bounds of `thm:certificate` and `eq:certificate`. -/
theorem certificate_discrepancy_bounds {N d m p u v r k j : ℕ} {F G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r)
    (hk : k ≤ m - 2) (hb : isBirth (sampleCuts d m F) (sampleCuts d m G') k)
    {J_entry : GridRing} {μB ΔI : ℤ} (hμ : 1 ≤ μB) (hΛ0 : selector d γ F u r k j ≠ 0)
    (hgrid : J_entry.coeff
        (monomialOfMultiset (birthExt (sampleCuts d m F) (sampleCuts d m G') k)) =
      (γ (v : ZMod d) : ℚ) *
        (-1 : ℚ) ^ ((birthExt (sampleCuts d m F) (sampleCuts d m G') k).card + 2) *
        (μB : ℚ) * (ΔI : ℚ))
    (hdiag : J_entry = -sampleR m (sampleCuts d m F) (sampleCuts d m G')
        ⟨k, by have := hprof.three_m; omega⟩ *
      MvPolynomial.C (selector d γ F u r k j : ℚ)) :
    (Bfamily N d u v r k j +
      (birthExt (sampleCuts d m F) (sampleCuts d m G') k).map (d * ·)).card ≤
        3 + Nat.log 2 (m - 1) ∧
    μB * ΔI = γ (v : ZMod d) * birthSign (sampleCuts d m F) (sampleCuts d m G') k *
      selector d γ F u r k j ∧
    (|ΔI| = 1 ∨ |ΔI| = 2) := by
  have hm := hprof.three_m; have hkm : k < m := by omega
  have hγv : |γ (v : ZMod d)| = 1 := by
    rcases hprof.γ_vals (v : ZMod d) with h | h | h
    · simp [h]
    · exact absurd h hchoice.2.2.2.2.1
    · simp [h]
  have heq := certificate_discrepancy_eq hkm hb hγv hgrid hdiag
  exact ⟨certificate_card_parts hm hk hb, heq,
    discrepancy_abs_one_or_two hμ hγv (abs_birthSign hb) hΛ0
      (abs_selector_le_two hprof hchoice hkm) heq⟩

end SkewRibbonTensor
