/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ExchangeW
import SkewRibbonCuts.Prefix

/-!
# Weighted prefixes and the weighted marked-block formula

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:transport` (the labels of the gap
occurrences).

A gap of length `g` starting at `s` has the weight `wt g s` in a commutative semiring `R`.  The
gaps of a coarsening `T` of weight `n` are the pairs `(b, e)` of consecutive elements of
`T ∪ {0, n}` (`cons`), with the weight `wt (e - b) b`; their product is `wprod`.  A prefix on a
word `P` of weight `a` is a subset `U` of the cuts of `P` below `a`; its weight is the product over
the consecutive pairs of `U ∪ {0, a}` (`pfxSum`, which is the last-stop generating function
`gfw` of `ExchangeW`).  A coarsening with a marked gap of length `n - t` starting at `a` is a pair
of prefixes, the second on the reversed word; the weights of its right part are taken at the
absolute starts, so the weight of a part of length `g` at the offset `s` of the right arm is
`wt g (n - g - s)` (`markedW_eq`).
-/

namespace SkewRibbonCuts
namespace Marked

open SkewRibbonCoarsenings Finset

variable {R : Type*} [CommSemiring R]

open Classical in
/-- The pairs `(b, e)` of consecutive elements of `E`. -/
noncomputable def cons (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  (E ×ˢ E).filter fun p => p.1 < p.2 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2)

lemma mem_cons {E : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ cons E ↔ p.1 ∈ E ∧ p.2 ∈ E ∧ p.1 < p.2 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2) := by
  classical
  unfold cons
  rw [mem_filter, mem_product]
  tauto

/-- The product of the weights `wt (e - b) b` over the consecutive pairs `(b, e)` of `E`. -/
noncomputable def wprod (wt : ℕ → ℕ → R) (E : Finset ℕ) : R :=
  ∏ p ∈ cons E, wt (p.2 - p.1) p.1

lemma cons_insert_max {E : Finset ℕ} {m a : ℕ} (hm : m ∈ E) (hmax : ∀ y ∈ E, y ≤ m) (hma : m < a) :
    cons (insert a E) = insert (m, a) (cons E) := by
  ext ⟨b, e⟩
  simp only [mem_cons, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨hb, he, hbe, hno⟩
    rcases he with rfl | he
    · rcases hb with rfl | hb
      · omega
      · have := hmax b hb
        left
        refine ⟨?_, rfl⟩
        by_contra hne
        exact hno m (Or.inr hm) ⟨by omega, by omega⟩
    · right
      rcases hb with rfl | hb
      · have := hmax e he; omega
      · exact ⟨hb, he, hbe, fun y hy => hno y (Or.inr hy)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hb, he, hbe, hno⟩)
    · refine ⟨Or.inr hm, Or.inl rfl, hma, ?_⟩
      intro y hy
      rcases hy with rfl | hy
      · omega
      · have := hmax y hy; omega
    · refine ⟨Or.inr hb, Or.inr he, hbe, ?_⟩
      intro y hy
      rcases hy with rfl | hy
      · have := hmax e he; omega
      · exact hno y hy

lemma notMem_cons_insert {E : Finset ℕ} {m a : ℕ} (hma : m < a) (hmax : ∀ y ∈ E, y ≤ m) :
    (m, a) ∉ cons E := by
  intro h
  have := (mem_cons.1 h).2.1
  have := hmax _ this
  omega

lemma wprod_insert_max (wt : ℕ → ℕ → R) {E : Finset ℕ} {m a : ℕ} (hm : m ∈ E)
    (hmax : ∀ y ∈ E, y ≤ m) (hma : m < a) :
    wprod wt (insert a E) = wprod wt E * wt (a - m) m := by
  unfold wprod
  rw [cons_insert_max hm hmax hma, Finset.prod_insert (notMem_cons_insert hma hmax)]
  simp [mul_comm]

lemma cons_union {E₁ E₂ : Finset ℕ} {a e : ℕ} (hae : a < e) (ha : a ∈ E₁) (he : e ∈ E₂)
    (h₁ : ∀ y ∈ E₁, y ≤ a) (h₂ : ∀ y ∈ E₂, e ≤ y) :
    cons (E₁ ∪ E₂) = insert (a, e) (cons E₁ ∪ cons E₂) := by
  ext ⟨b, c⟩
  simp only [mem_cons, mem_union, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨hb, hc, hbc, hno⟩
    rcases hb with hb | hb
    · have hba := h₁ b hb
      rcases hc with hc | hc
      · right; left
        exact ⟨hb, hc, hbc, fun y hy => hno y (Or.inl hy)⟩
      · left
        have hce := h₂ c hc
        refine ⟨?_, ?_⟩
        · by_contra hne
          exact hno a (Or.inl ha) ⟨by omega, by omega⟩
        · by_contra hne
          have hba' : b = a := by
            by_contra hne'
            exact hno a (Or.inl ha) ⟨by omega, by omega⟩
          subst hba'
          exact hno e (Or.inr he) ⟨by omega, by omega⟩
    · have hbe := h₂ b hb
      rcases hc with hc | hc
      · have := h₁ c hc; omega
      · right; right
        exact ⟨hb, hc, hbc, fun y hy => hno y (Or.inr hy)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hb, hc, hbc, hno⟩ | ⟨hb, hc, hbc, hno⟩)
    · refine ⟨Or.inl ha, Or.inr he, hae, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · have := h₁ y hy; omega
      · have := h₂ y hy; omega
    · refine ⟨Or.inl hb, Or.inl hc, hbc, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · exact hno y hy
      · have := h₂ y hy; have := h₁ c hc; omega
    · refine ⟨Or.inr hb, Or.inr hc, hbc, ?_⟩
      intro y hy
      rcases hy with hy | hy
      · have := h₁ y hy; have := h₂ b hb; omega
      · exact hno y hy

lemma wprod_union (wt : ℕ → ℕ → R) {E₁ E₂ : Finset ℕ} {a e : ℕ} (hae : a < e) (ha : a ∈ E₁)
    (he : e ∈ E₂) (h₁ : ∀ y ∈ E₁, y ≤ a) (h₂ : ∀ y ∈ E₂, e ≤ y) :
    wprod wt (E₁ ∪ E₂) = wprod wt E₁ * wprod wt E₂ * wt (e - a) a := by
  unfold wprod
  have hd : Disjoint (cons E₁) (cons E₂) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have := (mem_cons.1 hp).2.2.1
    have := h₁ _ (mem_cons.1 hp).2.1
    have := h₂ _ (mem_cons.1 hq).1
    omega
  have hn : (a, e) ∉ cons E₁ ∪ cons E₂ := by
    intro h
    rcases mem_union.1 h with h | h
    · have := h₁ _ (mem_cons.1 h).2.1; simp at this; omega
    · have := h₂ _ (mem_cons.1 h).1; simp at this; omega
  rw [cons_union hae ha he h₁ h₂, Finset.prod_insert hn, Finset.prod_union hd]
  simp [mul_comm]

lemma wprod_reflect (wt : ℕ → ℕ → R) {E : Finset ℕ} {n : ℕ} (hE : ∀ y ∈ E, y ≤ n) :
    wprod wt (E.image (n - ·)) = wprod (fun g s => wt g (n - g - s)) E := by
  unfold wprod
  have hE' : ∀ y ∈ E.image (n - ·), y ≤ n := fun y hy => ((mem_image_reflect hE y).1 hy).1
  refine Finset.prod_nbij' (fun p => (n - p.2, n - p.1)) (fun p => (n - p.2, n - p.1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_cons.1 hp
    have hp1 := hE' _ h1
    have hp2 := hE' _ h2
    rw [mem_image_reflect hE] at h1 h2
    refine mem_cons.2 ⟨?_, ?_, ?_, ?_⟩
    · exact h2.2
    · exact h1.2
    · simp only; omega
    · intro y hy ⟨hy1, hy2⟩
      exact h4 (n - y) ((mem_image_reflect hE _).2 ⟨by have := hE y hy; omega,
        by rwa [show n - (n - y) = y by have := hE y hy; omega]⟩) ⟨by simp only at hy2 ⊢; omega,
        by simp only at hy1 ⊢; omega⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_cons.1 hp
    have hp1 := hE _ h1
    have hp2 := hE _ h2
    refine mem_cons.2 ⟨?_, ?_, ?_, ?_⟩
    · exact (mem_image_reflect hE _).2 ⟨by omega, by rwa [show n - (n - p.2) = p.2 by omega]⟩
    · exact (mem_image_reflect hE _).2 ⟨by omega, by rwa [show n - (n - p.1) = p.1 by omega]⟩
    · simp only; omega
    · intro y hy ⟨hy1, hy2⟩
      have hyn := hE' y hy
      rw [mem_image_reflect hE] at hy
      exact h4 (n - y) hy.2 ⟨by simp only at hy2; omega, by simp only at hy1; omega⟩
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_cons.1 hp
    have hp1 := hE' _ h1
    have hp2 := hE' _ h2
    ext <;> simp <;> omega
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_cons.1 hp
    have hp1 := hE _ h1
    have hp2 := hE _ h2
    ext <;> simp <;> omega
  · intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := mem_cons.1 hp
    have hp1 := hE' _ h1
    have hp2 := hE' _ h2
    simp only
    congr 1 <;> omega

/-! ### Prefixes as subsets -/

lemma cons_singleton_zero : cons ({0} : Finset ℕ) = ∅ := by
  ext ⟨b, e⟩
  simp only [mem_cons, mem_singleton, Finset.notMem_empty, iff_false]
  intro h
  omega

lemma wprod_zero (wt : ℕ → ℕ → R) : wprod wt ({0} : Finset ℕ) = 1 := by
  simp [wprod, cons_singleton_zero]

lemma wprod_pair (wt : ℕ → ℕ → R) {a : ℕ} (ha : 0 < a) :
    wprod wt (insert 0 (insert a (∅ : Finset ℕ))) = wt a 0 := by
  have : insert 0 (insert a (∅ : Finset ℕ)) = insert a {0} := Finset.insert_comm _ _ _
  rw [this, wprod_insert_max wt (mem_singleton_self 0) (by simp) ha, wprod_zero]
  simp

/-- Removing the last stop of a prefix: the sum over the subsets of `S` of the weights. -/
lemma sum_powerset_wprod (wt : ℕ → ℕ → R) {a : ℕ} (ha : 0 < a) :
    ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x ∧ x < a) →
      ∑ U ∈ S.powerset, wprod wt (insert 0 (insert a U)) =
        wt a 0 + ∑ x ∈ S, wt (a - x) x *
          ∑ U ∈ (S.filter (· < x)).powerset, wprod wt (insert 0 (insert x U)) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro _; simpa using wprod_pair wt ha
  | insert m s hm ih =>
    intro hS
    have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
    have hma : m < a := (hS m (mem_insert_self m s)).2
    have hm0 : 0 < m := (hS m (mem_insert_self m s)).1
    have hs : ∀ x ∈ s, 0 < x ∧ x < a := fun x hx => hS x (mem_insert_of_mem hx)
    rw [Finset.sum_powerset_insert hms, ih hs, Finset.sum_insert hms]
    have h1 : (insert m s).filter (· < m) = s := by
      ext z; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · omega
        · exact h
      · intro h; exact ⟨Or.inr h, hm z h⟩
    have h2 : ∀ x ∈ s, (insert m s).filter (· < x) = s.filter (· < x) := by
      intro x hx; ext z; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · have := hm x hx; omega
        · exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
    have h3 : ∑ U ∈ s.powerset, wprod wt (insert 0 (insert a (insert m U))) =
        wt (a - m) m * ∑ U ∈ s.powerset, wprod wt (insert 0 (insert m U)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUm : ∀ z ∈ U, z < m := fun z hz => hm z (mem_powerset.1 hU hz)
      have e : insert 0 (insert a (insert m U)) = insert a (insert 0 (insert m U)) :=
        Finset.insert_comm _ _ _
      rw [e, wprod_insert_max wt (E := insert 0 (insert m U)) (m := m) (a := a)
        (mem_insert_of_mem (mem_insert_self _ _)) ?_ hma, mul_comm]
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · omega
      rcases mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (hUm y hy).le
    have h4 : ∑ x ∈ s, wt (a - x) x *
        ∑ U ∈ ((insert m s).filter (· < x)).powerset, wprod wt (insert 0 (insert x U)) =
        ∑ x ∈ s, wt (a - x) x *
          ∑ U ∈ (s.filter (· < x)).powerset, wprod wt (insert 0 (insert x U)) :=
      Finset.sum_congr rfl fun x hx => by rw [h2 x hx]
    rw [h3, h1, h4]
    ring

open Classical in
/-- The weighted prefixes of weight `a` on the word `P` as a sum over subsets of the cuts. -/
noncomputable def pfxSum (wt : ℕ → ℕ → R) (P : Finset ℕ) (a : ℕ) : R :=
  if a = 0 ∨ a ∈ P then
    ∑ U ∈ (P.filter (fun x => 0 < x ∧ x < a)).powerset, wprod wt (insert 0 (insert a U))
  else 0

lemma pfxSum_zero (wt : ℕ → ℕ → R) (P : Finset ℕ) : pfxSum wt P 0 = 1 := by
  classical
  simp [pfxSum, wprod_zero]

open Classical in
/-- The last-stop recursion of `pfxSum`. -/
lemma pfxSum_succ (wt : ℕ → ℕ → R) (P : Finset ℕ) (n : ℕ) :
    pfxSum wt P (n + 1) =
      if n + 1 ∈ P then ∑ x ∈ range (n + 1), pfxSum wt P x * wt (n + 1 - x) x else 0 := by
  by_cases hn : n + 1 ∈ P
  · simp only [hn, ↓reduceIte]
    have hS : ∀ x ∈ P.filter (fun x => 0 < x ∧ x < n + 1), 0 < x ∧ x < n + 1 := fun x hx =>
      (mem_filter.1 hx).2
    have hL : pfxSum wt P (n + 1) =
        ∑ U ∈ (P.filter (fun x => 0 < x ∧ x < n + 1)).powerset,
          wprod wt (insert 0 (insert (n + 1) U)) := by
      simp only [pfxSum, Nat.succ_ne_zero, hn, ↓reduceIte, false_or]
    have key : ∀ F : ℕ → R, ∑ x ∈ P.filter (fun x => 0 < x ∧ x < n + 1), F x =
        ∑ x ∈ range (n + 1), if 0 < x ∧ x ∈ P then F x else 0 := by
      intro F
      have hf : P.filter (fun x => 0 < x ∧ x < n + 1) =
          (range (n + 1)).filter (fun x => 0 < x ∧ x ∈ P) := by
        ext x; simp only [mem_filter, mem_range]; tauto
      rw [hf, Finset.sum_filter]
    rw [hL, sum_powerset_wprod wt (Nat.succ_pos n) _ hS,
      key (fun x => wt (n + 1 - x) x * ∑ U ∈ ((P.filter (fun x => 0 < x ∧ x < n + 1)).filter
        (· < x)).powerset, wprod wt (insert 0 (insert x U))),
      Finset.sum_range_succ' _ n, Finset.sum_range_succ' _ n]
    simp only [pfxSum_zero, ↓reduceIte, lt_irrefl, false_and, add_zero, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := mem_range.1 hi
    by_cases hx : i + 1 ∈ P
    · simp only [hx, Nat.succ_pos, true_and, ↓reduceIte]
      have : (P.filter (fun x => 0 < x ∧ x < n + 1)).filter (· < i + 1) =
          P.filter (fun y => 0 < y ∧ y < i + 1) := by
        ext z; simp only [mem_filter]; constructor
        · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, by omega⟩, h3⟩
      rw [this]
      simp only [pfxSum, Nat.succ_ne_zero, hx, ↓reduceIte, false_or]
      ring
    · simp [hx, pfxSum]
  · simp only [pfxSum, Nat.succ_ne_zero, hn, ↓reduceIte, false_or]

open Classical in
lemma gfw_eq_pfxSum (wt : ℕ → ℕ → R) (P : Finset ℕ) (a : ℕ) :
    Exchange.gfw wt (· ∈ P) 0 a = pfxSum wt P a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    cases a with
    | zero => rw [Exchange.gfw_zero, pfxSum_zero]
    | succ n =>
      rw [Exchange.gfw_succ, pfxSum_succ]
      by_cases hn : n + 1 ∈ P
      · simp only [hn, ↓reduceIte]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ih x (by simpa using hx), zero_add]
      · simp only [hn, ↓reduceIte]

open Classical in
/-- A sum over the coarsenings with a marked gap is a sum over the pairs of the left and the
reflected right cut sets, when both end points of the marked gap are available. -/
lemma marked_sum_eq {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) {t a : ℕ} (ht : t < n)
    (ha : a ≤ t) (hc : (a = 0 ∨ a ∈ P) ∧ (t - a = 0 ∨ t - a ∈ revCuts n P))
    (g : Finset ℕ → Finset ℕ → R) :
    ∑ T ∈ P.powerset.filter (fun T => IsGap n T a (n - t)), g (markLeft a T) (markRight n t a T) =
      ∑ UV ∈ (P.filter (fun x => 0 < x ∧ x < a)).powerset ×ˢ
          ((revCuts n P).filter (fun x => 0 < x ∧ x < t - a)).powerset, g UV.1 UV.2 := by
  have hPn : ∀ y ∈ P, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hP hy)
  have hrev : ∀ x, x ∈ revCuts n P ↔ x ≤ n ∧ n - x ∈ P :=
    fun x => mem_image_reflect (fun y hy => (hPn y hy).2.le) x
  refine Finset.sum_nbij' (fun T => (markLeft a T, markRight n t a T))
    (fun UV => markJoin n t a UV.1 UV.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTP, hg⟩ := hT
    have hcut : IsCutSet n T := fun x hx => hP (hTP hx)
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hTP h1, (Finset.mem_Ioo.mp (hcut h1)).1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := (mem_markRight hcut x).mp hx
      have := Finset.mem_Ioo.mp (hcut h2)
      exact Finset.mem_filter.mpr ⟨(hrev x).mpr ⟨h1, hTP h2⟩, by omega, by omega⟩
  · rintro ⟨U, V⟩ hUV
    simp only [Finset.mem_product, Finset.mem_powerset] at hUV
    obtain ⟨hU, hV⟩ := hUV
    have hU' : ∀ x ∈ U, 0 < x ∧ x < a := fun x hx => by
      exact (Finset.mem_filter.mp (hU hx)).2
    have hV' : ∀ x ∈ V, 0 < x ∧ x < t - a := fun x hx => by
      exact (Finset.mem_filter.mp (hV hx)).2
    have hVn : ∀ y ∈ V, y ≤ n := fun y hy => by have := hV' y hy; omega
    obtain ⟨hcut, hgap, -, -⟩ := markJoin_props ht ha hU' hV'
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, hgap⟩
    rw [mem_markJoin hVn] at hx
    rcases hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Finset.mem_filter.mp (hU h)).1
    · rcases hc.1 with h0 | h0
      · omega
      · exact h1 ▸ h0
    · rcases hc.2 with h0 | h0
      · omega
      · have := ((hrev _).mp h0).2
        rw [show n - (t - a) = a + (n - t) by omega] at this
        exact h1 ▸ this
    · have h3 := (hrev _).mp (Finset.mem_filter.mp (hV h2)).1
      have h4 := h3.2
      rwa [show n - (n - x) = x by omega] at h4
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    exact markJoin_markLeft_markRight (fun x hx => hP (hT.1 hx)) hT.2
  · rintro ⟨U, V⟩ hUV
    simp only [Finset.mem_product, Finset.mem_powerset] at hUV
    obtain ⟨hU, hV⟩ := hUV
    have hU' : ∀ x ∈ U, 0 < x ∧ x < a := fun x hx => by
      exact (Finset.mem_filter.mp (hU hx)).2
    have hV' : ∀ x ∈ V, 0 < x ∧ x < t - a := fun x hx => by
      exact (Finset.mem_filter.mp (hV hx)).2
    obtain ⟨-, -, h1, h2⟩ := markJoin_props ht ha hU' hV'
    exact Prod.ext h1 h2
  · intro T hT
    rfl


/-! ### The weighted marked-block formula -/

open Classical in
/-- The product of the weights of the gaps of the coarsening `T` other than the pair `p`. -/
noncomputable def extW (n : ℕ) (wt : ℕ → ℕ → R) (T : Finset ℕ) (p : ℕ × ℕ) : R :=
  ∏ q ∈ (cons (insert 0 (insert n T))).erase p, wt (q.2 - q.1) q.1

/-- The weights of the gaps of a coarsening with a marked gap are those of the left and the
reflected right parts. -/
lemma extW_split {n t a : ℕ} {T : Finset ℕ} (wt : ℕ → ℕ → R) (hT : IsCutSet n T) (ht : t < n)
    (ha : a ≤ t) (hg : IsGap n T a (n - t)) :
    extW n wt T (a, a + (n - t)) =
      wprod wt (insert 0 (insert a (markLeft a T))) *
        wprod (fun g s => wt g (n - g - s)) (insert 0 (insert (t - a) (markRight n t a T))) := by
  classical
  obtain ⟨hj, hga, hge, hno⟩ := hg
  have hn : 0 < n := by omega
  have hTn : ∀ y ∈ T, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hT hy)
  have hL : IsCutSet a (markLeft a T) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Ioo.mpr ⟨(hTn x h1).1, h2⟩
  have hR : IsCutSet (t - a) (markRight n t a T) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mem_markRight hT x).mp hx
    have := hTn _ h2
    exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hRle : ∀ y ∈ insert 0 (insert (t - a) (markRight n t a T)), y ≤ n := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · omega
    rcases Finset.mem_insert.mp h with rfl | h
    · omega
    · have := Finset.mem_Ioo.mp (hR h); omega
  have hET : insert 0 (insert n T) =
      insert 0 (insert a (markLeft a T)) ∪
        (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·) := by
    ext x
    rw [Finset.mem_union, mem_image_reflect hRle]
    simp only [Finset.mem_insert, markLeft, Finset.mem_filter, mem_markRight hT]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
      · have := hTn x h
        rcases lt_trichotomy x a with h1 | h1 | h1
        · exact Or.inl (Or.inr (Or.inr ⟨h, h1⟩))
        · exact Or.inl (Or.inr (Or.inl h1))
        · rcases lt_trichotomy x (a + (n - t)) with h2 | h2 | h2
          · exact absurd ⟨h1, h2⟩ (hno x h)
          · exact Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩
          · refine Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, ?_, by omega⟩)⟩
            rwa [show n - (n - x) = x by omega]
    · rintro ((h | h | ⟨h, h1⟩) | ⟨hxn, h | h | ⟨h1, h2, h3⟩⟩)
      · exact Or.inl h
      · rcases hga with h0 | h0
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr (h ▸ h0))
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by omega))
      · rcases hge with h0 | h0
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by rwa [show x = a + (n - t) by omega]))
      · exact Or.inr (Or.inr (by rwa [show n - (n - x) = x by omega] at h2))
  have hu1 : ∀ y ∈ insert 0 (insert a (markLeft a T)), y ≤ a := by
    intro y hy
    simp only [Finset.mem_insert, markLeft, Finset.mem_filter] at hy
    omega
  have hu2 : ∀ y ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·),
      a + (n - t) ≤ y := by
    intro y hy
    rw [mem_image_reflect hRle] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [Finset.mem_insert, mem_markRight hT] at hy2
    omega
  have hu3 : a + (n - t) ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·) := by
    rw [mem_image_reflect hRle]
    refine ⟨by omega, ?_⟩
    rw [show n - (a + (n - t)) = t - a by omega]
    simp
  have hu1 : ∀ y ∈ insert 0 (insert a (markLeft a T)), y ≤ a := by
    intro y hy
    simp only [Finset.mem_insert, markLeft, Finset.mem_filter] at hy
    omega
  have hu2 : ∀ y ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·),
      a + (n - t) ≤ y := by
    intro y hy
    rw [mem_image_reflect hRle] at hy
    obtain ⟨hy1, hy2⟩ := hy
    simp only [Finset.mem_insert, mem_markRight hT] at hy2
    omega
  have hu3 : a + (n - t) ∈ (insert 0 (insert (t - a) (markRight n t a T))).image (n - ·) := by
    rw [mem_image_reflect hRle]
    refine ⟨by omega, ?_⟩
    rw [show n - (a + (n - t)) = t - a by omega]
    simp
  have hmemL : a ∈ insert 0 (insert a (markLeft a T)) := by simp
  have hmemL : a ∈ insert 0 (insert a (markLeft a T)) := by simp
  have hd : Disjoint (cons (insert 0 (insert a (markLeft a T))))
      (cons ((insert 0 (insert (t - a) (markRight n t a T))).image (n - ·))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := hu1 _ (mem_cons.1 hq1).2.1
    have h2 := hu2 _ (mem_cons.1 hq2).1
    have := (mem_cons.1 hq1).2.2.1
    omega
  have hn' : (a, a + (n - t)) ∉ cons (insert 0 (insert a (markLeft a T))) ∪
      cons ((insert 0 (insert (t - a) (markRight n t a T))).image (n - ·)) := by
    intro h
    rcases mem_union.1 h with h | h
    · have := hu1 _ (mem_cons.1 h).2.1; simp only at this; omega
    · have := hu2 _ (mem_cons.1 h).1; simp only at this; omega
  unfold extW
  rw [hET, cons_union (by omega) hmemL hu3 hu1 hu2, Finset.erase_insert hn',
    Finset.prod_union hd]
  congr 1
  exact wprod_reflect wt hRle

open Classical in
/-- The weights of the coarsenings of `P` with a marked gap of length `n - t` starting at `a`, over
the weights of the other gaps. -/
noncomputable def markedW (n : ℕ) (wt : ℕ → ℕ → R) (P : Finset ℕ) (t a : ℕ) : R :=
  ∑ T ∈ P.powerset.filter (fun T => IsGap n T a (n - t)), extW n wt T (a, a + (n - t))

open Classical in
/-- The weighted marked-block formula: a coarsening with a marked gap of length `n - t` starting at
`a ≤ t` is a prefix of weight `a` on `P` and a prefix of weight `t - a` on `P^*`; the parts of the
latter have the weight of their absolute start. -/
lemma markedW_eq {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) (wt : ℕ → ℕ → R) {t a : ℕ}
    (ht : t < n) (ha : a ≤ t) :
    markedW n wt P t a =
      pfxSum wt P a * pfxSum (fun g s => wt g (n - g - s)) (revCuts n P) (t - a) := by
  have hPn : ∀ y ∈ P, 0 < y ∧ y < n := fun y hy => Finset.mem_Ioo.mp (hP hy)
  have hrev : ∀ x, x ∈ revCuts n P ↔ x ≤ n ∧ n - x ∈ P :=
    fun x => mem_image_reflect (fun y hy => (hPn y hy).2.le) x
  by_cases hc : (a = 0 ∨ a ∈ P) ∧ (t - a = 0 ∨ t - a ∈ revCuts n P)
  · have hcong : markedW n wt P t a =
        ∑ T ∈ P.powerset.filter (fun T => IsGap n T a (n - t)),
          (fun U V => wprod wt (insert 0 (insert a U)) *
            wprod (fun g s => wt g (n - g - s)) (insert 0 (insert (t - a) V)))
            (markLeft a T) (markRight n t a T) := by
      unfold markedW
      refine Finset.sum_congr rfl fun T hT => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      exact extW_split wt (fun x hx => hP (hT.1 hx)) ht ha hT.2
    rw [hcong]
    refine (marked_sum_eq hP ht ha hc (fun U V => wprod wt (insert 0 (insert a U)) *
      wprod (fun g s => wt g (n - g - s)) (insert 0 (insert (t - a) V)))).trans ?_
    rw [pfxSum, pfxSum]
    simp only [hc.1, hc.2, ↓reduceIte]
    rw [Finset.sum_mul_sum, Finset.sum_product]
  · have hempty : P.powerset.filter (fun T => IsGap n T a (n - t)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hg
      apply hc
      have hTP := Finset.mem_powerset.mp hT
      obtain ⟨hj, hga, hge, -⟩ := hg
      refine ⟨?_, ?_⟩
      · rcases hga with h | h
        · exact Or.inl h
        · exact Or.inr (hTP h)
      · rcases hge with h | h
        · left; omega
        · right
          rw [hrev]
          refine ⟨by omega, ?_⟩
          rw [show n - (t - a) = a + (n - t) by omega]
          exact hTP h
    have h0 : markedW n wt P t a = 0 := by
      unfold markedW
      rw [hempty, Finset.sum_empty]
    rw [h0, pfxSum, pfxSum]
    by_cases h1 : a = 0 ∨ a ∈ P
    · have h2 : ¬ (t - a = 0 ∨ t - a ∈ revCuts n P) := fun h => hc ⟨h1, h⟩
      simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

end Marked
end SkewRibbonCuts
