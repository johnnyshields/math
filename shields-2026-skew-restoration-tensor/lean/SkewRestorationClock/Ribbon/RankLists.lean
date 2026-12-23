/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/RankLists.lean (private-count and pole-threshold route for the ribbon private words)
import Mathlib

/-!
# Increasing enumerations of finite sets of positions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): the index bookkeeping of start lists.  `Enum S q x`
says that `x_1 < ⋯ < x_q` is the increasing list of the finite set `S`.  The `i`-th element is the one
with `i - 1` elements of `S` below it (`rank_enum`, `eq_of_rank`); the elements of `S` in a window
`[a, b)` are `x_{N+1}, …, x_{N+n}` with `N` the number of elements below `a` (`enum_window`); the
increasing list of a reflected window is the reversed reflected list (`enum_reflect`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Finset

/-- `x_1 < ⋯ < x_q` is the increasing list of `S`. -/
def Enum (S : Finset ℕ) (q : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ i j, 1 ≤ i → i < j → j ≤ q → x i < x j) ∧ S = (Icc 1 q).image x

variable {S : Finset ℕ} {q : ℕ} {x : ℕ → ℕ}

theorem Enum.inj (h : Enum S q x) {i j : ℕ} (hi : 1 ≤ i) (hiq : i ≤ q) (hj : 1 ≤ j) (hjq : j ≤ q)
    (hij : x i = x j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.1 i j hi hlt hjq; omega
  · have := h.1 j i hj hlt hiq; omega

theorem Enum.mem (h : Enum S q x) {i : ℕ} (hi : 1 ≤ i) (hiq : i ≤ q) : x i ∈ S := by
  rw [h.2]; exact Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hiq⟩, rfl⟩

theorem Enum.card (h : Enum S q x) : S.card = q := by
  rw [h.2, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    exact h.inj hi.1 hi.2 hj.1 hj.2 hij

/-- The `i`-th element has `i - 1` elements of `S` below it. -/
theorem Enum.rank (h : Enum S q x) {i : ℕ} (hi : 1 ≤ i) (hiq : i ≤ q) :
    (S.filter fun t => t < x i).card = i - 1 := by
  have : S.filter (fun t => t < x i) = (Icc 1 (i - 1)).image x := by
    ext t
    rw [h.2]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjq⟩, rfl⟩, hlt⟩
      refine ⟨j, ⟨hj1, ?_⟩, rfl⟩
      by_contra hn
      have : i ≤ j := by omega
      rcases this.lt_or_eq with h1 | h1
      · have := h.1 i j hi h1 hjq; omega
      · subst h1; omega
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, h.1 j i hj1 (by omega) hiq⟩
  rw [this, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    exact h.inj ha.1 (by omega) hb.1 (by omega) hab

/-- An element of `S` with `i - 1` elements of `S` below it is `x_i`. -/
theorem Enum.eq_of_rank (h : Enum S q x) {t i : ℕ} (ht : t ∈ S) (hi : 1 ≤ i) (hiq : i ≤ q)
    (hr : (S.filter fun u => u < t).card = i - 1) : x i = t := by
  rw [h.2] at ht
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hj1, hjq⟩ := Finset.mem_Icc.mp hj
  have := h.rank hj1 hjq
  have hji : j = i := by omega
  rw [hji]

/-- The elements below `a` are `x_1, …, x_N`. -/
theorem Enum.below (h : Enum S q x) (a : ℕ) :
    ∃ N ≤ q, N = (S.filter fun t => t < a).card ∧ ∀ i, 1 ≤ i → i ≤ q → (x i < a ↔ i ≤ N) := by
  classical
  set N := ((Icc 1 q).filter fun i => x i < a).sup id with hN
  have hNq : N ≤ q := by
    refine Finset.sup_le fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    exact hi.1.2
  have hiff : ∀ i, 1 ≤ i → i ≤ q → (x i < a ↔ i ≤ N) := by
    intro i hi hiq
    constructor
    · intro hxa
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hiq⟩, hxa⟩)
    · intro hiN
      by_cases hz : ((Icc 1 q).filter fun i => x i < a) = ∅
      · rw [hz] at hN; simp at hN; omega
      · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hz) id
        rw [← hN] at hmax
        simp only [Finset.mem_filter, Finset.mem_Icc, id] at hi₀ hmax
        rcases (show i ≤ i₀ by omega).lt_or_eq with h1 | h1
        · have := h.1 i i₀ hi h1 hi₀.1.2; omega
        · rw [h1]; exact hi₀.2
  refine ⟨N, hNq, ?_, hiff⟩
  have : S.filter (fun t => t < a) = (Icc 1 N).image x := by
    ext t
    rw [h.2]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjq⟩, rfl⟩, hlt⟩
      exact ⟨j, ⟨hj1, (hiff j hj1 hjq).mp hlt⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      exact ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, (hiff j hj1 (by omega)).mpr hjN⟩
  rw [this, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a' ha' b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha' hb
    exact h.inj ha'.1 (by omega) hb.1 (by omega) hab

open Classical in
/-- **The elements of a window.**  With `N` elements of `S` below `a` and `n` in `[a, b)`, the element
`x_{N+α}`, `1 ≤ α ≤ n`, is the `α`-th element of the window. -/
theorem Enum.window (h : Enum S q x) {a b : ℕ} (hab : a ≤ b) :
    ∃ N n, N = (S.filter fun t => t < a).card ∧ n = (S.filter fun t => a ≤ t ∧ t < b).card ∧
      ∀ α, 1 ≤ α → α ≤ n → N + α ≤ q ∧ x (N + α) ∈ S.filter (fun t => a ≤ t ∧ t < b) ∧
        ((S.filter fun t => a ≤ t ∧ t < b).filter fun t => t < x (N + α)).card = α - 1 := by
  obtain ⟨Na, hNa, hNa', hia⟩ := h.below a
  obtain ⟨Nb, hNb, hNb', hib⟩ := h.below b
  have hle : Na ≤ Nb := by
    rcases Nat.eq_zero_or_pos Na with h0 | h0
    · omega
    · have := (hia Na h0 hNa).mpr le_rfl
      exact (hib Na h0 hNa).mp (by omega)
  have hT : S.filter (fun t => a ≤ t ∧ t < b) = (Ioc Na Nb).image x := by
    ext t
    rw [h.2]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨j, ⟨hj1, hjq⟩, rfl⟩, ha, hb⟩
      refine ⟨j, ⟨?_, (hib j hj1 hjq).mp hb⟩, rfl⟩
      by_contra hn
      have := (hia j hj1 hjq).mpr (by omega)
      omega
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have hjq : j ≤ q := by omega
      refine ⟨⟨j, ⟨by omega, hjq⟩, rfl⟩, ?_, (hib j (by omega) hjq).mpr hj2⟩
      by_contra hn
      have := (hia j (by omega) hjq).mp (by omega)
      omega
  have hinj : Set.InjOn x ↑(Ioc Na Nb) := by
    intro a' ha' b' hb' hab'
    simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha' hb'
    exact h.inj (by omega) (by omega) (by omega) (by omega) hab'
  refine ⟨Na, Nb - Na, hNa', ?_, fun α hα1 hαn => ?_⟩
  · rw [hT, Finset.card_image_of_injOn hinj, Nat.card_Ioc]
  · have hiq : Na + α ≤ q := by omega
    refine ⟨hiq, ?_, ?_⟩
    · rw [hT]; exact Finset.mem_image.mpr ⟨Na + α, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, rfl⟩
    · have : (S.filter fun t => a ≤ t ∧ t < b).filter (fun t => t < x (Na + α)) =
          (Ioc Na (Na + α - 1)).image x := by
        rw [hT]
        ext t
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨j, ⟨hj1, hj2⟩, rfl⟩, hlt⟩
          refine ⟨j, ⟨hj1, ?_⟩, rfl⟩
          by_contra hn
          rcases (show Na + α ≤ j by omega).lt_or_eq with h1 | h1
          · have := h.1 (Na + α) j (by omega) h1 (by omega); omega
          · rw [h1] at hlt; omega
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          exact ⟨⟨j, ⟨hj1, by omega⟩, rfl⟩, h.1 j (Na + α) (by omega) (by omega) hiq⟩
      rw [this, Finset.card_image_of_injOn, Nat.card_Ioc]
      · omega
      · intro a' ha' b' hb' hab'
        simp only [Finset.coe_Ioc, Set.mem_Ioc] at ha' hb'
        exact h.inj (by omega) (by omega) (by omega) (by omega) hab'

theorem card_split (T : Finset ℕ) {u : ℕ} (hu : u ∈ T) :
    T.card = (T.filter fun t => t < u).card + 1 + (T.filter fun t => u < t).card := by
  classical
  have : T = (T.filter fun t => t < u) ∪ {u} ∪ (T.filter fun t => u < t) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ht
      rcases lt_trichotomy t u with h | h | h
      · exact Or.inl (Or.inl ⟨ht, h⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨ht, h⟩
    · rintro ((⟨ht, -⟩ | rfl) | ⟨ht, -⟩)
      · exact ht
      · exact hu
      · exact ht
  conv_lhs => rw [this]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · simp
  all_goals
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at ht ht'
    omega

open Classical in
/-- **Reflection of an increasing list.**  If the elements of `S₁` in `[a₁, b₁)` are the reflections
`Cs - u` of the elements `u` of `S₂` in `[a₂, b₂)`, with `n` of them, then the `β`-th of the first
window is `Cs` minus the `(n + 1 - β)`-th of the second:
`x₁(N₁ + β) + x₂(N₂ + n + 1 - β) = Cs`. -/
theorem enum_reflect {S₁ S₂ : Finset ℕ} {q₁ q₂ : ℕ} {x₁ x₂ : ℕ → ℕ} (h₁ : Enum S₁ q₁ x₁)
    (h₂ : Enum S₂ q₂ x₂) {a₁ b₁ a₂ b₂ Cs : ℕ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂)
    (hf : ∀ u ∈ S₂, a₂ ≤ u → u < b₂ → ∃ t ∈ S₁, a₁ ≤ t ∧ t < b₁ ∧ t + u = Cs)
    (hb : ∀ t ∈ S₁, a₁ ≤ t → t < b₁ → ∃ u ∈ S₂, a₂ ≤ u ∧ u < b₂ ∧ t + u = Cs) :
    ∃ N₁ N₂ n, N₁ = (S₁.filter fun t => t < a₁).card ∧ N₂ = (S₂.filter fun t => t < a₂).card ∧
      n = (S₂.filter fun t => a₂ ≤ t ∧ t < b₂).card ∧
      n = (S₁.filter fun t => a₁ ≤ t ∧ t < b₁).card ∧
      ∀ β, 1 ≤ β → β ≤ n → x₁ (N₁ + β) + x₂ (N₂ + n + 1 - β) = Cs := by
  obtain ⟨N₁, n₁, hN₁, hn₁, hw₁⟩ := h₁.window hab₁
  obtain ⟨N₂, n₂, hN₂, hn₂, hw₂⟩ := h₂.window hab₂
  set T₁ := S₁.filter fun t => a₁ ≤ t ∧ t < b₁ with hT₁
  set T₂ := S₂.filter fun t => a₂ ≤ t ∧ t < b₂ with hT₂
  have hle₁ : T₂.card ≤ T₁.card := by
    refine Finset.card_le_card_of_injOn (fun u => Cs - u) (fun u hu => ?_) (fun u hu u' hu' hh => ?_)
    · simp only [hT₂, Finset.coe_filter, Set.mem_ofPred_eq] at hu
      obtain ⟨t, ht, h1, h2, h3⟩ := hf u hu.1 hu.2.1 hu.2.2
      simp only [hT₁, Finset.coe_filter, Set.mem_ofPred_eq]
      rw [show Cs - u = t by omega]
      exact ⟨ht, h1, h2⟩
    · simp only [hT₂, Finset.coe_filter, Set.mem_ofPred_eq] at hu hu'
      obtain ⟨t, ht, h1, h2, h3⟩ := hf u hu.1 hu.2.1 hu.2.2
      obtain ⟨t', ht', h1', h2', h3'⟩ := hf u' hu'.1 hu'.2.1 hu'.2.2
      simp only at hh
      omega
  have hle₂ : T₁.card ≤ T₂.card := by
    refine Finset.card_le_card_of_injOn (fun t => Cs - t) (fun t ht => ?_) (fun t ht t' ht' hh => ?_)
    · simp only [hT₁, Finset.coe_filter, Set.mem_ofPred_eq] at ht
      obtain ⟨u, hu, h1, h2, h3⟩ := hb t ht.1 ht.2.1 ht.2.2
      simp only [hT₂, Finset.coe_filter, Set.mem_ofPred_eq]
      rw [show Cs - t = u by omega]
      exact ⟨hu, h1, h2⟩
    · simp only [hT₁, Finset.coe_filter, Set.mem_ofPred_eq] at ht ht'
      obtain ⟨u, hu, h1, h2, h3⟩ := hb t ht.1 ht.2.1 ht.2.2
      obtain ⟨u', hu', h1', h2', h3'⟩ := hb t' ht'.1 ht'.2.1 ht'.2.2
      simp only at hh
      omega
  have hn : n₂ = n₁ := by rw [hn₂, hn₁]; omega
  refine ⟨N₁, N₂, n₂, hN₁, hN₂, hn₂, hn.trans hn₁, fun β hβ1 hβn => ?_⟩
  obtain ⟨hq2, hu2, hr2⟩ := hw₂ (n₂ + 1 - β) (by omega) (by omega)
  set u := x₂ (N₂ + (n₂ + 1 - β)) with hu
  have hu2' := Finset.mem_filter.mp hu2
  obtain ⟨t, ht, h1, h2, h3⟩ := hf u hu2'.1 hu2'.2.1 hu2'.2.2
  have htT : t ∈ T₁ := Finset.mem_filter.mpr ⟨ht, h1, h2⟩
  -- the rank of `t` in `T₁`
  have hsplit := card_split T₂ hu2
  have hgt : (T₂.filter fun v => u < v).card = β - 1 := by omega
  have hrank : (T₁.filter fun v => v < t).card = β - 1 := by
    rw [← hgt]
    refine Finset.card_bij (fun v _ => Cs - v) (fun v hv => ?_) (fun v hv v' hv' hh => ?_)
      (fun w hw => ?_)
    · simp only [Finset.mem_filter, hT₁] at hv
      obtain ⟨w, hw, g1, g2, g3⟩ := hb v hv.1.1 hv.1.2.1 hv.1.2.2
      simp only [Finset.mem_filter, hT₂]
      rw [show Cs - v = w by omega]
      exact ⟨⟨hw, g1, g2⟩, by omega⟩
    · simp only [Finset.mem_filter, hT₁] at hv hv'
      obtain ⟨w, hw, g1, g2, g3⟩ := hb v hv.1.1 hv.1.2.1 hv.1.2.2
      obtain ⟨w', hw', g1', g2', g3'⟩ := hb v' hv'.1.1 hv'.1.2.1 hv'.1.2.2
      omega
    · simp only [Finset.mem_filter, hT₂] at hw
      obtain ⟨v, hv, g1, g2, g3⟩ := hf w hw.1.1 hw.1.2.1 hw.1.2.2
      refine ⟨v, ?_, by omega⟩
      simp only [Finset.mem_filter, hT₁]
      exact ⟨⟨hv, g1, g2⟩, by omega⟩
  -- `t` is `x₁ (N₁ + β)`
  obtain ⟨hq1, -, -⟩ := hw₁ β hβ1 (by omega)
  have hS : S₁.filter (fun v => v < t) =
      (S₁.filter fun v => v < a₁) ∪ (T₁.filter fun v => v < t) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, hT₁]
    constructor
    · rintro ⟨hv, hlt⟩
      by_cases ha : v < a₁
      · exact Or.inl ⟨hv, ha⟩
      · exact Or.inr ⟨⟨hv, by omega, by omega⟩, hlt⟩
    · rintro (⟨hv, ha⟩ | ⟨⟨hv, g1, g2⟩, hlt⟩)
      · exact ⟨hv, by omega⟩
      · exact ⟨hv, hlt⟩
  have hdis : Disjoint (S₁.filter fun v => v < a₁) (T₁.filter fun v => v < t) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, hT₁] at hv hv'
    omega
  have hrk : (S₁.filter fun v => v < t).card = N₁ + β - 1 := by
    rw [hS, Finset.card_union_of_disjoint hdis, ← hN₁, hrank]; omega
  have := h₁.eq_of_rank (Finset.mem_filter.mp htT).1 (by omega) hq1 hrk
  rw [this, show N₂ + n₂ + 1 - β = N₂ + (n₂ + 1 - β) by omega, ← hu]
  omega

theorem Enum.sort_eq (h : Enum S q x) :
    S.sort (· ≤ ·) = (List.range q).map fun i => x (i + 1) := by
  have hlt : ((List.range q).map fun i => x (i + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij => ?_) List.pairwise_lt_range
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range.mp hj
    exact h.1 (i + 1) (j + 1) (by omega) (by omega) (by omega)
  have hle : ((List.range q).map fun i => x (i + 1)).Pairwise (· ≤ ·) := hlt.imp le_of_lt
  have hnd : ((List.range q).map fun i => x (i + 1)).Nodup := hlt.imp ne_of_lt
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort S (· ≤ ·)) hle ?_
  refine List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup S _) hnd ?_
  rw [Finset.sort_toFinset, h.2]
  ext t
  simp only [List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩; exact ⟨j - 1, by omega, by rw [show j - 1 + 1 = j by omega]⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩

theorem Enum.sort_getElem (h : Enum S q x) {l : ℕ} (hl1 : 1 ≤ l) (hlq : l ≤ q) :
    (S.sort (· ≤ ·))[l - 1]? = some (x l) := by
  rw [h.sort_eq]
  simp [List.getElem?_map, List.getElem?_range (by omega : l - 1 < q), show l - 1 + 1 = l by omega]

theorem Enum.length_sort (h : Enum S q x) : (S.sort (· ≤ ·)).length = q := by
  rw [Finset.length_sort, h.card]

/-- Every finite set of positions has an increasing list. -/
theorem Enum.exists (S : Finset ℕ) : ∃ x, Enum S S.card x := by
  classical
  refine ⟨fun i => if h : 1 ≤ i ∧ i ≤ S.card then S.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0, ?_, ?_⟩
  · intro i j hi hij hj
    have h1 : 1 ≤ i ∧ i ≤ S.card := ⟨hi, by omega⟩
    have h2 : 1 ≤ j ∧ j ≤ S.card := ⟨by omega, hj⟩
    simp only [h1, h2, and_self, dite_true]
    exact (S.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def]; omega)
  · ext t
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro ht
      have : t ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ht
      obtain ⟨⟨k, hk⟩, rfl⟩ := this
      refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
      have h1 : 1 ≤ k + 1 ∧ k + 1 ≤ S.card := ⟨by omega, by omega⟩
      simp [h1]
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      have h1 : 1 ≤ i ∧ i ≤ S.card := ⟨hi1, hi2⟩
      simp only [h1, and_self, dite_true]
      exact S.orderEmbOfFin_mem rfl _

open Classical in
/-- Counting below `b` splits at `a`. -/
theorem card_below_add (S : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    (S.filter fun t => t < b).card =
      (S.filter fun t => t < a).card + (S.filter fun t => a ≤ t ∧ t < b).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ht, hb⟩
      by_cases h : t < a
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr ⟨ht, by omega, hb⟩
    · rintro (⟨ht, h⟩ | ⟨ht, h1, h2⟩)
      · exact ⟨ht, by omega⟩
      · exact ⟨ht, h2⟩
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

end SkewRestorationClock.Ribbon
