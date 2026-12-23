/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals/Hops.lean (hop-history model for the chronological departure colors)
import SkewParityWord.Basic

/-!
# Particle configurations and hops

Formalizes the particle picture of «Finite histories and interval ideals» (`sec:intervals`): the
states reached from the initial slot set by hops are sets of `N + 1` slots, the `i`-th particle
sitting at a slot `c i` with `c` strictly increasing.  A hop moves one particle one slot to the
right, particles retain their order, and positions never decrease.  A history is the list of its
departure slots, and the character is the number of histories with a given word.

Sorry-free.
-/

namespace SkewParityWord

open Finset

/-! ## Configurations -/

/-- The state with the `i`-th particle in slot `c i`, for `0 ≤ i ≤ N`. -/
def st (N : ℕ) (c : ℕ → ℕ) : Finset ℕ := (range (N + 1)).image c

/-- The positions `c 0, …, c N` are strictly increasing. -/
def Cfg (N : ℕ) (c : ℕ → ℕ) : Prop := ∀ i < N, c i < c (i + 1)

/-- The configuration after the `i`-th particle hops one slot to the right. -/
def bump (c : ℕ → ℕ) (i : ℕ) : ℕ → ℕ := Function.update c i (c i + 1)

variable {N : ℕ} {c e : ℕ → ℕ}

theorem Cfg.lt (hc : Cfg N c) {i j : ℕ} (hij : i < j) (hj : j ≤ N) : c i < c j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge i j with h | h
    · exact (ih h (by omega)).trans (hc j (by omega))
    · have : i = j := by omega
      subst this
      exact hc _ (by omega)

theorem Cfg.le (hc : Cfg N c) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : c i ≤ c j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (hc.lt h hj).le

theorem Cfg.inj (hc : Cfg N c) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (h : c i = c j) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · have := hc.lt h' hj; omega
  · exact h'
  · have := hc.lt h' hi; omega

theorem mem_st {s : ℕ} : s ∈ st N c ↔ ∃ i, i ≤ N ∧ c i = s := by
  simp only [st, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩

theorem mem_st_self {i : ℕ} (hi : i ≤ N) : c i ∈ st N c := mem_st.2 ⟨i, hi, rfl⟩

theorem card_st (hc : Cfg N c) : (st N c).card = N + 1 := by
  unfold st
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact hc.inj (by omega) (by omega) h

theorem orderEmb_st (hc : Cfg N c) (i : Fin (N + 1)) :
    (st N c).orderEmbOfFin (card_st hc) i = c i := by
  have hmem : ∀ x : Fin (N + 1), c x ∈ st N c := fun x ↦ mem_st_self (Nat.lt_succ_iff.1 x.2)
  have hmono : StrictMono (fun x : Fin (N + 1) ↦ c x) :=
    fun a b hab ↦ hc.lt hab (Nat.lt_succ_iff.1 b.2)
  exact (congrFun (Finset.orderEmbOfFin_unique (card_st hc) hmem hmono) i).symm

/-- Two configurations with the same state agree at every particle. -/
theorem Cfg.eq_of_st_eq (hc : Cfg N c) (he : Cfg N e) (h : st N c = st N e) {i : ℕ}
    (hi : i ≤ N) : c i = e i := by
  have hmem : ∀ x : Fin (N + 1), c x ∈ st N e := fun x ↦
    h ▸ mem_st_self (Nat.lt_succ_iff.1 x.2)
  have hmono : StrictMono (fun x : Fin (N + 1) ↦ c x) :=
    fun a b hab ↦ hc.lt hab (Nat.lt_succ_iff.1 b.2)
  have := congrFun (Finset.orderEmbOfFin_unique (card_st he) hmem hmono) ⟨i, Nat.lt_succ_of_le hi⟩
  rw [orderEmb_st he] at this
  exact this

theorem st_eq_iff (hc : Cfg N c) (he : Cfg N e) : st N c = st N e ↔ ∀ i, i ≤ N → c i = e i := by
  constructor
  · intro h i hi; exact hc.eq_of_st_eq he h hi
  · intro h
    unfold st
    apply Finset.image_congr
    intro i hi
    simp only [coe_range, Set.mem_Iio] at hi
    exact h i (by omega)

/-! ## Hops of configurations -/

theorem c_succ_mem_st_iff (hc : Cfg N c) {i : ℕ} (hi : i ≤ N) :
    c i + 1 ∈ st N c ↔ i < N ∧ c (i + 1) = c i + 1 := by
  rw [mem_st]
  constructor
  · rintro ⟨j, hj, hjc⟩
    have hij : i < j := by
      by_contra hle
      have := hc.le (not_lt.1 hle) hi
      omega
    have h1 := hc.lt (by omega : i < i + 1) (by omega : i + 1 ≤ N)
    have h2 : c (i + 1) ≤ c j := hc.le hij hj
    refine ⟨by omega, ?_⟩
    have : c (i + 1) ≤ c i + 1 := by omega
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨i + 1, h1, h2⟩

/-- The slots a particle can leave: occupied, with a vacant slot to the right. -/
theorem mem_movable_st (hc : Cfg N c) {i : ℕ} (hi : i ≤ N) :
    c i ∈ movable (st N c) ↔ (i = N ∨ c i + 1 < c (i + 1)) := by
  unfold movable
  rw [mem_filter, c_succ_mem_st_iff hc hi]
  have := mem_st_self (c := c) hi
  simp only [this, true_and]
  constructor
  · intro h
    by_cases hN : i = N
    · exact Or.inl hN
    · right
      have := hc i (by omega : i < N)
      by_contra hcon
      exact h ⟨by omega, by omega⟩
  · rintro (h | h) ⟨h1, h2⟩
    · omega
    · omega

theorem exists_of_mem_movable_st {s : ℕ} (hs : s ∈ movable (st N c)) :
    ∃ i, i ≤ N ∧ c i = s := by
  have := (mem_filter.1 hs).1
  exact mem_st.1 this

theorem Cfg.bump (hc : Cfg N c) {i : ℕ} (hi : i ≤ N) (hfree : i = N ∨ c i + 1 < c (i + 1)) :
    Cfg N (bump c i) := by
  intro k hk
  unfold SkewParityWord.bump
  by_cases hki : k = i
  · subst hki
    rcases hfree with h | h
    · omega
    · simp only [Function.update_self, Function.update_of_ne (by omega : k + 1 ≠ k)]
      exact h
  · by_cases hki' : k + 1 = i
    · subst hki'
      simp only [Function.update_self, Function.update_of_ne hki]
      have := hc k hk
      omega
    · simp only [Function.update_of_ne hki, Function.update_of_ne hki']
      exact hc k hk

theorem hop_st (hc : Cfg N c) {i : ℕ} (hi : i ≤ N) (hfree : c i + 1 ∉ st N c) :
    hop (st N c) (c i) = st N (bump c i) := by
  ext x
  simp only [hop, mem_insert, mem_erase, mem_st, ne_eq, SkewParityWord.bump]
  constructor
  · rintro (rfl | ⟨hne, j, hj, rfl⟩)
    · exact ⟨i, hi, by simp⟩
    · refine ⟨j, hj, ?_⟩
      have : j ≠ i := fun h ↦ hne (by rw [h])
      simp [Function.update_of_ne this]
  · rintro ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · subst hji; left; simp
    · right
      refine ⟨?_, j, hj, by simp [Function.update_of_ne hji]⟩
      simp only [Function.update_of_ne hji]
      intro h
      exact hji (hc.inj hj hi h)

theorem bump_ge (c : ℕ → ℕ) (i j : ℕ) : c j ≤ bump c i j := by
  unfold SkewParityWord.bump
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-! ## Histories -/

/-- A history, as the list of departure slots of its hops. -/
def IsHist : Finset ℕ → List ℕ → Finset ℕ → Prop
  | S, [], T => S = T
  | S, s :: hs, T => s ∈ movable S ∧ IsHist (hop S s) hs T

/-- Positions never decrease: a history from `st c` to `st e` forces `c ≤ e`. -/
theorem IsHist.le_of_st {hs : List ℕ} {c e : ℕ → ℕ} (hc : Cfg N c) (he : Cfg N e)
    (h : IsHist (st N c) hs (st N e)) (i : ℕ) (hi : i ≤ N) : c i ≤ e i := by
  induction hs generalizing c e with
  | nil =>
    exact (hc.eq_of_st_eq he h hi).le
  | cons s hs ih =>
    obtain ⟨hmov, hrest⟩ := h
    obtain ⟨i₀, hi₀, rfl⟩ := exists_of_mem_movable_st hmov
    have hfree := (mem_movable_st hc hi₀).1 hmov
    have hfree' : c i₀ + 1 ∉ st N c := ((mem_filter.1 hmov).2)
    rw [hop_st hc hi₀ hfree'] at hrest
    exact (bump_ge c i₀ i).trans (ih (hc.bump hi₀ hfree) he hrest)

/-- The finite set of histories from `S` to `T` with chronological word `w`. -/
def histSet : List Letter → Finset ℕ → Finset ℕ → Finset (List ℕ)
  | [], S, T => if S = T then {[]} else ∅
  | c :: w, S, T =>
    ((movable S).filter fun s ↦ letterOf s = c).biUnion fun s ↦
      (histSet w (hop S s) T).image (s :: ·)

theorem mem_histSet {w : List Letter} {S T : Finset ℕ} {hs : List ℕ} :
    hs ∈ histSet w S T ↔ IsHist S hs T ∧ hs.map letterOf = w := by
  induction w generalizing S T hs with
  | nil =>
    cases hs with
    | nil => by_cases h : S = T <;> simp [histSet, IsHist, h]
    | cons s hs => by_cases h : S = T <;> simp [histSet, IsHist, h]
  | cons c w ih =>
    cases hs with
    | nil => simp [histSet, IsHist]
    | cons s hs =>
      simp only [histSet, mem_biUnion, mem_filter, mem_image, ih, IsHist, List.map_cons,
        List.cons.injEq]
      constructor
      · rintro ⟨s', ⟨hm, hl⟩, hs', ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨hm, h1⟩, hl, h2⟩
      · rintro ⟨⟨hm, h1⟩, hl, h2⟩
        exact ⟨s, ⟨hm, hl⟩, hs, ⟨h1, h2⟩, rfl, rfl⟩

theorem card_histSet (w : List Letter) (S T : Finset ℕ) :
    (histSet w S T).card = histCount w S T := by
  induction w generalizing S with
  | nil =>
    by_cases h : S = T <;> simp [histSet, histCount, h]
  | cons c w ih =>
    simp only [histSet, histCount]
    rw [card_biUnion]
    · apply Finset.sum_congr rfl
      intro s _
      rw [card_image_of_injective _ List.cons_injective, ih]
    · intro s _ s' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl hl'
      simp only [mem_image] at hl hl'
      obtain ⟨a, _, rfl⟩ := hl
      obtain ⟨b, _, hb⟩ := hl'
      simp only [List.cons.injEq] at hb
      exact hne hb.1.symm

/-- If a state has a particle beyond every slot of the target, no history reaches the target. -/
theorem histCount_eq_zero_of_exists_ge (w : List Letter) (S T : Finset ℕ) (M : ℕ)
    (hT : ∀ y ∈ T, y < M) (hS : ∃ x ∈ S, M ≤ x) : histCount w S T = 0 := by
  induction w generalizing S with
  | nil =>
    obtain ⟨x, hx, hMx⟩ := hS
    have : S ≠ T := fun h ↦ by have := hT x (h ▸ hx); omega
    simp [histCount, this]
  | cons c w ih =>
    obtain ⟨x, hx, hMx⟩ := hS
    simp only [histCount]
    apply Finset.sum_eq_zero
    intro s hs
    apply ih
    by_cases hxs : x = s
    · subst hxs
      exact ⟨x + 1, by simp [hop], by omega⟩
    · exact ⟨x, by simp [hop, hxs, hx], hMx⟩

end SkewParityWord
