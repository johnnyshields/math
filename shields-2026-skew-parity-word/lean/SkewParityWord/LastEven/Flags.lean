/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Intervals

/-!
# Cutting at the last even letter: the flags of the residual states

Formalizes the paragraphs after `prop:last-even` in «Cutting at the last even letter»
(`sec:reduction`) that are purely combinatorial: a reverse odd hop at a vacancy `t` of
`𝒱 = I ∖ (X ∪ Y)` fills both flags at `t` and leaves every height unchanged, filling a set `S` of
vacancies gives `X_S = X ∪ S`, `Y_S = Y ∪ S` in any order, the reverse even hop from `2 j + 2` to
`2 j + 1` has the conditions `0 ≤ j < N`, `j ∈ Y_S`, `j + 1 ∈ X_S`, `H(j) > 0`, the residual flags
`D_{j,S} = (X_S ∖ {j + 1}, Y_S ∖ {j})` lower `H(j)` by one and leave the other heights unchanged,
and the sign `ε(B) = (-1)^{∑_{t ∈ I ∖ Y} H(t)}` of `eq:height-sign` changes by
`(-1)^{H(j) - 1 + ∑_{t ∈ S} H(t)}` from the source to the residual.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

/-! ## Vacancies and reverse odd hops -/

/-- The vacancies `𝒱 = I ∖ (X ∪ Y)`. -/
def FlagPair.vac (F : FlagPair N r) : Finset ℕ := range (N + 1) \ (F.X ∪ F.Y)

theorem FlagPair.mem_vac {F : FlagPair N r} {t : ℕ} :
    t ∈ F.vac ↔ t ≤ N ∧ t ∉ F.X ∧ t ∉ F.Y := by
  unfold FlagPair.vac
  simp only [mem_sdiff, mem_range, mem_union, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

theorem FlagPair.disjoint_X_of_subset_vac {F : FlagPair N r} {S : Finset ℕ} (hS : S ⊆ F.vac) :
    Disjoint F.X S := by
  rw [Finset.disjoint_left]
  intro t ht htS
  exact (FlagPair.mem_vac.1 (hS htS)).2.1 ht

theorem FlagPair.disjoint_Y_of_subset_vac {F : FlagPair N r} {S : Finset ℕ} (hS : S ⊆ F.vac) :
    Disjoint F.Y S := by
  rw [Finset.disjoint_left]
  intro t ht htS
  exact (FlagPair.mem_vac.1 (hS htS)).2.2 ht

theorem FlagPair.subset_range_of_subset_vac {F : FlagPair N r} {S : Finset ℕ} (hS : S ⊆ F.vac) :
    S ⊆ range (N + 1) := fun t ht ↦ by
  have := (FlagPair.mem_vac.1 (hS ht)).1
  rw [mem_range]; omega

theorem hgt_union {X Y S : Finset ℕ} (hX : Disjoint X S) (hY : Disjoint Y S) (j : ℕ) :
    hgt (X ∪ S) (Y ∪ S) j = hgt X Y j := by
  unfold hgt
  rw [filter_union, filter_union,
    card_union_of_disjoint (Finset.disjoint_filter_filter hX),
    card_union_of_disjoint (Finset.disjoint_filter_filter hY)]
  push_cast
  ring

/-- Reverse odd hops at the vacancies in `S`: both flags gain every element of `S`. -/
def FlagPair.fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) : FlagPair N (r + S.card) :=
  FlagPair.ofHeights (F.X ∪ S) (F.Y ∪ S)
    (union_subset F.hXI (F.subset_range_of_subset_vac hS))
    (union_subset F.hYI (F.subset_range_of_subset_vac hS))
    (by rw [card_union_of_disjoint (F.disjoint_X_of_subset_vac hS), F.hX])
    (by rw [card_union_of_disjoint (F.disjoint_Y_of_subset_vac hS), F.hY])
    (fun j ↦ by
      rw [hgt_union (F.disjoint_X_of_subset_vac hS) (F.disjoint_Y_of_subset_vac hS)]
      exact F.height_nonneg j)

theorem FlagPair.fill_X (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    (F.fill S hS).X = F.X ∪ S := rfl

theorem FlagPair.fill_Y (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    (F.fill S hS).Y = F.Y ∪ S := rfl

/-- A vacancy fill leaves every height unchanged. -/
theorem FlagPair.height_fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ) :
    (F.fill S hS).height j = F.height j :=
  hgt_union (F.disjoint_X_of_subset_vac hS) (F.disjoint_Y_of_subset_vac hS) j

/-- The remaining vacancies after filling `S` are those outside `S`. -/
theorem FlagPair.vac_fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    (F.fill S hS).vac = F.vac \ S := by
  ext t
  rw [FlagPair.mem_vac, mem_sdiff, FlagPair.mem_vac, FlagPair.fill_X, FlagPair.fill_Y,
    mem_union, mem_union]
  tauto

/-- The slot set after the reverse odd hops at the vacancies in `S`: each `2 t + 1` becomes
`2 t`. -/
theorem FlagPair.fill_target (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    (F.fill S hS).target =
      (F.target \ S.image (fun t ↦ 2 * t + 1)) ∪ S.image (fun t ↦ 2 * t) := by
  ext s
  rw [FlagPair.mem_target, mem_union, mem_sdiff, mem_image, mem_image, FlagPair.mem_target,
    FlagPair.fill_X, FlagPair.fill_Y, mem_union, mem_union]
  constructor
  · rintro (⟨h0, hx⟩ | ⟨h1, hle, hy⟩)
    · rcases hx with hx | hx
      · left
        refine ⟨Or.inl ⟨h0, hx⟩, ?_⟩
        rintro ⟨t, _, ht⟩; omega
      · right
        exact ⟨s / 2, hx, by omega⟩
    · left
      refine ⟨Or.inr ⟨h1, hle, fun h ↦ hy (Or.inl h)⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      have e : (2 * t + 1) / 2 = t := by omega
      rw [e] at hy
      exact hy (Or.inr ht)
  · rintro (⟨hs, hn⟩ | ⟨t, ht, rfl⟩)
    · rcases hs with ⟨h0, hx⟩ | ⟨h1, hle, hy⟩
      · exact Or.inl ⟨h0, Or.inl hx⟩
      · refine Or.inr ⟨h1, hle, ?_⟩
        rintro (h | h)
        · exact hy h
        · exact hn ⟨s / 2, h, by omega⟩
    · have e : 2 * t / 2 = t := by omega
      exact Or.inl ⟨by omega, by rw [e]; exact Or.inr ht⟩

/-- A reverse odd hop at a single vacancy: the slot `2 t + 1` becomes `2 t`, and the forward hop
from `2 t` restores the source.

**No consumer here:** states the reverse odd hop at a single vacancy of `sec:reduction`; nothing
builds on it. -/
theorem FlagPair.hop_fill_singleton (F : FlagPair N r) {t : ℕ} (ht : t ∈ F.vac) :
    (F.fill {t} (singleton_subset_iff.2 ht)).target = insert (2 * t) (F.target.erase (2 * t + 1)) ∧
      hop (F.fill {t} (singleton_subset_iff.2 ht)).target (2 * t) = F.target := by
  obtain ⟨htN, htX, htY⟩ := FlagPair.mem_vac.1 ht
  have h1 : (F.fill {t} (singleton_subset_iff.2 ht)).target =
      insert (2 * t) (F.target.erase (2 * t + 1)) := by
    rw [FlagPair.fill_target]
    ext s
    simp only [mem_union, mem_sdiff, mem_image, mem_singleton, exists_eq_left, mem_insert,
      mem_erase]
    constructor
    · rintro (⟨hs, hn⟩ | rfl)
      · right; exact ⟨fun h ↦ hn h.symm, hs⟩
      · left; rfl
    · rintro (rfl | ⟨hne, hs⟩)
      · right; rfl
      · left; exact ⟨hs, fun h ↦ hne h.symm⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  have hmem : 2 * t + 1 ∈ F.target := by
    rw [FlagPair.mem_target]
    right
    refine ⟨by omega, by omega, ?_⟩
    have : (2 * t + 1) / 2 = t := by omega
    rw [this]; exact htY
  have hne : 2 * t + 1 ≠ 2 * t := by omega
  have hnot : 2 * t ∉ F.target := by
    rw [FlagPair.mem_target]
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · have : 2 * t / 2 = t := by omega
      rw [this] at h; exact htX h
    · omega
  unfold hop
  rw [erase_insert (by simp [hnot]), insert_erase hmem]

/-- Vacancies disjoint from `S` remain vacancies after filling `S`. -/
theorem FlagPair.subset_vac_fill (F : FlagPair N r) {S T : Finset ℕ} (hS : S ⊆ F.vac)
    (hT : T ⊆ F.vac) (hST : Disjoint S T) : T ⊆ (F.fill S hS).vac := by
  rw [F.vac_fill S hS]
  intro t ht
  exact mem_sdiff.2 ⟨hT ht, Finset.disjoint_right.1 hST ht⟩

/-- Filling two disjoint sets of vacancies gives the same flags in either order.

**No consumer here:** states the order-independence of filling vacancies in `sec:reduction`, for the
flag `X`. -/
theorem FlagPair.fill_fill_X (F : FlagPair N r) {S T : Finset ℕ} (hS : S ⊆ F.vac)
    (hT : T ⊆ F.vac) (hST : Disjoint S T) :
    ((F.fill S hS).fill T (F.subset_vac_fill hS hT hST)).X = F.X ∪ (S ∪ T) := by
  change (F.X ∪ S) ∪ T = F.X ∪ (S ∪ T)
  rw [union_assoc]

/-- **No consumer here:** a companion form of `fill_fill_X` for the flag `Y`. -/
theorem FlagPair.fill_fill_Y (F : FlagPair N r) {S T : Finset ℕ} (hS : S ⊆ F.vac)
    (hT : T ⊆ F.vac) (hST : Disjoint S T) :
    ((F.fill S hS).fill T (F.subset_vac_fill hS hT hST)).Y = F.Y ∪ (S ∪ T) := by
  change (F.Y ∪ S) ∪ T = F.Y ∪ (S ∪ T)
  rw [union_assoc]

/-! ## The reverse even hop and the residual flags -/

/-- The conditions of the reverse even hop from `2 j + 2` to `2 j + 1` after filling `S`. -/
structure FlagPair.RevEven (F : FlagPair N r) (S : Finset ℕ) (j : ℕ) : Prop where
  lt : j < N
  mem_Y : j ∈ F.Y ∪ S
  mem_X : j + 1 ∈ F.X ∪ S
  pos : 0 < F.height j

/-- The two membership tests give an occupied departure slot `2 j + 2` and a free destination
`2 j + 1` in the slot set after filling `S`. -/
theorem FlagPair.revEven_slots_iff (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ) :
    (2 * j + 2 ∈ (F.fill S hS).target ∧ 2 * j + 1 ∉ (F.fill S hS).target) ↔
      (j + 1 ∈ F.X ∪ S ∧ j ∈ F.Y ∪ S) := by
  rw [FlagPair.mem_target, FlagPair.mem_target, FlagPair.fill_X, FlagPair.fill_Y]
  have e1 : (2 * j + 2) / 2 = j + 1 := by omega
  have e2 : (2 * j + 1) / 2 = j := by omega
  rw [e1, e2]
  have hX := (F.fill S hS).hXI
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    · by_contra hj
      apply h2
      right
      refine ⟨by omega, ?_, hj⟩
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · have := hX h
        rw [mem_range] at this
        omega
      · omega
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl ⟨by omega, h1⟩, ?_⟩
    rintro (⟨h, _⟩ | ⟨_, _, h⟩)
    · omega
    · exact h h2

theorem hgt_residual {X Y S : Finset ℕ} {j : ℕ} (hX : Disjoint X S) (hY : Disjoint Y S)
    (hjY : j ∈ Y ∪ S) (hjX : j + 1 ∈ X ∪ S) (k : ℕ) :
    hgt ((X ∪ S).erase (j + 1)) ((Y ∪ S).erase j) k =
      hgt X Y k - if k = j then 1 else 0 := by
  have h0 := hgt_union hX hY k
  unfold hgt at h0 ⊢
  rw [filter_erase, filter_erase]
  by_cases hk1 : j ≤ k
  · by_cases hk2 : j + 1 ≤ k
    · have : k ≠ j := by omega
      have hif : (if k = j then (1 : ℤ) else 0) = 0 := by simp [this]
      rw [card_erase_of_mem (by rw [mem_filter]; exact ⟨hjY, hk1⟩),
        card_erase_of_mem (by rw [mem_filter]; exact ⟨hjX, hk2⟩), hif]
      have h1 : 1 ≤ ((Y ∪ S).filter (· ≤ k)).card :=
        card_pos.2 ⟨j, by rw [mem_filter]; exact ⟨hjY, hk1⟩⟩
      have h2 : 1 ≤ ((X ∪ S).filter (· ≤ k)).card :=
        card_pos.2 ⟨j + 1, by rw [mem_filter]; exact ⟨hjX, hk2⟩⟩
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      linarith
    · have hkj : k = j := by omega
      have e2 : ((X ∪ S).filter (· ≤ k)).erase (j + 1) = (X ∪ S).filter (· ≤ k) :=
        erase_eq_of_notMem (fun hh ↦ hk2 (mem_filter.1 hh).2)
      have hif : (if k = j then (1 : ℤ) else 0) = 1 := by simp [hkj]
      rw [card_erase_of_mem (by rw [mem_filter]; exact ⟨hjY, hk1⟩), e2, hif]
      have h1 : 1 ≤ ((Y ∪ S).filter (· ≤ k)).card :=
        card_pos.2 ⟨j, by rw [mem_filter]; exact ⟨hjY, hk1⟩⟩
      push_cast [Nat.cast_sub h1]
      linarith
  · have : k ≠ j := by omega
    have e1 : ((Y ∪ S).filter (· ≤ k)).erase j = (Y ∪ S).filter (· ≤ k) :=
      erase_eq_of_notMem (fun hh ↦ hk1 (mem_filter.1 hh).2)
    have e2 : ((X ∪ S).filter (· ≤ k)).erase (j + 1) = (X ∪ S).filter (· ≤ k) :=
      erase_eq_of_notMem (fun hh ↦ hk1 (by have := (mem_filter.1 hh).2; omega))
    have hif : (if k = j then (1 : ℤ) else 0) = 0 := by simp [this]
    rw [e1, e2, hif]
    linarith

/-- The residual flags `D_{j,S} = (X_S ∖ {j + 1}, Y_S ∖ {j})`: a weak flag pair exactly when the
height at `j` is positive. -/
def FlagPair.residual (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) : FlagPair N (r + S.card - 1) :=
  FlagPair.ofHeights ((F.X ∪ S).erase (j + 1)) ((F.Y ∪ S).erase j)
    ((erase_subset _ _).trans (union_subset F.hXI (F.subset_range_of_subset_vac hS)))
    ((erase_subset _ _).trans (union_subset F.hYI (F.subset_range_of_subset_vac hS)))
    (by rw [card_erase_of_mem h.mem_X, card_union_of_disjoint (F.disjoint_X_of_subset_vac hS),
      F.hX])
    (by rw [card_erase_of_mem h.mem_Y, card_union_of_disjoint (F.disjoint_Y_of_subset_vac hS),
      F.hY])
    (fun k ↦ by
      rw [hgt_residual (F.disjoint_X_of_subset_vac hS) (F.disjoint_Y_of_subset_vac hS)
        h.mem_Y h.mem_X]
      have h1 := F.height_nonneg k
      rw [F.height_eq] at h1
      have h2 := h.pos
      rw [F.height_eq] at h2
      split_ifs with hk
      · subst hk; omega
      · omega)

theorem FlagPair.residual_X (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) : (F.residual S hS j h).X = (F.X ∪ S).erase (j + 1) := rfl

theorem FlagPair.residual_Y (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) : (F.residual S hS j h).Y = (F.Y ∪ S).erase j := rfl

/-- The residual flags lower `H(j)` by one and leave every other height unchanged. -/
theorem FlagPair.height_residual (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) (k : ℕ) :
    (F.residual S hS j h).height k = F.height k - if k = j then 1 else 0 :=
  hgt_residual (F.disjoint_X_of_subset_vac hS) (F.disjoint_Y_of_subset_vac hS) h.mem_Y h.mem_X k

/-- Positivity at `j` before the hop is necessary and sufficient for the residual flags to satisfy
the weak inequalities. -/
theorem FlagPair.residual_weak_iff (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) {j : ℕ}
    (hjY : j ∈ F.Y ∪ S) (hjX : j + 1 ∈ F.X ∪ S) :
    (∀ k, 0 ≤ hgt ((F.X ∪ S).erase (j + 1)) ((F.Y ∪ S).erase j) k) ↔ 0 < F.height j := by
  have := fun k ↦ hgt_residual (F.disjoint_X_of_subset_vac hS) (F.disjoint_Y_of_subset_vac hS)
    hjY hjX k
  constructor
  · intro h
    have h1 := h j
    rw [this j] at h1
    simp only [ite_true] at h1
    rw [F.height_eq]
    omega
  · intro hpos k
    rw [this k]
    have h1 := F.height_nonneg k
    rw [F.height_eq] at h1 hpos
    split_ifs with hk
    · subst hk; omega
    · omega

/-- The slot set of the residual flags: the reverse even hop moves `2 j + 2` to `2 j + 1`. -/
theorem FlagPair.residual_target (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) :
    (F.residual S hS j h).target = insert (2 * j + 1) ((F.fill S hS).target.erase (2 * j + 2)) := by
  have hslots := (F.revEven_slots_iff S hS j).2 ⟨h.mem_X, h.mem_Y⟩
  ext s
  rw [FlagPair.mem_target, mem_insert, mem_erase, FlagPair.mem_target, FlagPair.residual_X,
    FlagPair.residual_Y, FlagPair.fill_X, FlagPair.fill_Y, mem_erase, mem_erase]
  have hjN := h.lt
  have hjY := h.mem_Y
  have hjX := h.mem_X
  by_cases hs1 : s = 2 * j + 1
  · subst hs1
    have e : (2 * j + 1) / 2 = j := by omega
    simp [e, hjN.le]
  · by_cases hs2 : s = 2 * j + 2
    · subst hs2
      have e : (2 * j + 2) / 2 = j + 1 := by omega
      simp [e]
    · have e1 : s / 2 ≠ j + 1 ∨ s % 2 = 1 := by omega
      have e2 : s / 2 ≠ j ∨ s % 2 = 0 := by omega
      simp only [hs1, hs2, false_or, ne_eq, not_false_eq_true, true_and]
      constructor
      · rintro (⟨h0, hne, hx⟩ | ⟨h1, hle, hy⟩)
        · exact Or.inl ⟨h0, hx⟩
        · refine Or.inr ⟨h1, hle, fun hh ↦ hy ⟨?_, hh⟩⟩
          omega
      · rintro (⟨h0, hx⟩ | ⟨h1, hle, hy⟩)
        · exact Or.inl ⟨h0, by omega, hx⟩
        · exact Or.inr ⟨h1, hle, fun hh ↦ hy hh.2⟩

/-! ## Signs -/

/-- The sign `ε(B) = (-1)^{∑_{t ∈ I ∖ Y} H(t)}`, as an integer. -/
def FlagPair.sign (F : FlagPair N r) : ℤ :=
  (((∑ t ∈ range (N + 1) \ F.Y, F.height t).negOnePow : ℤˣ) : ℤ)

theorem FlagPair.sum_height_nonneg (F : FlagPair N r) :
    0 ≤ ∑ t ∈ range (N + 1) \ F.Y, F.height t :=
  sum_nonneg fun t _ ↦ F.height_nonneg t

/-- With the exponent nonnegative, the sign is the ordinary power of `-1`.

**No consumer here:** states `eq:height-sign` as an ordinary power of `-1`; nothing builds on it. -/
theorem FlagPair.sign_eq_pow (F : FlagPair N r) :
    F.sign = (-1 : ℤ) ^ (∑ t ∈ range (N + 1) \ F.Y, F.height t).toNat := by
  unfold FlagPair.sign
  rw [Int.negOnePow_def]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le F.sum_height_nonneg
  rw [hm, zpow_natCast, Units.val_pow_eq_pow_val]
  simp

/-- `eq:height-sign`: the sign of `eq:minor`, `(-1)^{∑_{t ∉ Y}(p_B(2 t + 1) + t)}` with
`p_B(s) = |{b ∈ B : b < s}|`, equals `(-1)^{∑_{t ∉ Y} H(t)}`. -/
theorem FlagPair.sign_eq_pB (F : FlagPair N r) :
    F.sign = (((∑ t ∈ range (N + 1) \ F.Y,
      (((F.target.filter (· < 2 * t + 1)).card : ℤ) + t)).negOnePow : ℤˣ) : ℤ) := by
  unfold FlagPair.sign
  have : ∑ t ∈ range (N + 1) \ F.Y, (((F.target.filter (· < 2 * t + 1)).card : ℤ) + t) =
      2 * ∑ t ∈ range (N + 1) \ F.Y, (t : ℤ) - ∑ t ∈ range (N + 1) \ F.Y, F.height t := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t ht
    rw [F.card_target_lt_odd ht]
    ring
  rw [this, sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_neg, one_mul]

theorem FlagPair.sign_mul_sign (F : FlagPair N r) : F.sign * F.sign = 1 := by
  unfold FlagPair.sign
  rw [← Units.val_mul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  rfl

/-- A vacancy fill removes its summand from the exponent: the sign changes by
`(-1)^{∑_{t ∈ S} H(t)}`. -/
theorem FlagPair.sign_fill (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) :
    (F.fill S hS).sign = F.sign * (((∑ t ∈ S, F.height t).negOnePow : ℤˣ) : ℤ) := by
  unfold FlagPair.sign
  have hsub : S ⊆ range (N + 1) \ F.Y := fun t ht ↦ by
    have := FlagPair.mem_vac.1 (hS ht)
    rw [mem_sdiff, mem_range]; exact ⟨by omega, this.2.2⟩
  have h1 : range (N + 1) \ (F.fill S hS).Y = (range (N + 1) \ F.Y) \ S := by
    ext t
    simp only [FlagPair.fill_Y, mem_sdiff, mem_union, not_or]
    tauto
  have h2 : ∑ t ∈ (range (N + 1) \ F.Y) \ S, (F.fill S hS).height t =
      ∑ t ∈ (range (N + 1) \ F.Y) \ S, F.height t :=
    sum_congr rfl fun t _ ↦ F.height_fill S hS t
  rw [h1, h2, ← Units.val_mul, ← Int.negOnePow_add]
  have := Finset.sum_sdiff hsub (f := F.height)
  have e : (∑ t ∈ range (N + 1) \ F.Y, F.height t + ∑ t ∈ S, F.height t) =
      ∑ t ∈ (range (N + 1) \ F.Y) \ S, F.height t + 2 * ∑ t ∈ S, F.height t := by omega
  rw [e, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

/-- The sign of the residual flags relative to the source is
`(-1)^{H(j) - 1 + ∑_{t ∈ S} H(t)}` (`eq:height-sign`). -/
theorem FlagPair.sign_residual (F : FlagPair N r) (S : Finset ℕ) (hS : S ⊆ F.vac) (j : ℕ)
    (h : F.RevEven S j) :
    (F.residual S hS j h).sign =
      F.sign * (((F.height j - 1 + ∑ t ∈ S, F.height t).negOnePow : ℤˣ) : ℤ) := by
  unfold FlagPair.sign
  have hjI : j ∈ range (N + 1) := by rw [mem_range]; have := h.lt; omega
  have hsub : S ⊆ range (N + 1) \ F.Y := fun t ht ↦ by
    have := FlagPair.mem_vac.1 (hS ht)
    rw [mem_sdiff, mem_range]; exact ⟨by omega, this.2.2⟩
  have h1 : range (N + 1) \ (F.residual S hS j h).Y =
      insert j ((range (N + 1) \ F.Y) \ S) := by
    ext t
    simp only [FlagPair.residual_Y, mem_sdiff, mem_insert, mem_erase, mem_union, mem_range]
    by_cases htj : t = j
    · subst htj
      have hlt := h.lt
      constructor
      · intro _; exact Or.inl rfl
      · intro _; exact ⟨by omega, fun hh ↦ hh.1 rfl⟩
    · constructor
      · rintro ⟨ht1, ht2⟩
        right
        exact ⟨⟨ht1, fun hy ↦ ht2 ⟨htj, Or.inl hy⟩⟩, fun hs ↦ ht2 ⟨htj, Or.inr hs⟩⟩
      · rintro (h' | ⟨⟨ht1, ht2⟩, ht3⟩)
        · exact absurd h' htj
        · refine ⟨ht1, ?_⟩
          rintro ⟨_, hh | hh⟩
          · exact ht2 hh
          · exact ht3 hh
  have hjnot : j ∉ (range (N + 1) \ F.Y) \ S := by
    intro hj
    have := mem_sdiff.1 hj
    have := mem_sdiff.1 this.1
    have hjYS := h.mem_Y
    rw [mem_union] at hjYS
    rcases hjYS with hy | hs
    · exact this.2 hy
    · exact (mem_sdiff.1 hj).2 hs
  have h2 : ∑ t ∈ (range (N + 1) \ F.Y) \ S, (F.residual S hS j h).height t =
      ∑ t ∈ (range (N + 1) \ F.Y) \ S, F.height t := by
    apply sum_congr rfl
    intro t ht
    have htj : t ≠ j := fun htj ↦ hjnot (htj ▸ ht)
    have hif : (if t = j then (1 : ℤ) else 0) = 0 := by simp [htj]
    rw [F.height_residual S hS j h t, hif]
    simp
  have hjj : (if j = j then (1 : ℤ) else 0) = 1 := by simp
  rw [h1, sum_insert hjnot, h2, F.height_residual S hS j h j, hjj, ← Units.val_mul,
    ← Int.negOnePow_add]
  have := Finset.sum_sdiff hsub (f := F.height)
  have e : (F.height j - 1 + ∑ t ∈ (range (N + 1) \ F.Y) \ S, F.height t) =
      (∑ t ∈ range (N + 1) \ F.Y, F.height t + (F.height j - 1 + ∑ t ∈ S, F.height t)) +
        (-(2 * ∑ t ∈ S, F.height t)) := by omega
  rw [e, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_two_mul, mul_one]

end SkewParityWord
