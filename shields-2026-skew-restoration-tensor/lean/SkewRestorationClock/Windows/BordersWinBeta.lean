/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinBeta.lean (prime occurrences)
import SkewRestorationClock.Windows.BordersProf
import SkewRestorationClock.Operators.ConjBeta

/-!
# A positive component of the flags is the beta pair of a connected diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "A positive component with first column `a` and last row `b` is a whole
connected diagram of span `b - a`."

`betaPairOfSets`: sets `A` (columns) and `B` (rows) of positions in `[0, m]` with `0 ∈ A`,
`0 ∉ B`, `m ∈ B`, `m ∉ A` and the counting form `cntGe A t + 1 ≤ cntGe B t` of the interlacing
`ζ_j ≤ ξ_{j+1}` for `1 ≤ t ≤ m` are the decreasing beta lists of a `BetaPair`.  `compCols`
and `compRows` are the columns and rows of a positive component of a flag pair, shifted to start at
`0`; `compBeta` is the resulting `BetaPair` of span `b - a`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset

/-- **The beta pair of two position sets with connected interlacing.** -/
noncomputable def betaPairOfSets {m n : ℕ} {A B : Finset ℕ} (hA : A ⊆ range (m + 1))
    (hB : B ⊆ range (m + 1)) (h0A : 0 ∈ A) (h0B : 0 ∉ B) (hmB : m ∈ B) (hmA : m ∉ A)
    (h2 : ∀ t, 1 ≤ t → t ≤ m → cntGe A t + 1 ≤ cntGe B t) (hcA : A.card = n + 1)
    (hcB : B.card = n + 1) : Profile.BetaPair n where
  xi j := (decEnum B hcB j : ℤ)
  zeta j := (decEnum A hcA j : ℤ)
  xi_strictAnti i j hij := by
    have := decEnum_strictAnti _ hcB hij
    show ((decEnum _ hcB j : ℕ) : ℤ) < (decEnum _ hcB i : ℕ)
    exact_mod_cast this
  zeta_strictAnti i j hij := by
    have := decEnum_strictAnti _ hcA hij
    show ((decEnum _ hcA j : ℕ) : ℤ) < (decEnum _ hcA i : ℕ)
    exact_mod_cast this
  zeta_last := by
    obtain ⟨j, hj⟩ := exists_decEnum _ hcA h0A
    have := (decEnum_strictAnti _ hcA).antitone (Fin.le_last j)
    have : decEnum A hcA (Fin.last n) = 0 := by omega
    simp [this]
  zeta_le_xi_succ j := by
    have hzm : decEnum A hcA j.castSucc ∈ range (m + 1) := hA (decEnum_mem _ hcA _)
    have hlast : decEnum A hcA (Fin.last n) = 0 := by
      obtain ⟨i, hi⟩ := exists_decEnum _ hcA h0A
      have := (decEnum_strictAnti _ hcA).antitone (Fin.le_last i)
      omega
    have hpos : 1 ≤ decEnum A hcA j.castSucc := by
      have := decEnum_strictAnti _ hcA (Fin.castSucc_lt_last j)
      omega
    set t := decEnum A hcA j.castSucc with ht
    have htm : t ≤ m := by have := mem_range.mp hzm; omega
    have hj : (j.castSucc : Fin (n + 1)).val < cntGe A t :=
      (le_decEnum_iff A hcA t _).mp le_rfl
    simp only [Fin.val_castSucc] at hj
    have := h2 t hpos htm
    have : j.succ.val < cntGe B t := by simp only [Fin.val_succ]; omega
    have := (le_decEnum_iff B hcB t j.succ).mpr this
    exact_mod_cast this
  xi_last_pos := by
    obtain ⟨j, hj⟩ := exists_decEnum _ hcB hmB
    have h1 := (decEnum_strictAnti _ hcB).antitone (Fin.le_last j)
    have h2' : decEnum B hcB (Fin.last n) ∈ B := decEnum_mem _ hcB _
    have : decEnum B hcB (Fin.last n) ≠ 0 := fun h => h0B (h ▸ h2')
    show (0 : ℤ) < (decEnum B hcB (Fin.last n) : ℕ)
    omega

/-- The columns of a component `[a, b]`, shifted to start at `0`. -/
def compSet (S : Finset ℕ) (a b : ℕ) : Finset ℕ := (S.filter fun x => a ≤ x ∧ x ≤ b).image (· - a)

theorem card_compSet (S : Finset ℕ) (a b : ℕ) :
    (compSet S a b).card = (window S a (b + 1)).card := by
  unfold compSet
  rw [Finset.card_image_of_injOn]
  · congr 1
    ext x
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, h1⟩, by omega⟩
    · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨hx, h1, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have hxy' : x - a = y - a := hxy
    omega

theorem cntGe_compSet (S : Finset ℕ) (a b t : ℕ) (ht : 1 ≤ t) :
    cntGe (compSet S a b) t = (window S (a + t) (b + 1)).card := by
  unfold cntGe compSet
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    ext x
    simp only [window, above, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h1, h2⟩, h3⟩; exact ⟨⟨hx, by omega⟩, by omega⟩
    · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨⟨hx, by omega, by omega⟩, by omega⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have hxy' : x - a = y - a := hxy
    omega

theorem mem_compSet_zero {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hab : a ≤ b) :
    0 ∈ compSet S a b :=
  Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, le_rfl, hab⟩, by simp⟩

theorem notMem_compSet_zero {S : Finset ℕ} {a b : ℕ} (ha : a ∉ S) : 0 ∉ compSet S a b := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
  have := Finset.mem_filter.1 hx
  have : x = a := by omega
  exact ha (this ▸ (Finset.mem_filter.1 hx).1)

theorem mem_compSet_top {S : Finset ℕ} {a b : ℕ} (hb : b ∈ S) (hab : a ≤ b) :
    b - a ∈ compSet S a b :=
  Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hab, le_rfl⟩, rfl⟩

theorem notMem_compSet_top {S : Finset ℕ} {a b : ℕ} (hb : b ∉ S) (hab : a ≤ b) :
    b - a ∉ compSet S a b := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1 h
  have h1 := Finset.mem_filter.1 hx
  have : x = b := by omega
  exact hb (this ▸ h1.1)

theorem compSet_subset (S : Finset ℕ) (a b : ℕ) : compSet S a b ⊆ range (b - a + 1) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have := Finset.mem_filter.1 hx
  exact Finset.mem_range.2 (by omega)

theorem posComp_a {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    a ∈ Pc ∧ a ∉ Pr := by
  obtain ⟨hab, h0, hpos, -⟩ := h
  have h1 := hAt_succ (Pr, Pc) a
  have h2 := hpos a le_rfl hab
  unfold step at h1
  by_cases hc : a ∈ Pc <;> by_cases hr : a ∈ Pr
  · simp [hc, hr] at h1 <;> omega
  · exact ⟨hc, hr⟩
  · simp [hc, hr] at h1 <;> omega
  · simp [hc, hr] at h1 <;> omega

theorem posComp_b {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    b ∈ Pr ∧ b ∉ Pc := by
  obtain ⟨hab, -, hpos, hend⟩ := h
  have h2 : 0 < hAt (Pr, Pc) b := by
    have := hpos (b - 1) (by omega) (by omega)
    rwa [show b - 1 + 1 = b by omega] at this
  have h1 := hAt_succ (Pr, Pc) b
  unfold step at h1
  by_cases hc : b ∈ Pc <;> by_cases hr : b ∈ Pr
  · simp [hc, hr] at h1 <;> omega
  · simp [hc, hr] at h1 <;> omega
  · exact ⟨hr, hc⟩
  · simp [hc, hr] at h1 <;> omega

theorem comp_card {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    (compSet Pc a b).card = (compSet Pr a b).card := by
  rw [card_compSet, card_compSet]
  have h1 := card_below_add_window Pc (show a ≤ b + 1 by have := h.1; omega)
  have h2 := card_below_add_window Pr (show a ≤ b + 1 by have := h.1; omega)
  have h3 := h.2.1
  have h4 := h.2.2.2
  rw [hAt_eq] at h3 h4
  omega

theorem comp_interlace {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) (t : ℕ)
    (ht1 : 1 ≤ t) (ht2 : t ≤ b - a) :
    cntGe (compSet Pc a b) t + 1 ≤ cntGe (compSet Pr a b) t := by
  rw [cntGe_compSet _ _ _ _ ht1, cntGe_compSet _ _ _ _ ht1]
  have hab := h.1
  have h1 := card_below_add_window Pc (show a + t ≤ b + 1 by omega)
  have h2 := card_below_add_window Pr (show a + t ≤ b + 1 by omega)
  have h3 := h.2.2.2
  have h4 := h.2.2.1 (a + t - 1) (by omega) (by omega)
  rw [show a + t - 1 + 1 = a + t by omega, hAt_eq] at h4
  rw [hAt_eq] at h3
  omega

/-- The beta pair of a positive component `[a, b]`: the shifted columns and rows. -/
noncomputable def compBeta {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b) :
    Profile.BetaPair ((compSet Pc a b).card - 1) :=
  have hpos : 0 < (compSet Pc a b).card :=
    Finset.card_pos.2 ⟨0, mem_compSet_zero (posComp_a h).1 h.1.le⟩
  betaPairOfSets (m := b - a) (compSet_subset _ _ _) (compSet_subset _ _ _)
    (mem_compSet_zero (posComp_a h).1 h.1.le) (notMem_compSet_zero (posComp_a h).2)
    (mem_compSet_top (posComp_b h).1 h.1.le) (notMem_compSet_top (posComp_b h).2 h.1.le)
    (fun t h1 h2 => comp_interlace h t h1 h2) (by omega) (by rw [← comp_card h]; omega)

end SkewRestorationClock.Windows
