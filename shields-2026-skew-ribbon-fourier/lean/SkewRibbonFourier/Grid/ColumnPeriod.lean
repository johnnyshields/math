/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.Defs

/-!
# The cyclic period of the columns

Formalizes `shields-2026-skew-ribbon-fourier.tex`, section `sec:columns`
(`prop:column-period`, `eq:cutoff`).

The combinatorial half of `prop:column-period`.  A family of `0/1` columns on the rows `0, ..., m-1`
has constant bit differences at every supported shift that is least among the shifts changing a bit
(`lem:column-comparison`, `eq:first-diagonal`, taken as the hypothesis `hconst`).  Given a nonempty
set `S` of supported shifts, closed under `i ↦ m - i` and without a fixed point, every shift in `S`
is a cyclic period of every column; hence so is `gcd(m, S)`, and for the least common cyclic period
`L` every supported `i ≤ m - L` is a multiple of `L` (`eq:cutoff`).

The argument is a least-element argument over the shifts that change a bit, not an induction.
`ColPeriodic` is the cyclic period of the columns `colBit d F u` for `0 < u < d`; the proofs run
over an abstract family of columns `g : ι → ℕ → ℤ` and an abstract support predicate, so that
`Rcoef` enters only through `Rcoef d F H i ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

open SkewRibbonCoarsenings Finset

section Abstract

variable {ι : Type*} (g : ι → ℕ → ℤ) (Q : ι → Prop) (m : ℕ)

/-- Shift by `i` preserves every column on its overlap: rows `j` and `j + i` agree whenever
`j + i < m`, no wrapping. -/
def NoWrap (i : ℕ) : Prop := ∀ x, Q x → ∀ j, j + i < m → g x (j + i) = g x j

/-- Every column is invariant under the cyclic shift by `t` on `ℤ/m`. -/
def CycPer (t : ℕ) : Prop := ∀ x, Q x → ∀ j, j < m → g x ((j + t) % m) = g x j

/-- The columns take values in `{0, 1}` on the rows `< m`. -/
def Bits01 : Prop := ∀ x, Q x → ∀ j, j < m → g x j = 0 ∨ g x j = 1

/-- The hypothesis of `prop:column-period` that `lem:column-comparison` and `eq:first-diagonal`
supply: at a supported shift `k` below which every supported shift preserves the columns, the bit
difference at shift `k` is constant along each column. -/
def ConstDiff (sup : ℕ → Prop) : Prop :=
  ∀ k, 0 < k → k < m → sup k → (∀ i, 0 < i → i < k → sup i → NoWrap g Q m i) →
    ∀ x, Q x → ∀ j j', j + k < m → j' + k < m →
      g x (j + k) - g x j = g x (j' + k) - g x j'

variable {g Q m}

theorem CycPer.noWrap {t : ℕ} (h : CycPer g Q m t) : NoWrap g Q m t := fun x hx j hj => by
  have := h x hx j (by omega)
  rwa [Nat.mod_eq_of_lt hj] at this

/-- A shift `i` and its complement `m - i` that preserve the columns on their overlaps preserve
them cyclically: a wrapped comparison for `i` is an unwrapped one for `m - i`. -/
theorem cycPer_of_noWrap {i : ℕ} (him : i < m) (h1 : NoWrap g Q m i)
    (h2 : NoWrap g Q m (m - i)) : CycPer g Q m i := by
  intro x hx j hj
  by_cases hji : j + i < m
  · rw [Nat.mod_eq_of_lt hji]
    exact h1 x hx j hji
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have := h2 x hx (j + i - m) (by omega)
    rw [show j + i - m + (m - i) = j by omega] at this
    exact this.symm

/-- Sums over a window of length `w` agree between any two windows inside `[0, m)` when the
columns are `w`-periodic on their overlap. -/
theorem window_sum {x : ι} (hx : Q x) {w : ℕ} (hw : NoWrap g Q m w) :
    ∀ t, t + w ≤ m → ∑ j ∈ range w, g x (t + j) = ∑ j ∈ range w, g x j := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : g x (t + w) = g x t := hw x hx t (by omega)
    have h3 := Finset.sum_range_succ (fun j => g x (t + j)) w
    have h4 := Finset.sum_range_succ' (fun j => g x (t + j)) w
    have h5 : ∑ j ∈ range w, g x (t + (j + 1)) = ∑ j ∈ range w, g x (t + 1 + j) :=
      Finset.sum_congr rfl fun j _ => by rw [show t + (j + 1) = t + 1 + j by omega]
    simp only [add_zero] at h4
    rw [← h1]
    linarith

/-- A window of length `w` inside the overlap forces the constant bit difference at shift `k` to
vanish, if the column is `w`-periodic. -/
theorem eq_of_window {x : ι} (hx : Q x) {w : ℕ} (hw : 0 < w) (hNW : NoWrap g Q m w) {k : ℕ}
    (hkw : k + w ≤ m)
    (hcol : ∀ j j', j + k < m → j' + k < m → g x (j + k) - g x j = g x (j' + k) - g x j')
    {j : ℕ} (hj : j + k < m) : g x (j + k) = g x j := by
  have h0 : 0 + k < m := by omega
  have hsum := window_sum hx hNW k hkw
  have hterm : ∀ l ∈ range w, g x (l + k) - g x l = g x (0 + k) - g x 0 := fun l hl =>
    hcol l 0 (by have := mem_range.mp hl; omega) h0
  have h1 : ∑ l ∈ range w, (g x (l + k) - g x l) = w * (g x (0 + k) - g x 0) := by
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  rw [sum_sub_distrib] at h1
  have h2 : ∑ l ∈ range w, g x (l + k) = ∑ l ∈ range w, g x l := by
    rw [← hsum]
    exact sum_congr rfl fun l _ => by rw [Nat.add_comm]
  have h3 : (w : ℤ) * (g x (0 + k) - g x 0) = 0 := by rw [← h1, h2]; ring
  have h4 : g x (0 + k) - g x 0 = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd (by exact_mod_cast h) hw.ne'
    · exact h
  have := hcol j 0 hj h0
  linarith

/-- The least shift among the supported shifts that change a bit, at or below a given one. -/
theorem exists_least_bad (sup : ℕ → Prop) {i0 : ℕ}
    (h : 0 < i0 ∧ i0 < m ∧ sup i0 ∧ ¬ NoWrap g Q m i0) :
    ∃ k, k ≤ i0 ∧ 0 < k ∧ k < m ∧ sup k ∧ ¬ NoWrap g Q m k ∧
      ∀ i, 0 < i → i < k → sup i → NoWrap g Q m i := by
  classical
  have hex : ∃ k, 0 < k ∧ k < m ∧ sup k ∧ ¬ NoWrap g Q m k := ⟨i0, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2.1, (Nat.find_spec hex).2.2.2, ?_⟩
  intro i hi0 hik hs
  by_contra hbad
  exact Nat.find_min hex hik ⟨hi0, lt_trans hik (Nat.find_spec hex).2.1, hs, hbad⟩

/-- A supported shift `i` with `2 i < m` preserves the columns on its overlap: the least bad shift
`k ≤ i` would have a constant nonzero bit difference, and three rows `0, k, 2k` would take three
distinct values in `{0, 1}`. -/
theorem noWrap_of_two_lt (sup : ℕ → Prop) (h01 : Bits01 g Q m) (hc : ConstDiff g Q m sup)
    {i : ℕ} (hi0 : 0 < i) (him : 2 * i < m) (hs : sup i) : NoWrap g Q m i := by
  by_contra hbad
  obtain ⟨k, hki, hk0, hkm, hsk, hbk, hmin⟩ :=
    exists_least_bad sup (g := g) (Q := Q) (m := m) ⟨hi0, by omega, hs, hbad⟩
  have hcd := hc k hk0 hkm hsk hmin
  unfold NoWrap at hbk
  push Not at hbk
  obtain ⟨x, hx, j, hj, hne⟩ := hbk
  have e1 := hcd x hx 0 j (by omega) hj
  have e2 := hcd x hx k j (by omega) hj
  have b0 := h01 x hx 0 (by omega)
  have bk := h01 x hx k hkm
  have b2 := h01 x hx (k + k) (by omega)
  simp only [zero_add] at e1
  omega

/-- A supported shift `i` with `i + w ≤ m` preserves the columns on its overlap, when the shift `w`
does: the least bad shift `k ≤ i` would leave a window of length `w` inside the overlap, whose
sums forbid a nonzero constant difference. -/
theorem noWrap_of_window (sup : ℕ → Prop) (hc : ConstDiff g Q m sup) {w : ℕ} (hw : 0 < w)
    (hNW : NoWrap g Q m w) {i : ℕ} (hi0 : 0 < i) (hs : sup i) (hiw : i + w ≤ m) :
    NoWrap g Q m i := by
  by_contra hbad
  obtain ⟨k, hki, hk0, hkm, hsk, hbk, hmin⟩ :=
    exists_least_bad sup (g := g) (Q := Q) (m := m) ⟨hi0, by omega, hs, hbad⟩
  have hcd := hc k hk0 hkm hsk hmin
  exact hbk fun x hx j hj => eq_of_window hx hw hNW (by omega) (hcd x hx) hj

/-- Every shift in `S` is a cyclic period of every column. -/
theorem cycPer_of_mem (sup : ℕ → Prop) (S : Finset ℕ) (h01 : Bits01 g Q m)
    (hc : ConstDiff g Q m sup) (hSlt : ∀ i ∈ S, 0 < i ∧ i < m) (hSsup : ∀ i ∈ S, sup i)
    (hne : S.Nonempty) (hsymm : ∀ i ∈ S, m - i ∈ S) (hfix : ∀ i ∈ S, 2 * i ≠ m) :
    ∀ i ∈ S, CycPer g Q m i := by
  obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image (fun x : ℕ => x) hne
  have hs2 : 2 * s < m := by
    have h1 : s ≤ m - s := hsmin (m - s) (hsymm s hsS)
    have := hSlt s hsS
    have := hfix s hsS
    omega
  have hNWs := noWrap_of_two_lt sup h01 hc (hSlt s hsS).1 hs2 (hSsup s hsS)
  intro i hi
  have hmi := hsymm i hi
  have hi1 : i + s ≤ m := by
    have h1 : s ≤ m - i := hsmin (m - i) hmi
    have := hSlt i hi
    omega
  have hmi1 : (m - i) + s ≤ m := by
    have h1 : s ≤ i := hsmin i hi
    have := hSlt i hi
    omega
  have hs0 := (hSlt s hsS).1
  exact cycPer_of_noWrap (hSlt i hi).2
    (noWrap_of_window sup hc hs0 hNWs (hSlt i hi).1 (hSsup i hi) hi1)
    (noWrap_of_window sup hc hs0 hNWs (hSlt _ hmi).1 (hSsup _ hmi) hmi1)

/-- A column that is `w`-periodic on its overlap agrees with its reduction modulo `w`. -/
theorem eq_mod_of_noWrap {x : ι} (hx : Q x) {w : ℕ} (hw : 0 < w) (hNW : NoWrap g Q m w) :
    ∀ a, a < m → g x a = g x (a % w) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases haw : a < w
    · rw [Nat.mod_eq_of_lt haw]
    · have h1 := hNW x hx (a - w) (by omega)
      rw [show a - w + w = a by omega] at h1
      rw [h1, ih (a - w) (by omega) (by omega)]
      congr 1
      conv_rhs => rw [show a = (a - w) + w by omega, Nat.add_mod_right]

/-- A shift `i` with `i + L ≤ m` that preserves the columns on its overlap, for `L ∣ m` a
non-wrapping period of the columns, preserves them cyclically. -/
theorem cycPer_of_period {L : ℕ} (hL0 : 0 < L) (hLm : L ∣ m) (hNWL : NoWrap g Q m L) {i : ℕ}
    (hNWi : NoWrap g Q m i) (hiL : i + L ≤ m) : CycPer g Q m i := by
  intro x hx j hj
  have hm : 0 < m := by omega
  have hLm' : L ≤ m := Nat.le_of_dvd hm hLm
  have hmod := eq_mod_of_noWrap hx hL0 hNWL
  have hr : j % L < L := Nat.mod_lt _ hL0
  have ha : (j + i) % m < m := Nat.mod_lt _ hm
  rw [hmod _ ha, hmod j hj, Nat.mod_mod_of_dvd _ hLm, ← Nat.mod_add_mod j L i]
  rw [← hmod (j % L + i) (by omega)]
  exact hNWi x hx (j % L) (by omega)

variable (g Q m)

/-- The cyclic shifts preserving every column, as a subgroup of `ℤ/m`. -/
def cycStab : AddSubgroup (ZMod m) where
  carrier := {t | ∀ x, Q x → ∀ a : ZMod m, g x (a + t).val = g x a.val}
  zero_mem' := by intro x hx a; simp
  add_mem' := by
    intro s t hs ht x hx a
    rw [← add_assoc, ht x hx, hs x hx]
  neg_mem' := by
    intro t ht x hx a
    have := ht x hx (a + -t)
    rw [neg_add_cancel_right] at this
    exact this.symm

variable {g Q m}

theorem natCast_mem_cycStab_iff [NeZero m] (t : ℕ) :
    (t : ZMod m) ∈ cycStab g Q m ↔ CycPer g Q m t := by
  constructor
  · intro h x hx j hj
    have := h x hx (j : ZMod m)
    rwa [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj] at this
  · intro h x hx a
    have := h x hx a.val (ZMod.val_lt a)
    have hv : (a + (t : ZMod m)).val = (a.val + t) % m := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    rw [hv]
    exact this

/-- If `L` is the least positive cyclic period, every cyclic period is a multiple of `L`. -/
theorem dvd_of_cycPer [NeZero m] {L : ℕ} (hL0 : 0 < L) (hL : CycPer g Q m L)
    (hleast : ∀ t, 0 < t → CycPer g Q m t → L ≤ t) {n : ℕ} (hn : CycPer g Q m n) : L ∣ n := by
  have hLmem := (natCast_mem_cycStab_iff (g := g) (Q := Q) L).mpr hL
  have hnmem := (natCast_mem_cycStab_iff (g := g) (Q := Q) n).mpr hn
  have hr : ((n % L : ℕ) : ZMod m) ∈ cycStab g Q m := by
    have h1 : ((n % L : ℕ) : ZMod m) = (n : ZMod m) - (n / L) • (L : ZMod m) := by
      have := Nat.mod_add_div n L
      rw [eq_sub_iff_add_eq, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, mul_comm]
      rw [this]
    rw [h1]
    exact sub_mem hnmem (nsmul_mem hLmem _)
  have hr' := (natCast_mem_cycStab_iff (g := g) (Q := Q) _).mp hr
  by_contra hnd
  have hpos : 0 < n % L := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have := hleast _ hpos hr'
  have := Nat.mod_lt n hL0
  omega

/-- `L ∣ i` for a supported shift `i ≤ m - L`, when `L` is the least cyclic period of the columns
and `L ∣ m` (`eq:cutoff`). -/
theorem dvd_of_supported [NeZero m] (sup : ℕ → Prop) (hc : ConstDiff g Q m sup) {L : ℕ}
    (hL0 : 0 < L) (hLm : L ∣ m) (hL : CycPer g Q m L)
    (hleast : ∀ t, 0 < t → CycPer g Q m t → L ≤ t) {i : ℕ} (hi0 : 0 < i) (hs : sup i)
    (hiL : i + L ≤ m) : L ∣ i := by
  have hNWL := hL.noWrap
  have hNWi := noWrap_of_window sup hc hL0 hNWL hi0 hs hiL
  exact dvd_of_cycPer hL0 hL hleast (cycPer_of_period hL0 hLm hNWL hNWi hiL)

theorem cycPer_self : CycPer g Q m m := by
  intro x hx j hj
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- The combinatorial half of `prop:column-period`, over an abstract family of columns. -/
theorem column_period_core (sup : ℕ → Prop) (S : Finset ℕ) (h01 : Bits01 g Q m)
    (hc : ConstDiff g Q m sup) (hSlt : ∀ i ∈ S, 0 < i ∧ i < m) (hSsup : ∀ i ∈ S, sup i)
    (hne : S.Nonempty) (hsymm : ∀ i ∈ S, m - i ∈ S) (hfix : ∀ i ∈ S, 2 * i ≠ m) :
    CycPer g Q m (Nat.gcd m (S.gcd id)) ∧
      ∀ L, IsLeast {t | 0 < t ∧ CycPer g Q m t} L → L ∣ Nat.gcd m (S.gcd id) ∧
        ∀ i, 1 ≤ i → i ≤ m - L → ¬ L ∣ i → ¬ sup i := by
  obtain ⟨i0, hi0⟩ := hne
  have hm : 0 < m := by have := hSlt i0 hi0; omega
  have : NeZero m := ⟨hm.ne'⟩
  have hS := cycPer_of_mem sup S h01 hc hSlt hSsup ⟨i0, hi0⟩ hsymm hfix
  have key : ∀ L, IsLeast {t | 0 < t ∧ CycPer g Q m t} L →
      L ∣ m ∧ L ∣ Nat.gcd m (S.gcd id) := by
    intro L hL
    have hLm : L ∣ m := dvd_of_cycPer hL.1.1 hL.1.2 (fun t ht1 ht2 => hL.2 ⟨ht1, ht2⟩)
      cycPer_self
    refine ⟨hLm, Nat.dvd_gcd hLm (Finset.dvd_gcd_iff.mpr fun i hi => ?_)⟩
    exact dvd_of_cycPer hL.1.1 hL.1.2 (fun t ht1 ht2 => hL.2 ⟨ht1, ht2⟩) (hS i hi)
  have hex : ∃ t, 0 < t ∧ CycPer g Q m t := ⟨m, hm, cycPer_self⟩
  classical
  refine ⟨?_, fun L hL => ⟨(key L hL).2, ?_⟩⟩
  · have hL : IsLeast {t | 0 < t ∧ CycPer g Q m t} (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun t ht => Nat.find_min' hex ht⟩
    obtain ⟨q, hq⟩ := (key _ hL).2
    have hmem := (natCast_mem_cycStab_iff (g := g) (Q := Q) (Nat.find hex)).mpr hL.1.2
    rw [← natCast_mem_cycStab_iff, hq, Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
    exact nsmul_mem hmem q
  · intro i hi1 hiL hnd hs
    exact hnd (dvd_of_supported sup hc hL.1.1 (key L hL).1 hL.1.2
      (fun t ht1 ht2 => hL.2 ⟨ht1, ht2⟩) hi1 hs (by omega))

end Abstract

/-- Every column `colBit d F u`, `0 < u < d`, is invariant under the cyclic shift by `t` of the
row index modulo `m`. -/
def ColPeriodic (d m : ℕ) (F : Finset ℕ) (t : ℕ) : Prop :=
  ∀ u j, 0 < u → u < d → j < m → colBit d F u ((j + t) % m) = colBit d F u j

theorem colPeriodic_iff (d m : ℕ) (F : Finset ℕ) (t : ℕ) :
    ColPeriodic d m F t ↔ CycPer (colBit d F) (fun u => 0 < u ∧ u < d) m t :=
  ⟨fun h x hx j hj => h x j hx.1 hx.2 hj, fun h u j hu hud hj => h u ⟨hu, hud⟩ j hj⟩

theorem bits01_colBit (d m : ℕ) (F : Finset ℕ) :
    Bits01 (colBit d F) (fun u => 0 < u ∧ u < d) m := by
  intro x _ j _
  unfold colBit
  split_ifs <;> simp

/-- `prop:column-period` with `eq:cutoff`, the combinatorial half.

The hypothesis `hconst` is the conclusion of `lem:column-comparison` with `eq:first-diagonal`: at a
supported shift `k` that is least among the supported shifts changing a bit in some column, the
bit difference at shift `k` is constant along each column.  `hS` says that every `i` in `Sset` is
supported (`R_i ≠ 0`); `hSsymm` and `hSfix` say that `Sset` is closed under `i ↦ m - i` and has no
fixed point; `hSne` that it is nonempty.  The conclusion is that the columns have cyclic period
`gcd(m, S)` and that, for their least common cyclic period `L`, `L ∣ gcd(m, S)` and `R_i = 0`
for `1 ≤ i ≤ m - L` with `L ∤ i`. -/
theorem column_period {N d m : ℕ} {F H : Finset ℕ}
    (hconst : ∀ k, 0 < k → k < m → Rcoef d F H k ≠ 0 →
      (∀ i, 0 < i → i < k → Rcoef d F H i ≠ 0 → ∀ u j, 0 < u → u < d → j + i < m →
        colBit d F u (j + i) = colBit d F u j) →
      ∀ u j j', 0 < u → u < d → j + k < m → j' + k < m →
        colBit d F u (j + k) - colBit d F u j = colBit d F u (j' + k) - colBit d F u j')
    (hS : ∀ i ∈ Sset N d m F H, Rcoef d F H i ≠ 0)
    (hSne : (Sset N d m F H).Nonempty)
    (hSsymm : ∀ i ∈ Sset N d m F H, m - i ∈ Sset N d m F H)
    (hSfix : ∀ i ∈ Sset N d m F H, 2 * i ≠ m) :
    ColPeriodic d m F (Nat.gcd m ((Sset N d m F H).gcd id)) ∧
      ∀ L, IsLeast {t | 0 < t ∧ ColPeriodic d m F t} L →
        L ∣ Nat.gcd m ((Sset N d m F H).gcd id) ∧
          ∀ i, 1 ≤ i → i ≤ m - L → ¬ L ∣ i → Rcoef d F H i = 0 := by
  have hSlt : ∀ i ∈ Sset N d m F H, 0 < i ∧ i < m := by
    intro i hi
    unfold Sset at hi
    simp only [mem_filter, mem_Ioo] at hi
    exact hi.1
  have hc : ConstDiff (colBit d F) (fun u => 0 < u ∧ u < d) m (fun i => Rcoef d F H i ≠ 0) := by
    intro k hk0 hkm hk hmin x hx j j' hj hj'
    exact hconst k hk0 hkm hk
      (fun i hi0 hik his u j'' hu hud hji => hmin i hi0 hik his u ⟨hu, hud⟩ j'' hji)
      x j j' hx.1 hx.2 hj hj'
  have := column_period_core (g := colBit d F) (Q := fun u => 0 < u ∧ u < d)
    (fun i => Rcoef d F H i ≠ 0) (Sset N d m F H) (bits01_colBit d m F) hc hSlt hS hSne hSsymm
    hSfix
  refine ⟨(colPeriodic_iff _ _ _ _).mpr this.1, fun L hL => ?_⟩
  have hL' : IsLeast {t | 0 < t ∧ CycPer (colBit d F) (fun u => 0 < u ∧ u < d) m t} L :=
    ⟨⟨hL.1.1, (colPeriodic_iff _ _ _ _).mp hL.1.2⟩,
      fun t ht => hL.2 ⟨ht.1, (colPeriodic_iff _ _ _ _).mpr ht.2⟩⟩
  obtain ⟨h1, h2⟩ := this.2 L hL'
  exact ⟨h1, fun i hi1 hiL hnd => by_contra fun hne => h2 i hi1 hiL hnd hne⟩

end Grid

end SkewRibbonFourier

