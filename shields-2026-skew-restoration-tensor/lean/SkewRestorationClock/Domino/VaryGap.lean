/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGap.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryFlags

/-!
# Gap positions: the northeast flags repeat at pitch `q`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`):
"Hence across the smaller bands every surviving upper entry runs from a grid opening to a phase-`a`
close.  All gap triangles agree. ... In a gap no earlier upper row enters and no upper row leaves
for a later block, so both flag sets repeat literally."

The paper's "no earlier upper row enters and no upper row leaves for a later block" does not follow
from regularity alone (simultaneous entries are free).  The extra input is the cut after `w`: by
translation it kills every entry from a head row (`x % q ≤ a`) to a gap column of the same band
(`ent_headcut` in `VaryBand`), so a block-start row has no entry in any gap column; with the
crossing zeros this is `GapIsolated`.

For a pitch `q` and phase `a`, an index `x` is a *gap* index if `a < x % q`.  A matrix `X` is
`GapIsolated` if every nonzero upper entry touching a gap index lies inside one band
`[b q, (b + 1) q)` with both ends gap indices; it is `GapShift`ed if the entries between gap indices
of one band repeat in the next band.  Then for a gap index `i` with `i + q < n` and `q ∣ n`:

* `rowInPrev_shift_iff`: `RowInPrev X i ↔ RowInPrev X (i + q)`;
* `colInNext_shift_iff`: `ColInNext X i ↔ ColInNext X (i + q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix Finset

variable {n : ℕ} {K : Type*} [Field K]

/-- The entries of `X` as a function on `ℕ × ℕ`, zero outside the matrix. -/
def ent (X : Matrix (Fin n) (Fin n) K) (x y : ℕ) : K :=
  if h : x < n ∧ y < n then X ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

theorem ent_fin (X : Matrix (Fin n) (Fin n) K) (x y : Fin n) : ent X x y = X x y := by
  simp [ent, x.2, y.2]

/-- **Gap isolation.**  Every nonzero upper entry touching a gap index (`a < x % q`) lies inside
one band, with both ends gap indices. -/
def GapIsolated (q a : ℕ) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y : ℕ, x ≤ y → y < n → (a < x % q ∨ a < y % q) → ent X x y ≠ 0 →
    x / q = y / q ∧ a < x % q ∧ a < y % q

/-- **Gap bands repeat**: the entries between gap indices of one band equal those of the next. -/
def GapShift (q a : ℕ) (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y : ℕ, x ≤ y → y + q < n → x / q = y / q → a < x % q →
    ent X (x + q) (y + q) = ent X x y

theorem sum_fin_eq (c : ℕ → K) (X : Matrix (Fin n) (Fin n) K) (y : Fin n) :
    ∑ x : Fin n, c x * X x y = ∑ x ∈ range n, c x * ent X x y := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => c x * ent X x y) n]
  exact Finset.sum_congr rfl fun x _ => by rw [ent_fin]

theorem sum_fin_eq' (c : ℕ → K) (X : Matrix (Fin n) (Fin n) K) (x : Fin n) :
    ∑ y : Fin n, X x y * c y = ∑ y ∈ range n, ent X x y * c y := by
  rw [← Fin.sum_univ_eq_sum_range (fun y => ent X x y * c y) n]
  exact Finset.sum_congr rfl fun y _ => by rw [ent_fin]

/-- The band of an index: `s = q * (i / q)` is the start of its band. -/
theorem band_facts {q i s : ℕ} (hq : 0 < q) (hs : s = q * (i / q)) :
    s ≤ i ∧ i < s + q ∧ ∀ y, s ≤ y → y < s + q → y / q = i / q ∧ y % q = y - s := by
  have h1 : i % q + q * (i / q) = i := Nat.mod_add_div i q
  have h2 : i % q < q := Nat.mod_lt _ hq
  refine ⟨by omega, by omega, fun y hy1 hy2 => ?_⟩
  have hd : y / q = i / q := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm]; omega
    · have : (i / q + 1) * q = q * (i / q) + q := by ring
      omega
  refine ⟨hd, ?_⟩
  have h3 : y % q + q * (y / q) = y := Nat.mod_add_div y q
  rw [hd] at h3
  omega

theorem band_end {q i s : ℕ} (hq : 0 < q) (hs : s = q * (i / q)) {n : ℕ} (hqn : q ∣ n)
    (hin : i < n) : s + q ≤ n := by
  obtain ⟨m, hm⟩ := hqn
  have h1 : i / q < m := by
    rw [Nat.div_lt_iff_lt_mul hq]; rw [hm] at hin; linarith
  rw [hs, hm]
  have : q * (i / q) + q = q * (i / q + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_left q h1

theorem band_end2 {q i s : ℕ} (hq : 0 < q) (hs : s = q * (i / q)) {n : ℕ} (hqn : q ∣ n)
    (hin : i + q < n) : s + 2 * q ≤ n := by
  obtain ⟨m, hm⟩ := hqn
  have h1 : i / q + 1 < m := by
    have : (i + q) / q < m := by
      rw [Nat.div_lt_iff_lt_mul hq]; rw [hm] at hin; linarith
    rwa [Nat.add_div_right _ hq] at this
  rw [hs, hm]
  have : q * (i / q) + 2 * q = q * (i / q + 2) := by ring
  rw [this]
  exact Nat.mul_le_mul_left q (by omega)

/-- Past the band, in a later band: `y / q ≠ i / q`. -/
theorem band_ne {q i s y : ℕ} (hq : 0 < q) (hs : s = q * (i / q)) (hy : s + q ≤ y) :
    y / q ≠ i / q := by
  intro h
  have : y / q < i / q + 1 := by omega
  have h2 := (Nat.div_lt_iff_lt_mul hq).mp this
  have : (i / q + 1) * q = s + q := by rw [hs]; ring
  omega

/-! ## Rows: the local form of `RowInPrev` -/

/-- The local form of `RowInPrev` for a gap index `i` of the band starting at `s`. -/
def LocRow (X : Matrix (Fin n) (Fin n) K) (q s i : ℕ) : Prop :=
  ∃ c : ℕ → K, ∀ y, i ≤ y → y < s + q → ∑ x ∈ Ico s i, c x * ent X x y = ent X i y

theorem rowInPrev_iff_locRow {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hI : GapIsolated q a X) (i : Fin n) (hi : a < (i : ℕ) % q) :
    RowInPrev X i ↔ LocRow X q (q * ((i : ℕ) / q)) i := by
  obtain ⟨s, hs⟩ : ∃ s, s = q * ((i : ℕ) / q) := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨hsi, hiq, hband⟩ := band_facts hq hs
  have hsq := band_end hq hs hqn i.2
  have hin := i.2
  have hgap : ∀ y, (i : ℕ) ≤ y → y < s + q → a < y % q := by
    intro y h1 h2
    have h3 := (hband y (by omega) h2).2
    have h4 := (hband i hsi hiq).2
    omega
  have hxy_zero : ∀ x y, x < s → (i : ℕ) ≤ y → y < s + q → y < n → ent X x y = 0 := by
    intro x y hx h1 h2 hyn
    by_contra hne
    have h5 := (hI x y (by omega) hyn (Or.inr (hgap y h1 h2)) hne).1
    have h6 := (hband y (by omega) h2).1
    have h7 : x / q < i / q := Nat.div_lt_of_lt_mul (by rw [hs] at hx; exact hx)
    omega
  have hfar : ∀ x y, s ≤ x → x < s + q → a < x % q → s + q ≤ y → y < n → ent X x y = 0 := by
    intro x y hx1 hx2 hgx hy hyn
    by_contra hne
    have h5 := (hI x y (by omega) hyn (Or.inl hgx) hne).1
    have h6 := (hband x hx1 hx2).1
    exact band_ne hq hs hy (h5.symm.trans h6)
  constructor
  · rintro ⟨c, hc0, hc⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → K, ∀ x : Fin n, c' x = c x :=
      ⟨fun x => if h : x < n then c ⟨x, h⟩ else 0, fun x => by simp [x.2]⟩
    refine ⟨c', fun y hy1 hy2 => ?_⟩
    have hyn : y < n := by omega
    have h1 := hc ⟨y, hyn⟩ (Fin.le_def.mpr hy1)
    have h2 : ∑ x : Fin n, c x * X x ⟨y, hyn⟩ = ∑ x ∈ range n, c' x * ent X x y := by
      rw [← sum_fin_eq c' X ⟨y, hyn⟩]
      exact Finset.sum_congr rfl fun x _ => by rw [hc']
    have h3 : ∑ x ∈ Ico s i, c' x * ent X x y = ∑ x ∈ range n, c' x * ent X x y := by
      apply Finset.sum_subset
      · intro x hx; simp only [mem_Ico, mem_range] at hx ⊢; omega
      · intro x hx hxn
        simp only [mem_Ico, mem_range, not_and, not_lt] at hx hxn
        by_cases hxs : x < s
        · rw [hxy_zero x y hxs hy1 hy2 hyn, mul_zero]
        · have hix : (i : ℕ) ≤ x := hxn (by omega)
          have : c' x = 0 := by
            have h8 := hc' ⟨x, hx⟩
            simp only at h8
            rw [h8]; exact hc0 ⟨x, hx⟩ (Fin.le_def.mpr hix)
          rw [this, zero_mul]
    rw [h3, ← h2]
    exact h1.trans (ent_fin X i ⟨y, hyn⟩).symm
  · rintro ⟨c, hc⟩
    let c₂ : ℕ → K := fun x => if s ≤ x ∧ x < i ∧ a < x % q then c x else 0
    refine ⟨fun x => c₂ x, fun x hx => ?_, fun y hy => ?_⟩
    · simp only [c₂]
      rw [if_neg]
      intro h
      exact absurd h.2.1 (not_lt.mpr (Fin.le_def.mp hx))
    · have hy1 : (i : ℕ) ≤ y := Fin.le_def.mp hy
      have hyn := y.2
      have h1 : ∑ x : Fin n, c₂ x * X x y = ∑ x ∈ range n, c₂ x * ent X x y := sum_fin_eq c₂ X y
      have h2 : ∑ x ∈ range n, c₂ x * ent X x y = ∑ x ∈ Ico s i, c₂ x * ent X x y := by
        symm
        apply Finset.sum_subset
        · intro x hx; simp only [mem_Ico, mem_range] at hx ⊢; omega
        · intro x hx hxn
          have : c₂ x = 0 := by
            simp only [c₂]
            rw [if_neg]
            intro h
            exact hxn (mem_Ico.mpr ⟨h.1, h.2.1⟩)
          rw [this, zero_mul]
      change ∑ x : Fin n, c₂ x * X x y = X i y
      rw [h1, h2, ← ent_fin X i y]
      by_cases hyb : (y : ℕ) < s + q
      · have h3 := hc y hy1 hyb
        rw [← h3]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [mem_Ico] at hx
        by_cases hgx : a < x % q
        · simp only [c₂]; rw [if_pos ⟨hx.1, hx.2, hgx⟩]
        · have : ent X x y = 0 := by
            by_contra hne
            exact hgx (hI x y (by omega) hyn (Or.inr (hgap y hy1 hyb)) hne).2.1
          rw [this, mul_zero, mul_zero]
      · have hyb' : s + q ≤ (y : ℕ) := not_lt.mp hyb
        rw [hfar i y hsi hiq hi hyb' hyn, Finset.sum_eq_zero]
        intro x hx
        simp only [mem_Ico] at hx
        by_cases hgx : a < x % q
        · rw [hfar x y hx.1 (by omega) hgx hyb' hyn, mul_zero]
        · simp only [c₂]; rw [if_neg (fun h => hgx h.2.2), zero_mul]

theorem locRow_shift_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hI : GapIsolated q a X) (hS : GapShift q a X) {s i : ℕ} (hs : s = q * (i / q))
    (hin : i + q < n) (hi : a < i % q) :
    LocRow X q s i ↔ LocRow X q (s + q) (i + q) := by
  obtain ⟨hsi, hiq, hband⟩ := band_facts hq hs
  have hs2 := band_end2 hq hs hqn hin
  have hgap : ∀ y, i ≤ y → y < s + q → a < y % q := by
    intro y h1 h2
    have h3 := (hband y (by omega) h2).2
    have h4 := (hband i hsi hiq).2
    omega
  have hent : ∀ x y, s ≤ x → x < i → i ≤ y → y < s + q →
      ent X (x + q) (y + q) = ent X x y := by
    intro x y hx1 hx2 hy1 hy2
    have hgy := hgap y hy1 hy2
    by_cases hgx : a < x % q
    · exact hS x y (by omega) (by omega)
        (by rw [(hband x hx1 (by omega)).1, (hband y (by omega) hy2).1]) hgx
    · have e1 : ent X x y = 0 := by
        by_contra hne
        exact hgx (hI x y (by omega) (by omega) (Or.inr hgy) hne).2.1
      have e2 : ent X (x + q) (y + q) = 0 := by
        by_contra hne
        have h5 := (hI (x + q) (y + q) (by omega) (by omega)
          (Or.inr (by rwa [Nat.add_mod_right])) hne).2.1
        rw [Nat.add_mod_right] at h5
        exact hgx h5
      rw [e1, e2]
  have hent_i : ∀ y, i ≤ y → y < s + q → ent X (i + q) (y + q) = ent X i y := fun y h1 h2 =>
    hS i y h1 (by omega) (by rw [(hband i hsi hiq).1, (hband y (by omega) h2).1]) hi
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c (x - q), fun y hy1 hy2 => ?_⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + q := ⟨y - q, by omega⟩
    have h1 := hc y' (by omega) (by omega)
    rw [← hent_i y' (by omega) (by omega)] at h1
    rw [← h1]
    have key : ∑ x ∈ Ico (s + q) (i + q), c (x - q) * ent X x (y' + q) =
        ∑ x ∈ Ico s i, c x * ent X (x + q) (y' + q) := by
      rw [← Finset.sum_Ico_add' (fun x => c (x - q) * ent X x (y' + q)) s i q]
      exact Finset.sum_congr rfl fun x _ => by simp
    rw [key]
    exact Finset.sum_congr rfl fun x hx => by
      simp only [mem_Ico] at hx
      rw [hent x y' hx.1 hx.2 (by omega) (by omega)]
  · rintro ⟨c, hc⟩
    refine ⟨fun x => c (x + q), fun y hy1 hy2 => ?_⟩
    have h1 := hc (y + q) (by omega) (by omega)
    rw [hent_i y hy1 hy2] at h1
    rw [← h1]
    have key : ∑ x ∈ Ico (s + q) (i + q), c x * ent X x (y + q) =
        ∑ x ∈ Ico s i, c (x + q) * ent X (x + q) (y + q) :=
      (Finset.sum_Ico_add' (fun x => c x * ent X x (y + q)) s i q).symm
    rw [key]
    exact Finset.sum_congr rfl fun x hx => by
      simp only [mem_Ico] at hx
      rw [hent x y hx.1 hx.2 hy1 hy2]

/-- **Gap flags of the selected columns repeat.** -/
theorem rowInPrev_shift_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hI : GapIsolated q a X) (hS : GapShift q a X) (i : Fin n) (hi : a < (i : ℕ) % q)
    (hin : (i : ℕ) + q < n) : RowInPrev X i ↔ RowInPrev X ⟨(i : ℕ) + q, hin⟩ := by
  have hi' : a < ((⟨(i : ℕ) + q, hin⟩ : Fin n) : ℕ) % q := by
    simp only [Nat.add_mod_right]; exact hi
  rw [rowInPrev_iff_locRow hq hqn hI i hi, rowInPrev_iff_locRow hq hqn hI _ hi']
  have e : q * (((⟨(i : ℕ) + q, hin⟩ : Fin n) : ℕ) / q) = q * ((i : ℕ) / q) + q := by
    simp only [Nat.add_div_right _ hq]; ring
  rw [e]
  exact locRow_shift_iff hq hqn hI hS rfl hin hi

/-! ## Columns: the local form of `ColInNext` -/

/-- The local form of `ColInNext` for a gap index `i` of the band starting at `s`. -/
def LocCol (X : Matrix (Fin n) (Fin n) K) (q a s i : ℕ) : Prop :=
  ∃ c : ℕ → K, ∀ x, s ≤ x → x ≤ i → a < x % q →
    ∑ y ∈ Ico (i + 1) (s + q), ent X x y * c y = ent X x i

theorem colInNext_iff_locCol {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hI : GapIsolated q a X) (i : Fin n) (hi : a < (i : ℕ) % q) :
    ColInNext X i ↔ LocCol X q a (q * ((i : ℕ) / q)) i := by
  obtain ⟨s, hs⟩ : ∃ s, s = q * ((i : ℕ) / q) := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨hsi, hiq, hband⟩ := band_facts hq hs
  have hsq := band_end hq hs hqn i.2
  have hin := i.2
  have hgap : ∀ y, (i : ℕ) ≤ y → y < s + q → a < y % q := by
    intro y h1 h2
    have h3 := (hband y (by omega) h2).2
    have h4 := (hband i hsi hiq).2
    omega
  have hfar : ∀ x y, s ≤ x → x < s + q → a < x % q → s + q ≤ y → y < n → ent X x y = 0 := by
    intro x y hx1 hx2 hgx hy hyn
    by_contra hne
    have h5 := (hI x y (by omega) hyn (Or.inl hgx) hne).1
    have h6 := (hband x hx1 hx2).1
    exact band_ne hq hs hy (h5.symm.trans h6)
  have hz : ∀ x y, x ≤ y → (i : ℕ) ≤ y → y < s + q → y < n → ¬ (s ≤ x ∧ a < x % q) →
      ent X x y = 0 := by
    intro x y hxy h1 h2 hyn hnot
    by_contra hne
    obtain ⟨h5, h6, -⟩ := hI x y hxy hyn (Or.inr (hgap y h1 h2)) hne
    apply hnot
    refine ⟨?_, h6⟩
    have h7 := (hband y (by omega) h2).1
    have h8 : q * (x / q) ≤ x := Nat.mul_div_le x q
    rw [h5, h7] at h8
    omega
  constructor
  · rintro ⟨c, hc0, hc⟩
    obtain ⟨c', hc'⟩ : ∃ c' : ℕ → K, ∀ x : Fin n, c' x = c x :=
      ⟨fun x => if h : x < n then c ⟨x, h⟩ else 0, fun x => by simp [x.2]⟩
    refine ⟨c', fun x hx1 hx2 hgx => ?_⟩
    have hxn : x < n := by omega
    have h1 := hc ⟨x, hxn⟩ (Fin.le_def.mpr hx2)
    have h2 : ∑ y : Fin n, X ⟨x, hxn⟩ y * c y = ∑ y ∈ range n, ent X x y * c' y := by
      rw [← sum_fin_eq' c' X ⟨x, hxn⟩]
      exact Finset.sum_congr rfl fun y _ => by rw [hc']
    have h3 : ∑ y ∈ Ico ((i : ℕ) + 1) (s + q), ent X x y * c' y =
        ∑ y ∈ range n, ent X x y * c' y := by
      apply Finset.sum_subset
      · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
      · intro y hy hyn
        simp only [mem_Ico, mem_range, not_and, not_lt] at hy hyn
        by_cases hy1 : (i : ℕ) < y
        · rw [hfar x y hx1 (by omega) hgx (hyn (by omega)) hy, zero_mul]
        · have : c' y = 0 := by
            have h8 := hc' ⟨y, hy⟩
            simp only at h8
            rw [h8]; exact hc0 ⟨y, hy⟩ (Fin.le_def.mpr (by change y ≤ (i : ℕ); omega))
          rw [this, mul_zero]
    rw [h3, ← h2]
    exact h1.trans (ent_fin X ⟨x, hxn⟩ i).symm
  · rintro ⟨c, hc⟩
    let c₂ : ℕ → K := fun y => if (i : ℕ) < y ∧ y < s + q then c y else 0
    refine ⟨fun y => c₂ y, fun y hy => ?_, fun x hx => ?_⟩
    · simp only [c₂]
      rw [if_neg]
      intro h
      exact absurd h.1 (not_lt.mpr (Fin.le_def.mp hy))
    · have hx1 : (x : ℕ) ≤ i := Fin.le_def.mp hx
      have hxn := x.2
      have h1 : ∑ y : Fin n, X x y * c₂ y = ∑ y ∈ range n, ent X x y * c₂ y := sum_fin_eq' c₂ X x
      have h2 : ∑ y ∈ range n, ent X x y * c₂ y = ∑ y ∈ Ico ((i : ℕ) + 1) (s + q), ent X x y * c y := by
        rw [← Finset.sum_subset (s₁ := Ico ((i : ℕ) + 1) (s + q)) (s₂ := range n)]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp only [mem_Ico] at hy
          simp only [c₂]
          rw [if_pos ⟨by omega, hy.2⟩]
        · intro y hy; simp only [mem_Ico, mem_range] at hy ⊢; omega
        · intro y hy hyn
          have : c₂ y = 0 := by
            simp only [c₂]
            rw [if_neg]
            intro h
            exact hyn (mem_Ico.mpr ⟨by omega, h.2⟩)
          rw [this, mul_zero]
      change ∑ y : Fin n, X x y * c₂ y = X x i
      rw [h1, h2, ← ent_fin X x i]
      by_cases hxg : s ≤ (x : ℕ) ∧ a < (x : ℕ) % q
      · exact hc x hxg.1 hx1 hxg.2
      · rw [hz x i hx1 le_rfl hiq hin hxg, Finset.sum_eq_zero]
        intro y hy
        simp only [mem_Ico] at hy
        rw [hz x y (by omega) (by omega) hy.2 (by omega) hxg, zero_mul]

theorem locCol_shift_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hS : GapShift q a X) {s i : ℕ} (hs : s = q * (i / q))
    (hin : i + q < n) :
    LocCol X q a s i ↔ LocCol X q a (s + q) (i + q) := by
  obtain ⟨hsi, hiq, hband⟩ := band_facts hq hs
  have hs2 := band_end2 hq hs hqn hin
  have hent : ∀ x y, s ≤ x → x ≤ i → a < x % q → i ≤ y → y < s + q →
      ent X (x + q) (y + q) = ent X x y := by
    intro x y hx1 hx2 hgx hy1 hy2
    exact hS x y (by omega) (by omega)
      (by rw [(hband x hx1 (by omega)).1, (hband y (by omega) hy2).1]) hgx
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun y => c (y - q), fun x hx1 hx2 hgx => ?_⟩
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + q := ⟨x - q, by omega⟩
    have hgx' : a < x' % q := by rwa [Nat.add_mod_right] at hgx
    have h1 := hc x' (by omega) (by omega) hgx'
    rw [← hent x' i (by omega) (by omega) hgx' le_rfl hiq] at h1
    have e : i + q + 1 = i + 1 + q := by omega
    rw [e]
    have key : ∑ y ∈ Ico (i + 1 + q) (s + q + q), ent X (x' + q) y * c (y - q) =
        ∑ y ∈ Ico (i + 1) (s + q), ent X (x' + q) (y + q) * c y := by
      rw [← Finset.sum_Ico_add' (fun y => ent X (x' + q) y * c (y - q)) (i + 1) (s + q) q]
      exact Finset.sum_congr rfl fun y _ => by simp
    rw [key, ← h1]
    exact Finset.sum_congr rfl fun y hy => by
      simp only [mem_Ico] at hy
      rw [hent x' y (by omega) (by omega) hgx' (by omega) hy.2]
  · rintro ⟨c, hc⟩
    refine ⟨fun y => c (y + q), fun x hx1 hx2 hgx => ?_⟩
    have hgx' : a < (x + q) % q := by rwa [Nat.add_mod_right]
    have h1 := hc (x + q) (by omega) (by omega) hgx'
    rw [hent x i hx1 hx2 hgx le_rfl hiq] at h1
    have e : i + q + 1 = i + 1 + q := by omega
    rw [e] at h1
    rw [← h1]
    have key : ∑ y ∈ Ico (i + 1 + q) (s + q + q), ent X (x + q) y * c y =
        ∑ y ∈ Ico (i + 1) (s + q), ent X (x + q) (y + q) * c (y + q) :=
      (Finset.sum_Ico_add' (fun y => ent X (x + q) y * c y) (i + 1) (s + q) q).symm
    rw [key]
    exact Finset.sum_congr rfl fun y hy => by
      simp only [mem_Ico] at hy
      rw [hent x y hx1 hx2 hgx (by omega) hy.2]

/-- **Gap flags of the selected rows repeat.** -/
theorem colInNext_shift_iff {q a : ℕ} (hq : 0 < q) (hqn : q ∣ n) {X : Matrix (Fin n) (Fin n) K}
    (hI : GapIsolated q a X) (hS : GapShift q a X) (i : Fin n) (hi : a < (i : ℕ) % q)
    (hin : (i : ℕ) + q < n) : ColInNext X i ↔ ColInNext X ⟨(i : ℕ) + q, hin⟩ := by
  have hi' : a < ((⟨(i : ℕ) + q, hin⟩ : Fin n) : ℕ) % q := by
    simp only [Nat.add_mod_right]; exact hi
  rw [colInNext_iff_locCol hq hqn hI i hi, colInNext_iff_locCol hq hqn hI _ hi']
  have e : q * (((⟨(i : ℕ) + q, hin⟩ : Fin n) : ℕ) / q) = q * ((i : ℕ) / q) + q := by
    simp only [Nat.add_div_right _ hq]; ring
  rw [e]
  exact locCol_shift_iff hq hqn hS rfl hin

end SkewRestorationClock.Domino
