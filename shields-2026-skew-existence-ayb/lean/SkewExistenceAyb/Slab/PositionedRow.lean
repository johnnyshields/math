/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The positioned row on a slab

`lem:positioned-row`, as a statement about lists on the cycle `ZMod b`.

* `SlabLists`: the list hypotheses.  `Q u s` is `[Y]_{s+u,s+e}`, the reflection centre is
  `r = c - e`, the leading list `Q 0` has least period `d` and the two blanks.
* `SlabStep`: the growth rule, from `d` to successive least periods.
* `RowEquations`: the family of compared columns at a step, each with the ordered subtraction
  `eq:positioned-row`.
* `positioned_row`: every response offset strictly between `0` and `D` vanishes, and a nonzero
  response at offset `0` requires `D' ∣ x`.
* `positioned_row_corners`: running the steps to `b` removes every varying corner off `b`.
-/

namespace SkewExistenceAyb.Slab

open Finset

variable {K : Type*} [Field K] [CharZero K] {b d c e : ℕ}

/-- The multiples of `m` in `ZMod b`. -/
def H (b m : ℕ) : AddSubgroup (ZMod b) := AddSubgroup.zmultiples (m : ZMod b)

lemma mem_H {m : ℕ} (hm : m ∣ b) (z : ℤ) : (z : ZMod b) ∈ H b m ↔ (m : ℤ) ∣ z := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have h0 : ((z - k * (m : ℤ) : ℤ) : ZMod b) = 0 := by
      rw [zsmul_eq_mul] at hk
      push_cast
      rw [hk, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h1 : (m : ℤ) ∣ z - k * (m : ℤ) := (Int.natCast_dvd_natCast.2 hm).trans h0
    have := dvd_add h1 (dvd_mul_left (m : ℤ) k)
    rwa [sub_add_cancel] at this
  · rintro ⟨k, rfl⟩
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
    rw [zsmul_eq_mul]
    push_cast
    ring

lemma mem_H_nat {m : ℕ} (hm : m ∣ b) (n : ℕ) : (n : ZMod b) ∈ H b m ↔ m ∣ n := by
  have := mem_H (b := b) hm (n : ℤ)
  rwa [Int.cast_natCast, Int.natCast_dvd_natCast] at this

lemma H_mono {m n : ℕ} (h : m ∣ n) : H b n ≤ H b m := by
  intro z hz
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  obtain ⟨j, rfl⟩ := h
  refine zsmul_mem (AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩) k
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- The least residue modulo `m ∣ b` of a position differs from it by a multiple of `m`. -/
lemma sub_val_mod_mem [NeZero b] (m : ℕ) (z : ZMod b) :
    z - ((z.val % m : ℕ) : ZMod b) ∈ H b m := by
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(z.val / m : ℕ), ?_⟩
  rw [natCast_zsmul, nsmul_eq_mul]
  have h : (z.val : ZMod b) = z := ZMod.natCast_zmod_val z
  have h2 : (m : ZMod b) * ((z.val / m : ℕ) : ZMod b) + ((z.val % m : ℕ) : ZMod b) = z := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, h]
  linear_combination h2

/-- The list hypotheses of `eq:short-geometry`--`eq:slab-period` in unshifted arguments:
`Q u s = [Y]_{s+u,s+e}` on the cycle `ZMod b`, odd about `c - e` under `s ↦ c - e - u - s`
(except at the single point `s = c - e` when `b ∣ c - e + u`), with leading list of least period
`d`, blank on `[-e, -1]` and on `[c - e + 1, c]`. -/
structure SlabLists (b d c e : ℕ) (Q : ℕ → ZMod b → K) : Prop where
  b_pos : 0 < b
  d_dvd : d ∣ b
  e_lt : e < d
  lead_skew : ∀ s, Q 0 (((c : ℤ) - e : ℤ) - s) = -Q 0 s
  skew : ∀ u s, 0 < u → u < b →
    ¬((((c : ℤ) - e + u : ℤ) : ZMod b) = 0 ∧ s = (((c : ℤ) - e : ℤ) : ZMod b)) →
    Q u ((((c : ℤ) - e : ℤ) : ZMod b) - u - s) = -Q u s
  lead_period : ∀ s, Q 0 (s + d) = Q 0 s
  lead_least : ∀ l : ℕ, (∀ s, Q 0 (s + l) = Q 0 s) → d ∣ l
  blank_low : ∀ i : ℕ, 1 ≤ i → i ≤ e → Q 0 (-(i : ZMod b)) = 0
  blank_high : ∀ i : ℕ, 1 ≤ i → i ≤ e → Q 0 ((((c : ℤ) - e : ℤ) : ZMod b) + i) = 0

omit [CharZero K] in
/-- The leading list has every multiple of `d` as a period. -/
lemma SlabLists.lead_mem [NeZero b] {Q : ℕ → ZMod b → K} (hQ : SlabLists b d c e Q) {t : ZMod b}
    (ht : t ∈ H b d) (y : ZMod b) : Q 0 (y + t) = Q 0 y := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
  exact (show Function.Periodic (Q 0) (d : ZMod b) from hQ.lead_period).zsmul k y

/-- The shift `t` preserves all lists of grade below `D`, omitting the class of `c - e` modulo `D`
on the grades `u` with `D ∣ c - e + u`. -/
def Preserves (c e D : ℕ) (Q : ℕ → ZMod b → K) (t : ZMod b) : Prop :=
  ∀ u < D, ∀ s, ¬((D : ℤ) ∣ (c : ℤ) - e + u ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b D) →
    Q u (s + t) = Q u s

/-- `D'` is the successor of the step `D`: the least multiple of `D` dividing `b` which preserves
all lists of grade below `D`. -/
structure IsSucc (c e : ℕ) (Q : ℕ → ZMod b → K) (D D' : ℕ) : Prop where
  dvd : D ∣ D'
  dvd_b : D' ∣ b
  preserves : Preserves c e D Q (D' : ZMod b)
  least : ∀ t ∈ H b D, Preserves c e D Q t → t ∈ H b D'

omit [Field K] [CharZero K] in
/-- The steps reached by the growth rule from `d`. -/
inductive SlabStep (b d c e : ℕ) (Q : ℕ → ZMod b → K) : ℕ → Prop
  | base : SlabStep b d c e Q d
  | succ {D D' : ℕ} : SlabStep b d c e Q D → IsSucc c e Q D D' → SlabStep b d c e Q D'

lemma SlabStep.dvd {Q : ℕ → ZMod b → K} (hd : d ∣ b) {D : ℕ} (h : SlabStep b d c e Q D) :
    d ∣ D ∧ D ∣ b := by
  induction h with
  | base => exact ⟨dvd_rfl, hd⟩
  | succ _ hs ih => exact ⟨ih.1.trans hs.dvd, hs.dvd_b⟩

omit [CharZero K] in
/-- A preserved period propagates to all its multiples. -/
lemma Preserves.of_mem [NeZero b] {Q : ℕ → ZMod b → K} {U E : ℕ} (hUE : U ∣ E)
    (h : Preserves c e U Q (E : ZMod b)) {t : ZMod b} (ht : t ∈ H b E) : Preserves c e U Q t := by
  intro u hu s hs
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ht
  have hE : (E : ZMod b) ∈ H b U := H_mono hUE (AddSubgroup.mem_zmultiples _)
  have step : ∀ n : ℕ, Q u (s + n • (E : ZMod b)) = Q u s := by
    intro n
    induction n with
    | zero => rw [zero_nsmul, add_zero]
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, h u hu _ ?_, ih]
      rintro ⟨h1, h2⟩
      refine hs ⟨h1, ?_⟩
      have := sub_mem h2 (nsmul_mem hE n)
      convert this using 1
      ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [natCast_zsmul]
    exact step n
  · rw [neg_zsmul, natCast_zsmul]
    have hper : (b : ℕ) • (E : ZMod b) = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (NeZero.ne b)
    have hneg : -(n • (E : ZMod b)) = (n * (b - 1)) • (E : ZMod b) := by
      rw [neg_eq_iff_add_eq_zero, ← add_nsmul,
        show n + n * (b - 1) = n * b by
          rw [Nat.mul_sub_one]
          have : n ≤ n * b := Nat.le_mul_of_pos_right _ hb1
          omega,
        mul_nsmul', hper, nsmul_zero]
    rw [hneg]
    exact step _

/-! ### Sums over a class -/

section Class

variable [NeZero b]

omit [CharZero K] in
/-- The class of `s₀` modulo `m`. -/
noncomputable def cls (m : ℕ) (s₀ : ZMod b) : Finset (ZMod b) :=
  open Classical in univ.filter fun s => s - s₀ ∈ H b m

lemma mem_cls {m : ℕ} {s₀ s : ZMod b} : s ∈ cls m s₀ ↔ s - s₀ ∈ H b m := by
  simp [cls]

lemma sum_cls_shift {m : ℕ} {s₀ t : ZMod b} (ht : t ∈ H b m) (f : ZMod b → K) :
    ∑ s ∈ cls m s₀, f (s + t) = ∑ s ∈ cls m s₀, f s := by
  refine Finset.sum_equiv (Equiv.addRight t) (fun s => ?_) (fun s _ => rfl)
  rw [mem_cls, mem_cls, Equiv.coe_addRight]
  constructor
  · intro h
    have := add_mem h ht
    convert this using 1
    ring
  · intro h
    have := sub_mem h ht
    convert this using 1
    ring

lemma cls_nonempty (m : ℕ) (s₀ : ZMod b) : (cls m s₀).Nonempty :=
  ⟨s₀, mem_cls.2 (by rw [sub_self]; exact zero_mem _)⟩

lemma card_cls_ne_zero (m : ℕ) (s₀ : ZMod b) : ((cls m s₀).card : K) ≠ 0 :=
  Nat.cast_ne_zero.2 (cls_nonempty m s₀).card_pos.ne'

/-- The first sum of `eq:positioned-row`, as a function of the start. -/
def firstSum (Q : ℕ → ZMod b → K) (z : ℕ → K) (τ : ℕ → ZMod b) (s : ZMod b) : K :=
  ∑ u ∈ range b, z u * (Q u (s + τ u) - Q u s)

/-- Averaging on a class: if the first sum vanishes on the class of `s₀` modulo `E`, and all shifts
but the `v`-th preserve that class, then the `v`-th increment vanishes at `s₀`. -/
lemma increment_of_class (Q : ℕ → ZMod b → K) (z : ℕ → K) (τ : ℕ → ZMod b) {E v : ℕ}
    (hv : v < b) (hz : z v ≠ 0) {s₀ : ZMod b}
    (hτ : ∀ u < b, u ≠ v → z u ≠ 0 → τ u ∈ H b E)
    (hF : ∀ s, s - s₀ ∈ H b E → firstSum Q z τ s = 0)
    (hconst : ∀ s, s - s₀ ∈ H b E → Q v (s + τ v) - Q v s = Q v (s₀ + τ v) - Q v s₀) :
    Q v (s₀ + τ v) - Q v s₀ = 0 := by
  have h0 : ∑ s ∈ cls E s₀, firstSum Q z τ s = 0 :=
    sum_eq_zero fun s hs => hF s (mem_cls.1 hs)
  unfold firstSum at h0
  rw [sum_comm] at h0
  rw [sum_eq_single_of_mem v (mem_range.2 hv)] at h0
  · rw [← mul_sum, sum_congr rfl fun s hs => hconst s (mem_cls.1 hs), sum_const,
      nsmul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hz
    · exact (mul_eq_zero.1 h).resolve_left (card_cls_ne_zero E s₀)
  · intro u hu huv
    rw [← mul_sum]
    by_cases hzu : z u = 0
    · rw [hzu, zero_mul]
    rw [sum_sub_distrib, sum_cls_shift (hτ u (mem_range.1 hu) huv hzu) (Q u), sub_self, mul_zero]

/-- **Restoring one residue.**  On a class modulo `U`, the increments by a multiple of `U` sum to
zero; if the first sum vanishes outside a single class modulo `E`, the `v`-th increment vanishes
on the whole class. -/
lemma increment_of_restore (Q : ℕ → ZMod b → K) (z : ℕ → K) (τ : ℕ → ZMod b) {U E v : ℕ}
    (hUE : U ∣ E) (hv : v < b) (hz : z v ≠ 0) {s₀ : ZMod b}
    (hτ : ∀ u < b, u ≠ v → z u ≠ 0 → τ u ∈ H b E) (hτv : τ v ∈ H b U)
    (hper : ∀ s, s - s₀ ∈ H b U → ∀ h ∈ H b E, Q v (s + h) = Q v s)
    (hbad : ∀ s t, s - s₀ ∈ H b U → t - s₀ ∈ H b U → firstSum Q z τ s ≠ 0 →
      firstSum Q z τ t ≠ 0 → s - t ∈ H b E) :
    Q v (s₀ + τ v) - Q v s₀ = 0 := by
  set Δ : ZMod b → K := fun s => Q v (s + τ v) - Q v s with hΔ
  have hEU : H b E ≤ H b U := H_mono hUE
  have hconst : ∀ s, s - s₀ ∈ H b U → ∀ t, t - s ∈ H b E → Δ t = Δ s := by
    intro s hs t ht
    have h1 := hper s hs _ ht
    have hs' : s + τ v - s₀ ∈ H b U := by
      have := add_mem hs hτv
      convert this using 1
      ring
    have h2 := hper _ hs' _ ht
    rw [add_sub_cancel] at h1
    rw [show s + τ v + (t - s) = t + τ v by ring] at h2
    simp only [hΔ, h1, h2]
  have good : ∀ s, s - s₀ ∈ H b U → (∀ t, t - s ∈ H b E → firstSum Q z τ t = 0) → Δ s = 0 := by
    intro s hs hF
    exact increment_of_class Q z τ hv hz hτ hF fun t ht => hconst s hs t ht
  change Δ s₀ = 0
  by_cases hex : ∀ t, t - s₀ ∈ H b E → firstSum Q z τ t = 0
  · exact good s₀ (by rw [sub_self]; exact zero_mem _) hex
  push Not at hex
  obtain ⟨t₀, ht₀, hF₀⟩ := hex
  have hzero : ∀ s ∈ cls U s₀, s ∉ cls E s₀ → Δ s = 0 := by
    intro s hs hsE
    rw [mem_cls] at hs hsE
    refine good s hs fun t ht => ?_
    by_contra hFt
    have htU : t - s₀ ∈ H b U := by
      have := add_mem (hEU ht) hs
      convert this using 1
      ring
    have h1 := hbad t t₀ htU (hEU ht₀) hFt hF₀
    refine hsE ?_
    have := add_mem (sub_mem h1 ht) ht₀
    convert this using 1
    ring
  have hsub : cls E s₀ ⊆ cls U s₀ := fun s hs => mem_cls.2 (hEU (mem_cls.1 hs))
  have h0 : ∑ s ∈ cls U s₀, Δ s = 0 := by
    simp only [hΔ, sum_sub_distrib]
    rw [sum_cls_shift hτv (Q v), sub_self]
  rw [← sum_subset hsub hzero] at h0
  rw [sum_congr rfl fun s hs => hconst s₀ (by rw [sub_self]; exact zero_mem _) s (mem_cls.1 hs),
    sum_const, nsmul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (card_cls_ne_zero E s₀)

end Class

omit [CharZero K] in
/-- Each first summand is invariant under `s ↦ c - e - x - k - s`. -/
lemma SlabLists.firstSum_reflect {Q : ℕ → ZMod b → K} (hQ : SlabLists b d c e Q) (z : ℕ → K)
    (x k : ZMod b) {s : ZMod b} (hsr : s ≠ (((c : ℤ) - e : ℤ) : ZMod b)) (hsk : s + k + x ≠ 0) :
    firstSum Q z (fun u => x + k - u) ((((c : ℤ) - e : ℤ) : ZMod b) - x - k - s)
      = firstSum Q z (fun u => x + k - u) s := by
  refine sum_congr rfl fun u hu => ?_
  congr 1
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  set s' : ZMod b := r - x - k - s with hs'
  set τ : ZMod b := x + k - u with hτ
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    have e1 : s' + τ = r - s := by
      rw [hs', hτ, Nat.cast_zero]
      ring
    have e2 : s' = r - (s + τ) := by
      rw [hs', hτ, Nat.cast_zero]
      ring
    rw [e1, e2, hr, hQ.lead_skew, hQ.lead_skew]
    ring
  · have hu' := mem_range.1 hu
    have e1 : s' + τ = r - (u : ZMod b) - s := by
      rw [hs', hτ]
      ring
    have e2 : s' = r - (u : ZMod b) - (s + τ) := by
      rw [hs', hτ]
      ring
    have h1 := hQ.skew u s h0 hu' (fun h => hsr h.2)
    have h2 := hQ.skew u (s + τ) h0 hu' (by
      rintro ⟨hb0, hst⟩
      refine hsk ?_
      have h5 : (r + (u : ZMod b)) = 0 := by
        rw [hr, ← hb0]
        push_cast
        ring
      have h7 : s + τ = r := hst
      rw [hτ] at h7
      linear_combination h7 + h5)
    rw [← hr] at h1 h2
    rw [e1, h1]
    conv_lhs => rw [e2, h2]
    ring

/-! ### The family of compared columns -/

/-- The positioned equation at one column `x + c mod D`, for starts off `-k mod D`
outside the lost arc. The second arms may require responses at other sites. -/
abbrev PositionedSite [NeZero b] (c e D D' : ℕ) (Q : ℕ → ZMod b → K) {ι : Type*}
    (x : ℕ) (resp : ι → ℕ → K) (i : ι) : Prop :=
  ∀ k, 0 < k → k < D → ∃ (μ : ℕ) (z : ℕ → K) (m : ℕ → ZMod b → K),
    ((c % D : ℕ) : ℤ) - e ≤ μ ∧
    (∀ u ≤ k, z u = resp i (k - u)) ∧
    (∀ u < b, k < u → z u ≠ 0 → (D' : ℤ) ∣ (x : ℤ) + k - u) ∧
    (∀ u ≤ k, ∀ s : ZMod b, m u s ≠ 0 →
      (s + (k : ZMod b)).val % D + (-s - (u : ZMod b)).val % D = k - u ∧
      (0 < (s + (k : ZMod b)).val % D → ∃ i', resp i' ((s + (k : ZMod b)).val % D) ≠ 0) ∧
      (0 < (-s - (u : ZMod b)).val % D → ∃ i', resp i' ((-s - (u : ZMod b)).val % D) ≠ 0)) ∧
    (∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
      (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
      0 = firstSum Q z (fun u => (x : ZMod b) + k - u) s
        + ∑ u ∈ range (k + 1),
            m u s * (Q u ((x : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s))

/-- The family of compared columns at a step `D → D'`. The column of site `i` sits at
`x i + c mod D`, and `resp i j` is its response difference at depth `j`. -/
structure RowEquations [NeZero b] (c e D D' : ℕ) (Q : ℕ → ZMod b → K) {ι : Type*} (x : ι → ℕ)
    (resp : ι → ℕ → K) : Prop where
  column : ∀ i, D ∣ x i
  private_col : ∀ i, (((c : ℤ) - (c % D : ℕ) - x i : ℤ) : ZMod b) ≠ 0
  eqn : ∀ i, PositionedSite c e D D' Q (x i) resp i

/-! ### The two losses -/

/-- A start lost together with its reflection sits strictly inside both blanks. -/
lemma double_loss [NeZero b] {D μ k x j j' : ℕ} (hDb : D ∣ b) (heD : e < D) (hk : k < D)
    (hx : D ∣ x) (hμ : ((c % D : ℕ) : ℤ) - e ≤ μ)
    (hA : (((c : ℤ) - (c % D : ℕ) - x : ℤ) : ZMod b) ≠ 0)
    (hj : j + μ ≤ k) (hj' : j' + μ ≤ k) {s : ZMod b}
    (hs : s = ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b))
    (hr : (((c : ℤ) - e : ℤ) : ZMod b) - x - k - s
      = ((((c % D : ℕ) : ℤ) - e - k + j' : ℤ) : ZMod b)) :
    ∃ i m : ℕ, i + c % D + 1 ≤ e ∧ 1 ≤ m ∧ m + c % D ≤ e ∧
      s = -(D : ZMod b) - i ∧ s + k = -(m : ZMod b) := by
  set ρ := c % D with hρ
  have hρD : ρ < D := Nat.mod_lt _ (by omega)
  have hcρ : (D : ℤ) ∣ (c : ℤ) - ρ := by
    refine ⟨(c / D : ℕ), ?_⟩
    have := Nat.div_add_mod c D
    rw [← hρ] at this
    push_cast
    exact_mod_cast (by omega : (c : ℤ) - ρ = (D : ℤ) * ((c / D : ℕ) : ℤ))
  have hbpos : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  -- the column as an integer in `(0, b)`
  set A : ℤ := ((c : ℤ) - ρ - x) % b with hAdef
  have hAcast : ((A : ℤ) : ZMod b) = (((c : ℤ) - ρ - x : ℤ) : ZMod b) := by
    rw [hAdef, ZMod.intCast_mod]
  have hA0 : 0 ≤ A := Int.emod_nonneg _ hbpos.ne'
  have hAb : A < b := Int.emod_lt_of_pos _ hbpos
  have hAne : A ≠ 0 := fun h => hA (by rw [← hAcast, h, Int.cast_zero])
  have hDbZ : (D : ℤ) ∣ b := Int.natCast_dvd_natCast.2 hDb
  have hDA : (D : ℤ) ∣ A := by
    rw [hAdef, Int.emod_def]
    exact dvd_sub (dvd_sub hcρ (Int.natCast_dvd_natCast.2 hx)) (hDbZ.mul_right _)
  have hDA' : (D : ℤ) ≤ A := Int.le_of_dvd (by omega) hDA
  have hcong : (((A - (ρ - e - k + j + j') : ℤ)) : ZMod b) = 0 := by
    have hA' := hAcast
    rw [hs] at hr
    push_cast at hr hA' ⊢
    linear_combination hA' + hr
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcong
  obtain ⟨q, hq⟩ := hcong
  have hq1 : q = 1 := by
    have h1 : 0 < (b : ℤ) * q := by
      by_contra h
      have h2 : A ≤ (ρ : ℤ) - e - k + j + j' := by omega
      omega
    have h2 : (b : ℤ) * q < 2 * b := by
      have h2D : (D : ℤ) * 2 ≤ b := by
        obtain ⟨t, ht⟩ := hDbZ
        have h1 : (D : ℤ) * 1 < D * t := by omega
        have h2 : 1 < t := lt_of_mul_lt_mul_left h1 (by omega)
        rw [ht]
        exact mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have h3 : 0 < q := pos_of_mul_pos_right h1 hbpos.le
    have h4 : q < 2 := lt_of_mul_lt_mul_left (by rw [mul_comm (b : ℤ) 2]; exact h2) hbpos.le
    omega
  subst hq1
  rw [mul_one] at hq
  -- hence `A = b - D`
  have hAD : A = b - D := by
    have h1 : (D : ℤ) ∣ (b : ℤ) - A := dvd_sub hDbZ hDA
    have h2 : (b : ℤ) - A ≤ e + k - ρ := by omega
    have h3 : (D : ℤ) ≤ (b : ℤ) - A := Int.le_of_dvd (by omega) h1
    obtain ⟨t, ht⟩ := h1
    have h4 : (b : ℤ) - A < (D : ℤ) * 2 := by omega
    have h5 : t < 2 := lt_of_mul_lt_mul_left (ht ▸ h4) (by omega)
    have h6 : 0 < t := pos_of_mul_pos_right (by omega : 0 < (D : ℤ) * t) (by omega)
    have : t = 1 := by omega
    subst this
    omega
  have hsum : (D : ℤ) + j + j' + ρ = e + k := by omega
  refine ⟨e + k - ρ - j - D, e - ρ - j, by omega, by omega, by omega, ?_, ?_⟩
  · have h : (((ρ : ℤ) - e - k + j : ℤ)) = -(D : ℤ) - ((e + k - ρ - j - D : ℕ) : ℤ) := by omega
    rw [hs, h]
    push_cast
    ring
  · have h : (((ρ : ℤ) - e - k + j : ℤ)) + k = -((e - ρ - j : ℕ) : ℤ) := by omega
    have := congrArg (fun n : ℤ => (n : ZMod b)) h
    push_cast at this hs ⊢
    linear_combination hs + this

/-- A start lost together with its reflection. -/
def DoubleLoss (b c e D : ℕ) (s : ZMod b) (k : ℕ) : Prop :=
  ∃ i m : ℕ, i + c % D + 1 ≤ e ∧ 1 ≤ m ∧ m + c % D ≤ e ∧
    s = -(D : ZMod b) - i ∧ s + k = -(m : ZMod b)

lemma DoubleLoss.off_private [NeZero b] {D k d : ℕ} {s : ZMod b} (h : DoubleLoss b c e D s k)
    (hd : d ∣ b) (hed : e < d) : s + k ∉ H b d := by
  obtain ⟨i, m, hi, hm, hme, -, hsk⟩ := h
  rw [hsk, neg_mem_iff, mem_H_nat hd]
  intro h
  have := Nat.le_of_dvd hm h
  omega

lemma DoubleLoss.off_row [NeZero b] {D k d : ℕ} {s : ZMod b} (h : DoubleLoss b c e D s k)
    (hd : d ∣ b) (hdD : d ∣ D) (hed : e < d) : s - (((c : ℤ) - e : ℤ) : ZMod b) ∉ H b d := by
  obtain ⟨i, m, hi, -, -, hs, -⟩ := h
  have hρ := Nat.div_add_mod c D
  have hq : (((e - c % D - i : ℕ) : ℤ)) = (e : ℤ) - (c % D : ℕ) - i := by omega
  have h1 : s - (((c : ℤ) - e : ℤ) : ZMod b)
      = ((e - c % D - i : ℕ) : ZMod b) - ((D : ZMod b) * ((c / D : ℕ) + 1)) := by
    have hc : (c : ZMod b) = (D : ZMod b) * (c / D : ℕ) + (c % D : ℕ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, hρ]
    have he : ((e - c % D - i : ℕ) : ZMod b) = e - (c % D : ℕ) - i := by
      have := congrArg (fun n : ℤ => (n : ZMod b)) hq
      simpa only [Int.cast_sub, Int.cast_natCast] using this
    rw [he, hs]
    push_cast
    linear_combination -hc
  intro hmem
  rw [h1] at hmem
  have h2 : ((D : ZMod b) * ((c / D : ℕ) + 1)) ∈ H b d := by
    have h3 : (D : ZMod b) ∈ H b d := by
      rw [mem_H_nat hd]
      exact hdD
    have := nsmul_mem h3 (c / D + 1)
    rwa [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one] at this
  have h4 := add_mem hmem h2
  rw [sub_add_cancel, mem_H_nat hd] at h4
  have := Nat.le_of_dvd (by omega) h4
  omega

/-- Two doubly lost starts in one class modulo `d` coincide. -/
lemma DoubleLoss.unique [NeZero b] {D k d : ℕ} {s t : ZMod b} (hs : DoubleLoss b c e D s k)
    (ht : DoubleLoss b c e D t k) (hd : d ∣ b) (hed : e < d) (h : s - t ∈ H b d) : s = t := by
  obtain ⟨i, m, hi, -, -, hs, -⟩ := hs
  obtain ⟨i', m', hi', -, -, ht, -⟩ := ht
  have h1 : (((i' : ℤ) - i : ℤ) : ZMod b) = s - t := by
    rw [hs, ht]
    push_cast
    ring
  rw [← h1, mem_H hd] at h
  have h2 : (i' : ℤ) - i = 0 :=
    Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
  obtain rfl : i = i' := by omega
  rw [hs, ht]

/-! ### The lemma -/

variable {Q : ℕ → ZMod b → K} {ι : Type*} {x : ι → ℕ} {resp : ι → ℕ → K} {D D' : ℕ}

omit [CharZero K] in
/-- The common part of the leading and later tests.  `l` is the least family offset off `E`, lying
on `U`, and `v < U` is a grade.  With `k = l + v` all shifts of `eq:positioned-row` but the `v`-th
lie on `E`, and the first sum vanishes off the two exceptional classes and the doubly lost
starts. -/
lemma offset_test [NeZero b] (hQ : SlabLists b d c e Q)
    (hD : d ∣ D) (hDb : D ∣ b) (hDD' : D ∣ D')
    {U E l v Kc : ℕ} (hUE : U ∣ E) (hED : E ∣ D) (hUl : U ∣ l) (hEl : ¬E ∣ l)
    (hv : v < U) (hlK : l + v < Kc) (KD : Kc ≤ D) (hUD : U ∣ D) {i : ι} (hil : resp i l ≠ 0)
    (xd : D ∣ x i) (xp : (((c : ℤ) - (c % D : ℕ) - x i : ℤ) : ZMod b) ≠ 0)
    (eqn : PositionedSite c e D D' Q (x i) resp i)
    (conf : ∀ i' j, 0 < j → j < Kc → resp i' j ≠ 0 → U ∣ j)
    (least : ∀ i' j, 0 < j → j < Kc → resp i' j ≠ 0 → ¬E ∣ j → l ≤ j)
    (hper : 0 < v → Preserves c e U Q (E : ZMod b)) :
    ∃ z : ℕ → K, z v ≠ 0 ∧
      (∀ u < b, u ≠ v → z u ≠ 0 → (x i : ZMod b) + (l + v : ℕ) - u ∈ H b E) ∧
      (∀ s : ZMod b, s + (l + v : ℕ) ∉ H b E → s - (((c : ℤ) - e : ℤ) : ZMod b) ∉ H b E →
        (0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧
            s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b U)) →
        firstSum Q z (fun u => (x i : ZMod b) + (l + v : ℕ) - u) s ≠ 0 →
        DoubleLoss b c e D s (l + v)) := by
  have hlD : l + v < D := by omega
  have hDpos : 0 < D := by omega
  have hEb : E ∣ b := hED.trans hDb
  have hUb : U ∣ b := hUD.trans hDb
  have hEU : H b E ≤ H b U := H_mono hUE
  have hDE : H b D ≤ H b E := H_mono hED
  have hbpos : 0 < b := hQ.b_pos
  have hDleb : D ≤ b := Nat.le_of_dvd hbpos hDb
  have heD : e < D := lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd hDpos hD)
  have hl0 : 0 < l := Nat.pos_of_ne_zero fun h => hEl (h ▸ dvd_zero _)
  set k := l + v with hk
  have hk0 : 0 < k := by omega
  have hvk : v ≤ k := by omega
  have hvb : v < b := by omega
  have hxD : (x i : ZMod b) ∈ H b D := by
    rw [mem_H_nat hDb]
    exact xd
  have hxE : (x i : ZMod b) ∈ H b E := hDE hxD
  obtain ⟨μ, z, m, hμ, hz, hzhi, hm, heq⟩ := eqn k hk0 hlD
  have hzv : z v = resp i l := by rw [hz v hvk, show k - v = l by omega]
  -- every family offset on `E` or equal to `l`, among those `≤ k`
  have off : ∀ j ≤ k, resp i j ≠ 0 → j ≠ l → E ∣ j := by
    intro j hj hne hjl
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact dvd_zero _
    by_contra hEj
    have h1 := conf i j hj0 (by omega) hne
    have h2 := least i j hj0 (by omega) hne hEj
    have h3 : U ∣ j - l := Nat.dvd_sub h1 hUl
    have := Nat.le_of_dvd (by omega) h3
    omega
  have shifts : ∀ u < b, u ≠ v → z u ≠ 0 → (x i : ZMod b) + (k : ZMod b) - u ∈ H b E := by
    intro u hu huv hzu
    have hcast : (x i : ZMod b) + (k : ZMod b) - u = (((x i : ℤ) + k - u : ℤ) : ZMod b) := by
      push_cast
      ring
    rw [hcast, mem_H hEb]
    by_cases huk : u ≤ k
    · rw [hz u huk] at hzu
      have h1 := off (k - u) (by omega) hzu (by omega)
      have h2 : E ∣ x i := hED.trans xd
      have h3 := Int.natCast_dvd_natCast.2 (dvd_add h2 h1)
      rwa [Nat.cast_add, Nat.cast_sub huk, ← add_sub_assoc] at h3
    · exact (Int.natCast_dvd_natCast.2 (hED.trans hDD')).trans (hzhi u hu (by omega) hzu)
  refine ⟨z, hzv ▸ hil, shifts, ?_⟩
  -- the second sum vanishes off the exceptional classes
  have second : ∀ s : ZMod b, s + (k : ZMod b) ∉ H b E →
      (0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s - (((c : ℤ) - e : ℤ) : ZMod b) ∈ H b U)) →
      ∑ u ∈ range (k + 1),
        m u s * (Q u ((x i : ZMod b) + ((c % D : ℕ) : ZMod b) - e) + Q u s) = 0 := by
    intro s hsk hadm
    refine sum_eq_zero fun u hu => ?_
    have huk : u ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hu)
    by_cases hmu : m u s = 0
    · rw [hmu, zero_mul]
    obtain ⟨hab, ha, hb'⟩ := hm u huk s hmu
    set α := (s + (k : ZMod b)).val % D with hα
    set β := (-s - (u : ZMod b)).val % D with hβ
    have hαD : α < D := Nat.mod_lt _ hDpos
    have hβD : β < D := Nat.mod_lt _ hDpos
    have hαs : s + (k : ZMod b) - (α : ZMod b) ∈ H b D := sub_val_mod_mem D _
    have hβs : -s - (u : ZMod b) - (β : ZMod b) ∈ H b D := sub_val_mod_mem D _
    have hEα : ¬E ∣ α := by
      intro h
      refine hsk ?_
      have h1 : (α : ZMod b) ∈ H b E := (mem_H_nat hEb α).2 h
      have := add_mem (hDE hαs) h1
      rwa [sub_add_cancel] at this
    have hα0 : 0 < α := Nat.pos_of_ne_zero fun h => hEα (h ▸ dvd_zero _)
    obtain ⟨i₁, hi₁⟩ := ha hα0
    have hUα := conf i₁ α hα0 (by omega) hi₁
    have hlα := least i₁ α hα0 (by omega) hi₁ hEα
    have huv : u ≤ v := by omega
    have huv' : u = v := by
      by_contra hne
      have hUβ : ¬U ∣ β := by
        intro h
        have h1 : U ∣ α - l := Nat.dvd_sub hUα hUl
        have h2 : U ∣ v - u := by
          have h3 : v - u = (α - l) + β := by omega
          rw [h3]
          exact dvd_add h1 h
        have := Nat.le_of_dvd (by omega) h2
        omega
      have hβ0 : 0 < β := Nat.pos_of_ne_zero fun h => hUβ (h ▸ dvd_zero _)
      obtain ⟨i₂, hi₂⟩ := hb' hβ0
      exact hUβ (conf i₂ β hβ0 (by omega) hi₂)
    subst huv'
    have hαl : α = l := by omega
    have hβ0 : β = 0 := by omega
    rw [hβ0, Nat.cast_zero, sub_zero] at hβs
    have hsv : s + (u : ZMod b) ∈ H b D := by
      have := neg_mem hβs
      convert this using 1
      ring
    -- the factor `Q v J' + Q v s` vanishes
    set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
    set J : ZMod b := (x i : ZMod b) + ((c % D : ℕ) : ZMod b) - e with hJ
    have hJr : J - r ∈ H b D := by
      have hc : (c : ZMod b) = (D : ZMod b) * (c / D : ℕ) + (c % D : ℕ) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
      have h1 : J - r = (x i : ZMod b) - (c / D) • (D : ZMod b) := by
        rw [nsmul_eq_mul, hJ, hr]
        push_cast
        linear_combination -hc
      rw [h1]
      exact sub_mem hxD (nsmul_mem (AddSubgroup.mem_zmultiples _) _)
    have hdiff : r - (u : ZMod b) - J - s ∈ H b D := by
      have := neg_mem (add_mem hsv hJr)
      convert this using 1
      ring
    have key : Q u J + Q u s = 0 := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0
        rw [Nat.cast_zero, sub_zero] at hdiff
        have h2 := hQ.lead_mem (H_mono hD hdiff) s
        rw [add_sub_cancel] at h2
        rw [← h2, hr, hQ.lead_skew, add_neg_cancel]
      · have hP := hper h0
        have hadm' := hadm h0
        have h2 : Q u (s + (r - (u : ZMod b) - J - s)) = Q u s :=
          (hP.of_mem hUE (hDE hdiff)) u hv s hadm'
        rw [add_sub_cancel] at h2
        have h3 : Q u (r - (u : ZMod b) - J) = -Q u J := by
          refine hQ.skew u J h0 hvb ?_
          rintro ⟨hb0, hJeq⟩
          have h4 : (U : ℤ) ∣ (c : ℤ) - e + u := by
            rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hb0
            exact (Int.natCast_dvd_natCast.2 hUb).trans hb0
          refine hadm' ⟨h4, H_mono hUD ?_⟩
          have h5 : (r + (u : ZMod b)) = 0 := by
            rw [hr, ← hb0]
            push_cast
            ring
          have h6 : s - r = s + (u : ZMod b) := by
            have : r = -(u : ZMod b) := eq_neg_of_add_eq_zero_left h5
            rw [this, sub_neg_eq_add]
          rw [h6]
          exact hsv
        rw [← h2, h3, add_neg_cancel]
    rw [key, mul_zero]
  -- reflection of the first sum
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  intro s hsk hsr hadm hF
  set s' : ZMod b := r - (x i : ZMod b) - k - s with hs'
  have hs'k : s' + (k : ZMod b) ∉ H b E := by
    intro h
    refine hsr ?_
    have := neg_mem (add_mem h hxE)
    convert this using 1
    rw [hs']
    ring
  have hs'r : s' - r ∉ H b E := by
    intro h
    refine hsk ?_
    have := neg_mem (add_mem h hxE)
    convert this using 1
    rw [hs']
    ring
  have hadm' : 0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s' - r ∈ H b U) := by
    rintro h0 ⟨h1, h2⟩
    refine hadm h0 ⟨h1, ?_⟩
    have hrk : r + (k : ZMod b) ∈ H b U := by
      have h3 : r + (v : ZMod b) ∈ H b U := by
        have := (mem_H (b := b) hUb _).2 h1
        rw [hr]
        push_cast at this ⊢
        exact this
      have h4 : (l : ZMod b) ∈ H b U := (mem_H_nat hUb l).2 hUl
      have := add_mem h3 h4
      convert this using 1
      rw [hk]
      push_cast
      ring
    have := neg_mem (add_mem (add_mem h2 (hEU hxE)) hrk)
    convert this using 1
    rw [hs']
    ring
  have hrefl : firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s'
      = firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s := by
    refine hQ.firstSum_reflect z _ _ (fun h => hsr (by rw [← hr] at h; rw [h, sub_self]
                                                       exact zero_mem _)) (fun h => hsk ?_)
    have : s + (k : ZMod b) = -(x i : ZMod b) := by linear_combination h
    rw [this]
    exact neg_mem hxE
  -- an unlost start annihilates the first sum
  have unlost : ∀ y : ZMod b, y + (k : ZMod b) ∉ H b E →
      (0 < v → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ y - r ∈ H b U)) →
      (∀ j, j + μ ≤ k → y ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
      firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) y = 0 := by
    intro y hy hya hyl
    have h := heq y (fun h => hy (hDE h)) hyl
    rw [second y hy hya, add_zero] at h
    exact h.symm
  obtain ⟨j, hj, hsj⟩ : ∃ j, j + μ ≤ k ∧ s = ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b) := by
    by_contra h
    exact hF (unlost s hsk hadm fun j hj hs => h ⟨j, hj, hs⟩)
  obtain ⟨j', hj', hsj'⟩ : ∃ j', j' + μ ≤ k ∧
      s' = ((((c % D : ℕ) : ℤ) - e - k + j' : ℤ) : ZMod b) := by
    by_contra h
    exact hF (hrefl ▸ unlost s' hs'k hadm' fun j' hj' hs => h ⟨j', hj', hs⟩)
  exact double_loss hDb heD hlD xd hμ xp hj hj' hsj hsj'

/-- At a doubly lost start both leading values are blank. -/
lemma DoubleLoss.lead_zero [NeZero b] (hQ : SlabLists b d c e Q) (hD : d ∣ D) {k : ℕ}
    {s : ZMod b} (h : DoubleLoss b c e D s k) : Q 0 s = 0 ∧ Q 0 (s + k) = 0 := by
  obtain ⟨i, m, hi, hm, hme, hs, hsk⟩ := h
  refine ⟨?_, by rw [hsk]; exact hQ.blank_low m hm (by omega)⟩
  have hDm : (D : ZMod b) ∈ H b d := (mem_H_nat hQ.d_dvd D).2 hD
  have h1 : Q 0 s = Q 0 (-(i : ZMod b)) := by
    rw [hs, sub_eq_add_neg, add_comm]
    exact hQ.lead_mem (neg_mem hDm) _
  have hc : (c : ZMod b) = (D : ZMod b) * (c / D : ℕ) + (c % D : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have hmem : (D : ZMod b) * (c / D : ℕ) ∈ H b d := by
    have := nsmul_mem hDm (c / D)
    rwa [nsmul_eq_mul, mul_comm] at this
  have hq : ((e - c % D - i : ℕ) : ZMod b) = e - (c % D : ℕ) - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have h2 : (((c : ℤ) - e : ℤ) : ZMod b) + ((e - c % D - i : ℕ) : ZMod b)
      = -(i : ZMod b) + (D : ZMod b) * (c / D : ℕ) := by
    rw [hq]
    push_cast
    linear_combination hc
  rw [h1, ← hQ.lead_mem hmem, ← h2]
  exact hQ.blank_high _ (by omega) (by omega)

/-- **Confinement.**  Every nonzero response offset strictly between `0` and `D` is a multiple of
every step `U ∣ D`. -/
private lemma confine [NeZero b] (hQ : SlabLists b d c e Q) (hE : RowEquations c e D D' Q x resp)
    (hdD : d ∣ D) (hDb : D ∣ b) (hDD' : D ∣ D') {U : ℕ} (hU : SlabStep b d c e Q U) :
    U ∣ D → ∀ i j, 0 < j → j < D → resp i j ≠ 0 → U ∣ j := by
  classical
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDb hQ.b_pos
  have hxD : ∀ i, (x i : ZMod b) ∈ H b D := fun i => (mem_H_nat hDb _).2 (hE.column i)
  induction hU with
  | base =>
    intro _ i j hj hjD hne
    by_contra hdj
    have hex : ∃ l, 0 < l ∧ l < D ∧ ¬d ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨j, hj, hjD, hdj, i, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlD, hdl, i₀, hi₀⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlD hdl hi₀
    obtain ⟨z, hz, shifts, bad⟩ := offset_test (U := 1) (E := d) (l := l) (v := 0) (Kc := D)
      hQ hdD hDb hDD' (one_dvd _) hdD (one_dvd _) hdl one_pos (by simpa using hlD) le_rfl
      (one_dvd _) hi₀ (hE.column i₀) (hE.private_col i₀) (hE.eqn i₀)
      (fun _ _ _ _ _ => one_dvd _)
      (fun i' j' hj' hj'D hne' hdj' => hl ▸ Nat.find_min' hex ⟨hj', hj'D, hdj', i', hne'⟩)
      (fun h => absurd h (lt_irrefl _))
    simp only [Nat.add_zero] at shifts bad
    set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
    set Δ : ZMod b → K := fun s => Q 0 (s + l) - Q 0 s with hΔ
    have hper : ∀ t ∈ H b d, ∀ s, Δ (s + t) = Δ s := by
      intro t ht s
      simp only [hΔ]
      rw [add_right_comm, hQ.lead_mem ht, hQ.lead_mem ht]
    have hconst : ∀ s t, s - t ∈ H b d → Δ s = Δ t := by
      intro s t h
      have := hper _ h t
      rwa [add_sub_cancel] at this
    have hxd : (x i₀ : ZMod b) ∈ H b d := H_mono hdD (hxD i₀)
    have hτΔ : ∀ s, Q 0 (s + ((x i₀ : ZMod b) + (l : ZMod b) - (0 : ℕ))) - Q 0 s = Δ s := by
      intro s
      simp only [hΔ]
      rw [Nat.cast_zero, sub_zero, add_comm (x i₀ : ZMod b), ← add_assoc, hQ.lead_mem hxd]
    have generic : ∀ s, s + (l : ZMod b) ∉ H b d → s - r ∉ H b d → Δ s = 0 := by
      intro s hsl hsr
      by_cases hex' : ∃ t, t - s ∈ H b d ∧
          firstSum Q z (fun u => (x i₀ : ZMod b) + (l : ZMod b) - u) t ≠ 0
      · obtain ⟨t, ht, hF⟩ := hex'
        have htl : t + (l : ZMod b) ∉ H b d := fun h => hsl (by
          have := sub_mem h ht
          convert this using 1
          ring)
        have htr : t - r ∉ H b d := fun h => hsr (by
          have := sub_mem h ht
          convert this using 1
          ring)
        obtain ⟨h1, h2⟩ := (bad t htl htr (fun h => absurd h (lt_irrefl _)) hF).lead_zero hQ hdD
        rw [hconst s t (by have := neg_mem ht; rwa [neg_sub] at this)]
        simp only [hΔ, h1, h2, sub_self]
      · push Not at hex'
        have := increment_of_class Q z (fun u => (x i₀ : ZMod b) + (l : ZMod b) - u) (E := d)
          (v := 0) (s₀ := s) hQ.b_pos hz shifts hex' (fun t ht => by
            simp only [hτΔ]
            exact hconst t s ht)
        simpa only [hτΔ] using this
    -- the two exceptional classes
    have hs₂ : Δ r = Δ (-(l : ZMod b)) := by
      have h1 := hQ.lead_skew (-(l : ZMod b))
      have h2 := hQ.lead_skew 0
      rw [← hr, sub_neg_eq_add] at h1
      rw [← hr, sub_zero] at h2
      simp only [hΔ, neg_add_cancel, h1, h2]
      ring
    have hzero : Δ (-(l : ZMod b)) = 0 := by
      set A := cls d (-(l : ZMod b)) ∪ cls d r with hA
      have hAconst : ∀ s ∈ A, Δ s = Δ (-(l : ZMod b)) := by
        intro s hs
        rcases mem_union.1 hs with h | h
        · exact hconst _ _ (mem_cls.1 h)
        · rw [← hs₂]
          exact hconst _ _ (mem_cls.1 h)
      have hout : ∀ s ∈ univ, s ∉ A → Δ s = 0 := by
        intro s _ hs
        rw [hA, mem_union, not_or, mem_cls, mem_cls, sub_neg_eq_add] at hs
        exact generic s hs.1 hs.2
      have h0 : ∑ s, Δ s = 0 := by
        simp only [hΔ, sum_sub_distrib]
        rw [sub_eq_zero]
        exact Equiv.sum_comp (Equiv.addRight (l : ZMod b)) (Q 0)
      rw [← sum_subset (subset_univ A) hout, sum_congr rfl hAconst, sum_const,
        nsmul_eq_mul] at h0
      refine (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (card_pos.2 ?_).ne')
      exact (cls_nonempty d _).mono subset_union_left
    refine hdl (hQ.lead_least l fun s => sub_eq_zero.1 (show Δ s = 0 from ?_))
    by_cases h1 : s + (l : ZMod b) ∈ H b d
    · rw [hconst s (-(l : ZMod b)) (by rwa [sub_neg_eq_add]), hzero]
    by_cases h2 : s - r ∈ H b d
    · rw [hconst s r h2, hs₂, hzero]
    exact generic s h1 h2
  | @succ U E hUstep hs ih =>
    intro hED i j hj hjD hne
    have hUE : U ∣ E := hs.dvd
    have hUD : U ∣ D := hUE.trans hED
    have conf := ih hUD
    have hdU : d ∣ U := (hUstep.dvd hQ.d_dvd).1
    have hUb : U ∣ b := hUD.trans hDb
    by_contra hEj
    have hex : ∃ l, 0 < l ∧ l < D ∧ ¬E ∣ l ∧ ∃ i, resp i l ≠ 0 := ⟨j, hj, hjD, hEj, i, hne⟩
    set l := Nat.find hex with hl
    obtain ⟨hl0, hlD, hEl, i₀, hi₀⟩ := Nat.find_spec hex
    rw [← hl] at hl0 hlD hEl hi₀
    have hUl : U ∣ l := conf i₀ l hl0 hlD hi₀
    have hlU : (l : ZMod b) ∈ H b U := (mem_H_nat hUb l).2 hUl
    refine hEl ((mem_H_nat hs.dvd_b l).1 (hs.least _ hlU fun v hv s₀ hadm => ?_))
    rcases Nat.eq_zero_or_pos v with rfl | hv0
    · exact hQ.lead_mem (H_mono hdU hlU) s₀
    have hlvD : l + v < D := by
      have h1 : U ∣ D - l := Nat.dvd_sub hUD hUl
      have := Nat.le_of_dvd (by omega) h1
      omega
    obtain ⟨z, hz, shifts, bad⟩ := offset_test (U := U) (E := E) (l := l) (v := v) (Kc := D)
      hQ hdD hDb hDD' hUE hED hUl hEl hv hlvD le_rfl hUD hi₀
      (hE.column i₀) (hE.private_col i₀) (hE.eqn i₀) conf
      (fun i' j' hj' hj'D hne' hEj' => hl ▸ Nat.find_min' hex ⟨hj', hj'D, hEj', i', hne'⟩)
      (fun _ => hs.preserves)
    set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
    have hvb : v < b := lt_of_lt_of_le hv (Nat.le_of_dvd hQ.b_pos hUb)
    have hEU : H b E ≤ H b U := H_mono hUE
    have hUd : H b U ≤ H b d := H_mono hdU
    have hxE : (x i₀ : ZMod b) ∈ H b E := H_mono hED (hxD i₀)
    have hτv : (x i₀ : ZMod b) + ((l + v : ℕ) : ZMod b) - v = x i₀ + l := by
      push_cast
      ring
    have adm : ∀ s, s - s₀ ∈ H b U → ¬((U : ℤ) ∣ (c : ℤ) - e + v ∧ s - r ∈ H b U) := by
      rintro s hs' ⟨h1, h2⟩
      refine hadm ⟨h1, ?_⟩
      have := sub_mem h2 hs'
      convert this using 1
      rw [hr]
      ring
    have hres := increment_of_restore Q z
      (fun u => (x i₀ : ZMod b) + ((l + v : ℕ) : ZMod b) - u) (E := E) (v := v) (s₀ := s₀)
      hUE hvb hz shifts
      (by rw [hτv]; exact add_mem (hEU hxE) hlU)
      (fun s hs' h hh => (hs.preserves.of_mem hUE hh) v hv s (adm s hs'))
      (by
        intro s t hsU htU hFs hFt
        have hstU : s - t ∈ H b U := by
          have := sub_mem hsU htU
          convert this using 1
          ring
        have cases : ∀ y, y - s₀ ∈ H b U →
            firstSum Q z (fun u => (x i₀ : ZMod b) + ((l + v : ℕ) : ZMod b) - u) y ≠ 0 →
            y + ((l + v : ℕ) : ZMod b) ∈ H b E ∨ y - r ∈ H b E ∨ DoubleLoss b c e D y (l + v) := by
          intro y hy hF
          by_cases h1 : y + ((l + v : ℕ) : ZMod b) ∈ H b E
          · exact Or.inl h1
          by_cases h2 : y - r ∈ H b E
          · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (bad y h1 h2 (fun _ => adm y hy) hF))
        -- the classes of `-k` and of `c - e` cannot both meet an admitted class
        have kr : ∀ p q, p - s₀ ∈ H b U → p - q ∈ H b U →
            p + ((l + v : ℕ) : ZMod b) ∈ H b E → q - r ∈ H b E → False := by
          intro p q hp hpq h1 h2
          have hrk : r + ((l + v : ℕ) : ZMod b) ∈ H b U := by
            have := sub_mem (sub_mem (hEU h1) hpq) (hEU h2)
            convert this using 1
            ring
          have hrv : r + (v : ZMod b) ∈ H b U := by
            have := sub_mem hrk hlU
            convert this using 1
            push_cast
            ring
          refine adm p hp ⟨(mem_H hUb _).1 ?_, ?_⟩
          · rw [hr] at hrv
            push_cast at hrv ⊢
            exact hrv
          · have := sub_mem (hEU h1) hrk
            convert this using 1
            ring
        have hts : t - s ∈ H b U := by
          have := neg_mem hstU
          rwa [neg_sub] at this
        have kd : ∀ p q, p - q ∈ H b U → p + ((l + v : ℕ) : ZMod b) ∈ H b E →
            DoubleLoss b c e D q (l + v) → False := by
          intro p q hpq h1 h2
          refine h2.off_private hQ.d_dvd hQ.e_lt (hUd ?_)
          have := sub_mem (hEU h1) hpq
          convert this using 1
          ring
        have rd : ∀ p q, p - q ∈ H b U → p - r ∈ H b E → DoubleLoss b c e D q (l + v) → False := by
          intro p q hpq h1 h2
          refine h2.off_row hQ.d_dvd hdD hQ.e_lt (hUd ?_)
          have := sub_mem (hEU h1) hpq
          convert this using 1
          rw [hr]
          ring
        rcases cases s hsU hFs with h1 | h1 | h1 <;> rcases cases t htU hFt with h2 | h2 | h2
        · have := sub_mem h1 h2
          convert this using 1
          ring
        · exact (kr s t hsU hstU h1 h2).elim
        · exact (kd s t hstU h1 h2).elim
        · exact (kr t s htU hts h2 h1).elim
        · have := sub_mem h1 h2
          convert this using 1
          ring
        · exact (rd s t hstU h1 h2).elim
        · exact (kd t s hts h2 h1).elim
        · exact (rd t s hts h2 h1).elim
        · rw [h1.unique h2 hQ.d_dvd hQ.e_lt (hUd hstU), sub_self]
          exact zero_mem _)
    rw [hτv, add_comm (x i₀ : ZMod b), ← add_assoc,
      (hs.preserves.of_mem hUE hxE) v hv (s₀ + l) (adm _ (by rwa [add_sub_cancel_left])),
      sub_eq_zero] at hres
    exact hres

/-- **`lem:positioned-row`.**  At a step `D → D'` every response offset `0 < j < D` vanishes, and a
nonzero response at offset `0` requires `D' ∣ x`. -/
theorem positioned_row [NeZero b] (hQ : SlabLists b d c e Q) (hD : SlabStep b d c e Q D)
    (hs : IsSucc c e Q D D') (hE : RowEquations c e D D' Q x resp) :
    (∀ i j, 0 < j → j < D → resp i j = 0) ∧ ∀ i, resp i 0 ≠ 0 → D' ∣ x i := by
  obtain ⟨hdD, hDb⟩ := hD.dvd hQ.d_dvd
  have hDD' := hs.dvd
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hDb hQ.b_pos
  have part1 : ∀ i j, 0 < j → j < D → resp i j = 0 := by
    intro i j hj hjD
    by_contra hne
    have := Nat.le_of_dvd hj (confine hQ hE hdD hDb hDD' hD dvd_rfl i j hj hjD hne)
    omega
  refine ⟨part1, fun i hi => ?_⟩
  by_contra hD'x
  have hxD : (x i : ZMod b) ∈ H b D := (mem_H_nat hDb _).2 (hE.column i)
  refine hD'x ((mem_H_nat hs.dvd_b _).1 (hs.least _ hxD fun k hkD s₀ hadm => ?_))
  have hxd : (x i : ZMod b) ∈ H b d := H_mono hdD hxD
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact hQ.lead_mem hxd s₀
  have heD : e < D := lt_of_lt_of_le hQ.e_lt (Nat.le_of_dvd hDpos hdD)
  have hkb : k < b := lt_of_lt_of_le hkD (Nat.le_of_dvd hQ.b_pos hDb)
  obtain ⟨μ, z, m, hμ, hz, hzhi, hm, heq⟩ := hE.eqn i k hk0 hkD
  set r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b) with hr
  have hzk : z k ≠ 0 := by rw [hz k le_rfl, Nat.sub_self]; exact hi
  have shifts : ∀ u < b, u ≠ k → z u ≠ 0 → (x i : ZMod b) + (k : ZMod b) - u ∈ H b D' := by
    intro u hu huk hzu
    have hcast : (x i : ZMod b) + (k : ZMod b) - u = (((x i : ℤ) + k - u : ℤ) : ZMod b) := by
      push_cast
      ring
    rw [hcast, mem_H hs.dvd_b]
    rcases lt_or_gt_of_ne huk with h | h
    · rw [hz u h.le] at hzu
      exact absurd (part1 i (k - u) (by omega) (by omega)) hzu
    · exact hzhi u hu h hzu
  have vanish : ∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
      (∀ j, j + μ ≤ k → s ≠ ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b)) →
      firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s = 0 := by
    intro s hsk hsl
    have h := heq s hsk hsl
    rw [sum_eq_zero, add_zero] at h
    · exact h.symm
    intro u hu
    have huk : u ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hu)
    by_cases hmu : m u s = 0
    · rw [hmu, zero_mul]
    obtain ⟨-, ha, -⟩ := hm u huk s hmu
    have hα0 : 0 < (s + (k : ZMod b)).val % D := by
      refine Nat.pos_of_ne_zero fun h0 => hsk ?_
      have := sub_val_mod_mem D (s + (k : ZMod b))
      rwa [h0, Nat.cast_zero, sub_zero] at this
    obtain ⟨i', hi'⟩ := ha hα0
    exact absurd (part1 i' _ hα0 (Nat.mod_lt _ hDpos)) hi'
  -- the starts at which the first sum need not vanish
  have bad : ∀ s : ZMod b, s + (k : ZMod b) ∉ H b D →
      firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s ≠ 0 →
      DoubleLoss b c e D s k ∨
        (s - r ∈ H b D ∧ s = ((((c % D : ℕ) : ℤ) - e : ℤ) : ZMod b)) := by
    intro s hsk hF
    obtain ⟨j, hj, hsj⟩ : ∃ j, j + μ ≤ k ∧
        s = ((((c % D : ℕ) : ℤ) - e - k + j : ℤ) : ZMod b) := by
      by_contra h
      exact hF (vanish s hsk fun j hj hs => h ⟨j, hj, hs⟩)
    by_cases hsr : s - r ∈ H b D
    · refine Or.inr ⟨hsr, ?_⟩
      have h1 : (((j : ℤ) - k : ℤ) : ZMod b) ∈ H b D := by
        have hc : (c : ZMod b) = (D : ZMod b) * (c / D : ℕ) + (c % D : ℕ) := by
          rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
        have h2 : (((j : ℤ) - k : ℤ) : ZMod b) = (s - r) + (c / D) • (D : ZMod b) := by
          rw [nsmul_eq_mul, hsj, hr]
          generalize c % D = ρ at hc ⊢
          push_cast
          linear_combination hc
        rw [h2]
        exact add_mem hsr (nsmul_mem (AddSubgroup.mem_zmultiples _) _)
      rw [mem_H hDb] at h1
      have h3 : (j : ℤ) - k = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      have hjk : j = k := by omega
      rw [hsj, hjk]
      congr 1
      ring
    refine Or.inl ?_
    set s' : ZMod b := r - (x i : ZMod b) - k - s with hs'
    have hs'k : s' + (k : ZMod b) ∉ H b D := by
      intro h
      refine hsr ?_
      have := neg_mem (add_mem h hxD)
      convert this using 1
      rw [hs']
      ring
    have hrefl : firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s'
        = firstSum Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u) s := by
      refine hQ.firstSum_reflect z _ _ (fun h => hsr (by rw [← hr] at h; rw [h, sub_self]
                                                         exact zero_mem _)) (fun h => hsk ?_)
      have : s + (k : ZMod b) = -(x i : ZMod b) := by linear_combination h
      rw [this]
      exact neg_mem hxD
    obtain ⟨j', hj', hsj'⟩ : ∃ j', j' + μ ≤ k ∧
        s' = ((((c % D : ℕ) : ℤ) - e - k + j' : ℤ) : ZMod b) := by
      by_contra h
      exact hF (hrefl ▸ vanish s' hs'k fun j' hj' hs => h ⟨j', hj', hs⟩)
    exact double_loss hDb heD hkD (hE.column i) hμ (hE.private_col i) hj hj' hsj hsj'
  have main : ∀ s₀ : ZMod b, ¬((D : ℤ) ∣ (c : ℤ) - e + k ∧ s₀ - r ∈ H b D) →
      s₀ + (k : ZMod b) ∉ H b D → Q k (s₀ + x i) = Q k s₀ := by
    intro s₀ hadm hsk
    have hτk : (x i : ZMod b) + (k : ZMod b) - k = x i := by ring
    have adm : ∀ s, s - s₀ ∈ H b D → ¬((D : ℤ) ∣ (c : ℤ) - e + k ∧ s - r ∈ H b D) := by
      rintro s hs' ⟨h1, h2⟩
      refine hadm ⟨h1, ?_⟩
      have := sub_mem h2 hs'
      convert this using 1
      ring
    have hres := increment_of_restore Q z (fun u => (x i : ZMod b) + (k : ZMod b) - u)
      (E := D') (v := k) (s₀ := s₀) hDD' hkb hzk shifts (by rw [hτk]; exact hxD)
      (fun s hs' h hh => (hs.preserves.of_mem hDD' hh) k hkD s (adm s hs'))
      (by
        intro s t hsD htD hFs hFt
        have hstD : s - t ∈ H b D := by
          have := sub_mem hsD htD
          convert this using 1
          ring
        have off : ∀ y, y - s₀ ∈ H b D → y + (k : ZMod b) ∉ H b D := by
          intro y hy h
          refine hsk ?_
          have := sub_mem h hy
          convert this using 1
          ring
        have hDd : H b D ≤ H b d := H_mono hdD
        rcases bad s (off s hsD) hFs with h1 | ⟨h1, h1'⟩ <;>
          rcases bad t (off t htD) hFt with h2 | ⟨h2, h2'⟩
        · rw [h1.unique h2 hQ.d_dvd hQ.e_lt (hDd hstD), sub_self]
          exact zero_mem _
        · refine absurd (hDd ?_) (h1.off_row hQ.d_dvd hdD hQ.e_lt)
          have := add_mem hstD h2
          convert this using 1
          rw [hr]
          ring
        · refine absurd (hDd ?_) (h2.off_row hQ.d_dvd hdD hQ.e_lt)
          have := sub_mem h1 hstD
          convert this using 1
          rw [hr]
          ring
        · rw [h1', h2', sub_self]
          exact zero_mem _)
    rwa [hτk, sub_eq_zero] at hres
  by_cases hsk : s₀ + (k : ZMod b) ∈ H b D
  swap
  · exact main s₀ hadm hsk
  have hrk : ¬(D : ℤ) ∣ (c : ℤ) - e + k := by
    intro h
    refine hadm ⟨h, ?_⟩
    have h1 : r + (k : ZMod b) ∈ H b D := by
      have := (mem_H (b := b) hDb _).2 h
      rw [hr]
      push_cast at this ⊢
      exact this
    have := sub_mem hsk h1
    convert this using 1
    ring
  set s' : ZMod b := r - k - x i - s₀ with hs'
  have hs'k : s' + (k : ZMod b) ∉ H b D := by
    intro h
    refine hrk ((mem_H hDb _).1 ?_)
    have h1 := add_mem (add_mem h hxD) hsk
    have h2 : (((c : ℤ) - e + k : ℤ) : ZMod b) = r + k := by
      rw [hr]
      push_cast
      ring
    rw [h2]
    convert h1 using 1
    rw [hs']
    ring
  have h := main s' (fun h => hrk h.1) hs'k
  have skew : ∀ y : ZMod b, Q k (r - k - y) = -Q k y := by
    intro y
    refine hQ.skew k y hk0 hkb fun hh => hrk ?_
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
    exact (Int.natCast_dvd_natCast.2 hDb).trans hh.1
  have e1 : s' + x i = r - k - s₀ := by rw [hs']; ring
  have e2 : s' = r - k - (s₀ + x i) := by rw [hs']; ring
  rw [e1, skew] at h
  conv_rhs at h => rw [e2, skew]
  exact (neg_injective h).symm

/-- **The varying corners disappear.**  Corners `0 < x < b` start on `d`; at every step, given that
the varying corners lie on it, the ordered subtraction holds on the corners still on that step; the growth reaches `b`.  Then every corner
response vanishes. -/
theorem positioned_row_corners [NeZero b] (hQ : SlabLists b d c e Q)
    (hx0 : ∀ i, 0 < x i) (hxb : ∀ i, x i < b) (hxd : ∀ i, d ∣ x i) (hreach : SlabStep b d c e Q b)
    (hE : ∀ D D', SlabStep b d c e Q D → IsSucc c e Q D D' → (∀ i, resp i 0 ≠ 0 → D ∣ x i) →
      RowEquations (ι := {i // D ∣ x i}) c e D D' Q (fun i => x i.1) (fun i => resp i.1)) :
    ∀ i, resp i 0 = 0 := by
  have key : ∀ D, SlabStep b d c e Q D → ∀ i, resp i 0 ≠ 0 → D ∣ x i := by
    intro D hD
    induction hD with
    | base => exact fun i _ => hxd i
    | @succ D D' hD hs ih =>
      intro i hi
      exact (positioned_row hQ hD hs (hE D D' hD hs ih)).2 ⟨i, ih i hi⟩ hi
  intro i
  by_contra h
  have h1 := Nat.le_of_dvd (hx0 i) (key b hreach i h)
  have h2 := hxb i
  omega

/-! ### A smallest instance -/

/-- Lists on the cycle of length `8` with `d = 2`, `c = 1`, `e = 0`. -/
private def exampleList (u : ℕ) (s : ZMod 8) : ℤ :=
  if u = 0 then (if s.val % 2 = 0 then 1 else -1)
  else if u = 1 then (if s = 2 then 1 else if s = 6 then -1 else 0)
  else 0

/-- The hypotheses of `positioned_row_corners` are satisfiable, with a growth which moves from `d`
to `b` and with three corners (the responses being zero, as the conclusion forces at offset
`0`). -/
theorem positioned_row_corners_nonvacuous :
    ∃ Q : ℕ → ZMod 8 → ℚ, SlabLists 8 2 1 0 Q ∧ SlabStep 8 2 1 0 Q 8 ∧
      ∀ D D', SlabStep 8 2 1 0 Q D → IsSucc 1 0 Q D D' →
        RowEquations (ι := {i : Fin 3 // D ∣ 2 * (i.1 + 1)}) 1 0 D D' Q
          (fun i => 2 * (i.1.1 + 1)) (fun _ _ => 0) := by
  refine ⟨fun u s => (exampleList u s : ℚ), ?_, ?_, ?_⟩
  · have h0 : ∀ s : ZMod 8, exampleList 0 (1 - s) = -exampleList 0 s := by decide
    have h1 : ∀ s : ZMod 8, exampleList 1 (1 - 1 - s) = -exampleList 1 s := by decide
    have h2 : ∀ s : ZMod 8, exampleList 0 (s + 2) = exampleList 0 s := by decide
    refine ⟨by omega, by decide, by omega, fun s => ?_, fun u s hu _ _ => ?_, fun s => ?_,
      fun l hl => ?_, fun i h h' => by omega, fun i h h' => by omega⟩
    · simpa using congrArg (Int.cast : ℤ → ℚ) (h0 s)
    · rcases eq_or_ne u 1 with rfl | hu1
      · simpa using congrArg (Int.cast : ℤ → ℚ) (h1 s)
      · have hz : ∀ t, exampleList u t = 0 := fun t => by
          simp [exampleList, hu.ne', hu1]
        simp [hz]
    · exact congrArg (Int.cast : ℤ → ℚ) (h2 s)
    · have h := Int.cast_injective (α := ℚ) (hl 0)
      rw [zero_add] at h
      simp only [exampleList, ite_true, ZMod.val_natCast, ZMod.val_zero] at h
      by_contra hc
      rw [ite_eq_right (by omega : ¬l % 8 % 2 = 0)] at h
      exact absurd h (by decide)
  · refine SlabStep.succ SlabStep.base ⟨by omega, dvd_rfl, fun u _ s _ => ?_, fun t _ ht => ?_⟩
    · rw [ZMod.natCast_self, add_zero]
    · have hadm : ¬(((2 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - (0 : ℕ) + (1 : ℕ) ∧
          (2 : ZMod 8) - ((((1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8) ∈ H 8 2) := by
        rintro ⟨-, h⟩
        have h' : (((1 : ℕ) : ℤ) : ZMod 8) ∈ H 8 2 := by
          have e1 : (2 : ZMod 8) - ((((1 : ℕ) : ℤ) - (0 : ℕ) : ℤ) : ZMod 8)
              = (((1 : ℕ) : ℤ) : ZMod 8) := by decide
          rwa [e1] at h
        rw [mem_H (by decide)] at h'
        omega
      have h := Int.cast_injective (α := ℚ) (ht 1 (by omega) 2 hadm)
      have key : ∀ t : ZMod 8, exampleList 1 (2 + t) = exampleList 1 2 → t = 0 := by decide
      rw [key t h]
      exact zero_mem _
  · intro D D' hD _
    have h2D : 2 ∣ D := (hD.dvd (by decide)).1
    have hD2 : D = 0 ∨ 2 ≤ D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_of_dvd h h2D)
    have hD0 : D ≠ 0 := fun h => by
      have := (hD.dvd (b := 8) (by decide)).2
      rw [h, zero_dvd_iff] at this
      omega
    have hmod : 1 % D = 1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨fun i => i.2, fun i => ?_, fun i k _ _ => ⟨1, fun _ => 0, fun _ _ => 0, ?_,
      fun _ _ => rfl, fun _ _ _ h => absurd rfl h, fun _ _ _ h => absurd rfl h,
      fun s _ _ => by simp [firstSum]⟩⟩
    · rw [hmod]
      have key : ∀ i : Fin 3, (((1 : ℕ) : ℤ) - (1 : ℕ) - (2 * (i.1 + 1) : ℕ) : ZMod 8) ≠ 0 := by
        decide
      simpa using key i.1
    · rw [hmod]
      simp

end SkewExistenceAyb.Slab
