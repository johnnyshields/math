/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The extra strip

`lem:positive-excess`.  A cycle `B` of least period `d` controls two skew lists on the strip
`[-w, A]`: the regular values of the second list repeat with period `d`, the completed list `F`
has a proper period `k` when it is nonzero, and its lift pairs homogeneously with the first list
on the whole box.  The statement about the two cyclic lists, `lem:cyclic-separation`, enters as
the hypothesis `CyclicSeparation`.
-/

namespace SkewExistenceAyb.Layers

open Finset

variable {K : Type*} [Field K]

/-- The statement of `lem:cyclic-separation` for a field `K`. -/
def CyclicSeparation (K : Type*) [Field K] : Prop :=
  ∀ (d : ℕ) [NeZero d] (A B : ZMod d → K) (t q : ZMod d),
    A ≠ 0 → B ≠ 0 → (∀ i, A (t - i) = -A i) → (∀ i, B (q - i) = -B i) →
    (∀ i j k, i + j + k = t + q →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0) →
    (∀ h, (∀ r, B (r + h) = B r) → h = 0) →
    ∃ h : ℕ, 1 < h ∧ h < d ∧ h ∣ d ∧ h ∣ q.val ∧ (∀ r, A (r + h) = A r) ∧
      (∀ s : ℕ, (∀ r, A (r + s) = A r) → h ∣ s) ∧
      (∀ i : ZMod d, ¬ h ∣ i.val →
        ((d / h : ℕ) : K) * B i = ∑ m ∈ range (d / h), B (i + ((m * h : ℕ) : ZMod d)))

/-- The cyclic coefficient equation at three positions, `eq:small-triple`. -/
def Triple {α : Type*} (x C : α → K) (i j k : α) : Prop :=
  x i * (C j + C k) + x j * (C k + C i) + x k * (C i + C j) = 0

section Level

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A finite set mapped into itself by a translation is mapped onto itself. -/
theorem image_add_eq_of_subset (S : Finset (ZMod d)) (t : ZMod d) (h : ∀ r ∈ S, r + t ∈ S) :
    S.image (· + t) = S := by
  refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hy
    exact h r hr
  · rw [card_image_of_injective _ (add_left_injective t)]

omit [NeZero d] in
/-- A level set closed under a translation is closed under the inverse translation. -/
theorem exists_pred_of_closed (S : Finset (ZMod d)) (t : ZMod d) (h : ∀ r ∈ S, r + t ∈ S)
    {y : ZMod d} (hy : y ∈ S) : ∃ r ∈ S, r + t = y := by
  rw [← image_add_eq_of_subset S t h] at hy
  exact mem_image.1 hy

/-- A moving active position, for a cycle blank at zero. -/
theorem exists_moving_of_zero [CharZero K] (B : ZMod d → K) (ρ t : ZMod d)
    (hodd : ∀ r, B (ρ - r) = -B r) (h0 : B 0 = 0)
    (hper : ∀ h, (∀ r, B (r + h) = B r) → h = 0) (ht : t ≠ 0) :
    ∃ r, B r ≠ 0 ∧ r + t ≠ 0 ∧ B (r + t) ≠ B r := by
  classical
  by_contra hc
  push Not at hc
  have hρ : B ρ = 0 := by
    have := hodd 0
    rwa [sub_zero, h0, neg_zero] at this
  have hinv : ∀ v : K, v ≠ 0 → B (-t) ≠ v → ∀ r, B r = v → B (r + t) = v := by
    intro v hv hne r hr
    have h1 : r + t ≠ 0 := by
      intro h
      apply hne
      rw [← hr, eq_neg_of_add_eq_zero_left h]
    rw [hc r (hr ▸ hv) h1, hr]
  have hmt : B (-t) = 0 := by
    by_contra hv
    have hne : B (-t) ≠ -B (-t) := by
      intro h
      apply hv
      have : (2 : K) * B (-t) = 0 := by rw [two_mul]; nth_rw 2 [h]; ring
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hS := hinv (-B (-t)) (neg_ne_zero.2 hv) hne
    have hmem : ρ + t ∈ univ.filter (fun r => B r = -B (-t)) := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [← hodd, sub_neg_eq_add]
    obtain ⟨r, hr, hrt⟩ := exists_pred_of_closed (univ.filter (fun r => B r = -B (-t))) t
      (fun r hr => by
        rw [mem_filter] at hr ⊢
        exact ⟨mem_univ _, hS r hr.2⟩) hmem
    have : r = ρ := add_right_cancel hrt
    rw [mem_filter, this, hρ] at hr
    exact neg_ne_zero.2 hv hr.2.symm
  have hsupp : ∀ r ∈ univ.filter (fun r => B r ≠ 0), r + t ∈ univ.filter (fun r => B r ≠ 0) := by
    intro r hr
    rw [mem_filter] at hr ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [hinv (B r) hr.2 (by rw [hmt]; exact hr.2.symm) r rfl]
    exact hr.2
  refine ht (hper t fun r => ?_)
  by_cases hr : B r = 0
  · rw [hr]
    by_contra h
    obtain ⟨y, hy, hyt⟩ := exists_pred_of_closed (univ.filter (fun r => B r ≠ 0)) t hsupp
      (y := r + t) (by rw [mem_filter]; exact ⟨mem_univ _, h⟩)
    rw [add_right_cancel hyt, mem_filter] at hy
    exact hy.2 hr
  · exact hinv (B r) hr (by rw [hmt]; exact Ne.symm hr) r rfl

/-- A moving position off the level `-B 0`, for a cycle with a nonzero value at zero. -/
theorem exists_moving_of_ne_zero [CharZero K] (B : ZMod d → K) (ρ t : ZMod d)
    (hodd : ∀ r, B (ρ - r) = -B r) (h0 : B 0 ≠ 0) (htb : B t = B 0)
    (hper : ∀ h, (∀ r, B (r + h) = B r) → h = 0) (ht : t ≠ 0) :
    ∃ r, r ≠ 0 ∧ r + t ≠ 0 ∧ B r ≠ -B 0 ∧ B (r + t) ≠ B r := by
  classical
  by_contra hc
  push Not at hc
  set b := B 0 with hb
  have hSb : ∀ r, B r = b → B (r + t) = b := by
    intro r hr
    by_cases hr0 : r = 0
    · rw [hr0, zero_add, htb]
    by_cases hrt : r + t = 0
    · rw [hrt]
    have hbb : b ≠ -b := by
      intro h
      apply h0
      have : (2 : K) * b = 0 := by rw [two_mul]; nth_rw 2 [h]; ring
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    rw [hc r hr0 hrt (hr ▸ hbb), hr]
  have hback : ∀ y, B y = b → ∃ r, B r = b ∧ r + t = y := by
    intro y hy
    obtain ⟨r, hr, h⟩ := exists_pred_of_closed (univ.filter (fun r => B r = b)) t
      (fun r hr => by
        rw [mem_filter] at hr ⊢
        exact ⟨mem_univ _, hSb r hr.2⟩) (y := y) (by rw [mem_filter]; exact ⟨mem_univ _, hy⟩)
    exact ⟨r, (mem_filter.1 hr).2, h⟩
  refine ht (hper t fun r => ?_)
  by_cases h1 : B r = b
  · rw [hSb r h1, h1]
  by_cases h2 : B r = -b
  · have hρr : B (ρ - r) = b := by rw [hodd, h2, neg_neg]
    obtain ⟨y, hy, hyt⟩ := hback _ hρr
    have : y = ρ - (r + t) := by rw [eq_sub_iff_add_eq] at hyt ⊢; rw [← hyt]; ring
    rw [this, hodd] at hy
    rw [h2, ← hy, neg_neg]
  have hr0 : r ≠ 0 := by
    intro h
    exact h1 (by rw [h])
  have hrt : r + t ≠ 0 := by
    intro h
    have : B (r + t) = b := by rw [h]
    obtain ⟨y, hy, hyt⟩ := hback _ this
    exact h1 (add_right_cancel hyt ▸ hy)
  exact hc r hr0 hrt h2

end Level

section Strip

variable {d : ℕ} [NeZero d]

/-- The data of `lem:positive-excess`: the two skew lists on the strip, the cycle `B`, and the
tested coefficients of `eq:small-triple`. -/
structure Strip (K : Type*) [Field K] (d : ℕ) where
  A : ℤ
  w : ℤ
  σ : ℤ
  C : ℤ → K
  x : ℤ → K
  B : ZMod d → K
  hA : 3 * (d : ℤ) ≤ A + w
  hσ : 0 < σ
  hσw : σ ≤ w
  hw : w < d
  C_skew : ∀ i, C (A - i) = -C i
  C_zero : ∀ i, i ≤ 0 → C i = 0
  x_skew : ∀ i, x (A - σ - i) = -x i
  x_zero : ∀ i, i ≤ -σ → x i = 0
  B_per : ∀ h : ZMod d, (∀ r, B (r + h) = B r) → h = 0
  B_odd : ∀ r, B ((A : ZMod d) - r) = -B r
  B_blank : ∀ i : ℤ, -w ≤ i → i ≤ -1 → B i = 0
  C_eq : ∀ i, 0 < i → i < A → ¬((d : ℤ) ∣ i ∧ (d : ℤ) ∣ A - i) → C i = B i
  tested : ∀ i j k : ℤ, -w ≤ i → i ≤ A → -w ≤ j → j ≤ A → -w ≤ k → k ≤ A →
    i + j + k = A - σ → (j : ZMod d) ≠ (A : ZMod d) → (k : ZMod d) ≠ (A : ZMod d) →
    ((i : ZMod d) = (A : ZMod d) → i + σ < d) → Triple x C i j k

namespace Strip

variable (S : Strip K d)

theorem bounds : 0 < S.σ ∧ S.σ ≤ S.w ∧ S.w < d ∧ 2 * (d : ℤ) < S.A :=
  ⟨S.hσ, S.hσw, S.hw, by have := S.hA; have := S.hw; omega⟩

omit [NeZero d] in
theorem cast_ne_zero_of_lt {a : ℤ} (h0 : 0 < a) (h1 : a < d) : (a : ZMod d) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro h
  exact absurd (Int.le_of_dvd h0 h) (by omega)

omit [NeZero d] in
theorem cast_add_d (a : ℤ) : ((a + d : ℤ) : ZMod d) = a := by simp

omit [NeZero d] in
theorem cast_sub_d (a : ℤ) : ((a - d : ℤ) : ZMod d) = a := by simp

theorem B_blank_cast {i : ℤ} {r : ZMod d} (h : (i : ZMod d) = r) (h1 : -S.w ≤ i) (h2 : i ≤ -1) :
    S.B r = 0 := h ▸ S.B_blank i h1 h2

theorem B_neg_σ : S.B (-(S.σ : ZMod d)) = 0 := by
  obtain ⟨h1, h2, -, -⟩ := S.bounds
  exact S.B_blank_cast (i := -S.σ) (by push_cast; ring) (by omega) (by omega)

theorem C_eq_B {i : ℤ} (h1 : -S.w ≤ i) (h2 : i ≤ S.A - 1)
    (hp : (i : ZMod d) ≠ (S.A : ZMod d)) (h0 : i ≠ 0 ∨ S.B 0 = 0) : S.C i = S.B i := by
  rcases lt_trichotomy i 0 with h | h | h
  · rw [S.C_zero i h.le, S.B_blank i h1 (by omega)]
  · rcases h0 with h0 | h0
    · exact absurd h h0
    · rw [S.C_zero i h.le, h, Int.cast_zero, h0]
  · refine S.C_eq i h (by omega) fun ⟨a, b⟩ => hp ?_
    have hA : (d : ℤ) ∣ S.A := by simpa using Int.dvd_add b a
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 a, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hA]

/-- The difference of two tested equations whose third position is common. -/
theorem subtraction {i j : ℤ} (hCi : S.C (i + d) = S.C i) (hCj : S.C (j + d) = S.C j)
    (l : ℤ) (h1 : Triple S.x S.C (i + d) j l) (h2 : Triple S.x S.C i (j + d) l) :
    (S.x (i + d) - S.x i) * (S.C j + S.C l) + (S.x j - S.x (j + d)) * (S.C l + S.C i) = 0 := by
  unfold Triple at h1 h2
  rw [hCi] at h1
  rw [hCj] at h2
  linear_combination h1 - h2

/-- The test at `(0, i, K - i)`. -/
theorem zero_test {i : ℤ} (h1 : -S.σ ≤ i) (h2 : i ≤ S.A - S.σ)
    (hp : (i : ZMod d) ≠ (S.A : ZMod d)) (hs : (i : ZMod d) ≠ -(S.σ : ZMod d)) :
    (S.x 0 - S.x i) * S.C i = (S.x 0 + S.x i) * S.C (i + S.σ) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have h := S.tested 0 i (S.A - S.σ - i) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by ring) hp (by
      intro h
      apply hs
      push_cast at h
      linear_combination -h) (fun _ => by omega)
  unfold Triple at h
  have e1 : S.C (S.A - S.σ - i) = -S.C (i + S.σ) := by
    rw [show S.A - S.σ - i = S.A - (i + S.σ) by ring, S.C_skew]
  rw [e1, S.x_skew, S.C_zero 0 le_rfl] at h
  linear_combination h

/-! ### The case `B 0 = 0` -/

variable [CharZero K]

theorem active_value (h0 : S.B 0 = 0) (i : ℤ) (hi : 0 < i) (hiA : i ≤ S.A - S.σ)
    (hB : S.B i ≠ 0) : S.x i = S.x 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  induction hn : i.toNat using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have hi0 : (i : ZMod d) ≠ 0 := fun h => hB (by rw [h, h0])
    have hρ0 : S.B (S.A : ZMod d) = 0 := by
      have := S.B_odd 0
      rwa [sub_zero, h0, neg_zero] at this
    have hiρ : (i : ZMod d) ≠ (S.A : ZMod d) := fun h => hB (by rw [h, hρ0])
    have hCi : S.C i = S.B i := S.C_eq_B (by omega) (by omega) hiρ (Or.inr h0)
    have first : S.x (i - S.σ) = -S.x i := by
      have h := S.tested (-S.σ) i (S.A - i) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by ring) hiρ (by
          intro h
          apply hi0
          push_cast at h
          linear_combination -h) (fun _ => by omega)
      unfold Triple at h
      have e : S.x (S.A - i) = -S.x (i - S.σ) := by
        rw [show S.A - i = S.A - S.σ - (i - S.σ) by ring, S.x_skew]
      rw [S.x_zero (-S.σ) le_rfl, S.C_zero (-S.σ) (by omega), e, S.C_skew] at h
      have : (S.x (i - S.σ) + S.x i) * S.C i = 0 := by linear_combination -h
      exact eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.1 this).resolve_right (hCi ▸ hB))
    set j := i - S.σ with hj
    have hjlow : -S.w ≤ j := by omega
    have hjσ : (j : ZMod d) ≠ -(S.σ : ZMod d) := by
      intro h
      apply hi0
      rw [show i = j + S.σ by omega]
      push_cast
      rw [h]
      ring
    have hjρ : (j : ZMod d) ≠ (S.A : ZMod d) := by
      intro h
      apply hB
      have : (i : ZMod d) = (S.A : ZMod d) - (-(S.σ : ZMod d)) := by
        rw [show i = j + S.σ by omega]
        push_cast
        rw [h]
        ring
      rw [this, S.B_odd, S.B_neg_σ, neg_zero]
    have hj1 : -S.σ ≤ j := by omega
    have hCj : S.C j = S.B j := S.C_eq_B hjlow (by omega) hjρ (Or.inr h0)
    have test := S.zero_test hj1 (by omega) hjρ hjσ
    rw [hCj, show j + S.σ = i by omega, hCi] at test
    by_cases hBj : S.B j = 0
    · rw [hBj, mul_zero] at test
      have : S.x 0 + S.x j = 0 := (mul_eq_zero.1 test.symm).resolve_right hB
      rw [first] at this
      linear_combination -this
    · have hj0 : 0 < j := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with h | h
        · exact hBj (by rw [h, Int.cast_zero, h0])
        · exact hBj (S.B_blank j hjlow (by omega))
      have ihj : S.x j = S.x 0 := ih j.toNat (by omega) j hj0 (by omega) hBj rfl
      rw [ihj, sub_self, zero_mul] at test
      have h2 : S.x 0 * S.B i = 0 := by
        have : (2 : K) * (S.x 0 * S.B i) = 0 := by linear_combination -test
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      have hx0 : S.x 0 = 0 := (mul_eq_zero.1 h2).resolve_right hB
      rw [ihj] at first
      linear_combination first - 2 * hx0

theorem period_zero (h0 : S.B 0 = 0) (i : ℤ) (hi : -S.w ≤ i) (hiA : 2 * i ≤ S.A - S.σ - d)
    (hiρ : (i : ZMod d) ≠ (S.A : ZMod d)) (hiσ : (i : ZMod d) ≠ -(S.σ : ZMod d)) :
    S.x i = S.x (i + d) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hA := S.hA
  have hidA : i + d ≤ S.A - S.σ := by omega
  have hcast := cast_add_d (d := d) i
  have hρ0 : S.B (S.A : ZMod d) = 0 := by
    have := S.B_odd 0
    rwa [sub_zero, h0, neg_zero] at this
  have active : ∀ a : ℤ, 0 < a → a ≤ S.A - S.σ → S.B a ≠ 0 → S.x a = S.x 0 :=
    fun a h1 h2 h3 => S.active_value h0 a h1 h2 h3
  have pos : ∀ a : ℤ, -S.w ≤ a → S.B a ≠ 0 → 0 < a := by
    intro a h1 h3
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · exact h3 (by rw [h, Int.cast_zero, h0])
    · exact h3 (S.B_blank a h1 (by omega))
  by_cases hBi : S.B i = 0
  swap
  · have hi0 := pos i hi hBi
    rw [active i hi0 (by omega) hBi, active (i + d) (by omega) hidA (by rwa [hcast])]
  have hσ0 : ((i + S.σ : ℤ) : ZMod d) ≠ 0 := by
    intro h
    apply hiσ
    push_cast at h
    linear_combination h
  by_cases hBt : S.B ((i + S.σ : ℤ) : ZMod d) = 0
  swap
  · have hpos := pos (i + S.σ) (by omega) hBt
    have key : ∀ a : ℤ, (a : ZMod d) = i → -S.σ ≤ a → a ≤ S.A - S.σ → S.x a = -S.x 0 := by
      intro a ha h1 h2
      have test := S.zero_test h1 h2 (by rwa [ha]) (by rwa [ha])
      have c1 : S.C a = 0 := by
        rw [S.C_eq_B (by omega) (by omega) (by rwa [ha]) (Or.inr h0), ha, hBi]
      have e : ((a + S.σ : ℤ) : ZMod d) = ((i + S.σ : ℤ) : ZMod d) := by push_cast; rw [ha]
      have c2 : S.C (a + S.σ) = S.B ((i + S.σ : ℤ) : ZMod d) := by
        rcases eq_or_lt_of_le (show a + S.σ ≤ S.A by omega) with h | h
        · exfalso
          apply hBt
          rw [← e, h, hρ0]
        · rw [S.C_eq_B (by omega) (by omega) (fun h' => hBt (by rw [← e, h', hρ0]))
            (Or.inr h0), e]
      rw [c1, c2, mul_zero] at test
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 test.symm).resolve_right hBt)
    rw [key i rfl (by omega) (by omega), key (i + d) hcast (by omega) hidA]
  obtain ⟨r, hr, hrt, hmove⟩ := exists_moving_of_zero S.B (S.A : ZMod d)
    ((i + S.σ : ℤ) : ZMod d) S.B_odd h0 S.B_per hσ0
  set j : ℤ := (r.val : ℤ) with hj
  have hjr : (j : ZMod d) = r := by simp [j]
  have hj0 : 0 ≤ j := by positivity
  have hjd : j < d := by have := ZMod.val_lt r; omega
  have hj1 : 0 < j := pos j (by omega) (by rwa [hjr])
  have hjw : j < d - S.w := by
    by_contra h
    apply hr
    exact S.B_blank_cast (i := j - d) (by rw [cast_sub_d, hjr]) (by omega) (by omega)
  have hA' : 3 * (d : ℤ) - S.w ≤ S.A := by omega
  set l := S.A - S.σ - d - i - j with hl
  have hl0 : 0 < l := by omega
  have hlA : l < S.A := by omega
  have hlr : (l : ZMod d) = (S.A : ZMod d) - (r + ((i + S.σ : ℤ) : ZMod d)) := by
    rw [hl]
    push_cast
    rw [hjr, ZMod.natCast_self]
    ring
  have hlρ : (l : ZMod d) ≠ (S.A : ZMod d) := by
    intro h
    rw [hlr] at h
    exact hrt (by linear_combination -h)
  have hjρ : (j : ZMod d) ≠ (S.A : ZMod d) := fun h => hr (by rw [← hjr, h, hρ0])
  have hCl : S.C l = -S.B (r + ((i + S.σ : ℤ) : ZMod d)) := by
    rw [S.C_eq_B (by omega) (by omega) hlρ (Or.inr h0), hlr, S.B_odd]
  have hCj : S.C j = S.B r := by
    rw [S.C_eq_B (by omega) (by omega) hjρ (Or.inr h0), hjr]
  have hCj' : S.C (j + d) = S.B r := by
    rw [S.C_eq_B (by omega) (by omega) (by rwa [cast_add_d]) (Or.inr h0), cast_add_d, hjr]
  have hCi : S.C i = 0 := by
    rw [S.C_eq_B hi (by omega) hiρ (Or.inr h0), hBi]
  have hCi' : S.C (i + d) = 0 := by
    rw [S.C_eq_B (by omega) (by omega) (by rwa [hcast]) (Or.inr h0), hcast, hBi]
  have t1 := S.tested (i + d) j l (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hjρ hlρ (fun h => absurd (hcast ▸ h) hiρ)
  have t2 := S.tested i (j + d) l hi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rwa [cast_add_d]) hlρ (fun h => absurd h hiρ)
  have sub := S.subtraction (i := i) (j := j) (by rw [hCi, hCi']) (by rw [hCj, hCj']) l t1 t2
  have xj : S.x (j + d) = S.x j := by
    rw [active j hj1 (by omega) (by rwa [hjr]),
      active (j + d) (by omega) (by omega) (by rwa [cast_add_d, hjr])]
  rw [xj, sub_self, zero_mul, add_zero, hCj, hCl] at sub
  have : S.B r + -S.B (r + ((i + S.σ : ℤ) : ZMod d)) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact Ne.symm hmove
  exact (sub_eq_zero.1 ((mul_eq_zero.1 sub).resolve_right this)).symm

/-! ### The case `B 0 ≠ 0` -/

theorem center_ne_zero_case (h0 : S.B 0 ≠ 0) :
    ∃ ρ : ℤ, 0 < ρ ∧ ρ < d - S.w ∧ (ρ : ZMod d) = (S.A : ZMod d) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  set ρ : ℤ := ((S.A : ZMod d).val : ℤ) with hρ
  have hρr : (ρ : ZMod d) = (S.A : ZMod d) := by rw [hρ]; simp [-ZMod.val_intCast]
  have hρ0 : 0 ≤ ρ := by positivity
  have hρd : ρ < d := by rw [hρ]; exact_mod_cast ZMod.val_lt (S.A : ZMod d)
  have hBρ : S.B (S.A : ZMod d) = -S.B 0 := by
    have := S.B_odd 0
    rwa [sub_zero] at this
  refine ⟨ρ, lt_of_le_of_ne hρ0 ?_, ?_, hρr⟩
  · intro h
    rw [← h, Int.cast_zero] at hρr
    rw [← hρr] at hBρ
    apply h0
    have : (2 : K) * S.B 0 = 0 := by rw [two_mul]; nth_rw 2 [hBρ]; ring
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  · by_contra h
    have : S.B (S.A : ZMod d) = 0 :=
      S.B_blank_cast (i := ρ - d) (by rw [cast_sub_d, hρr]) (by omega) (by omega)
    rw [this] at hBρ
    exact h0 (neg_eq_zero.1 hBρ.symm)

/-- `x_0 = x_d` when `B 0` is nonzero. -/
theorem zero_period (h0 : S.B 0 ≠ 0) : S.x 0 = S.x d := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hA := S.hA
  obtain ⟨ρ, ρ0, ρd, hρ⟩ := S.center_ne_zero_case h0
  have hA' : 2 * (d : ℤ) + ρ < S.A := by
    have : (d : ℤ) ∣ S.A - ρ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hρ, sub_self]
    obtain ⟨q, hq⟩ := this
    have : 2 < q := by
      by_contra h
      have : (d : ℤ) * q ≤ d * 2 := by
        apply mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : (d : ℤ) * 3 ≤ d * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hBρ : S.B (S.A : ZMod d) = -S.B 0 := by
    have := S.B_odd 0
    rwa [sub_zero] at this
  have hρ0 : (S.A : ZMod d) ≠ 0 := hρ ▸ cast_ne_zero_of_lt ρ0 (by omega)
  have hρσ : ((S.σ + ρ : ℤ) : ZMod d) ≠ 0 := cast_ne_zero_of_lt (by omega) (by omega)
  have hBsum : S.B ((S.σ + ρ : ℤ) : ZMod d) = 0 := by
    have : ((S.σ + ρ : ℤ) : ZMod d) = (S.A : ZMod d) - (-(S.σ : ZMod d)) := by
      push_cast
      rw [hρ]
      ring
    rw [this, S.B_odd, S.B_neg_σ, neg_zero]
  have hCρ : S.C ρ = -S.B 0 := by
    rw [S.C_eq ρ ρ0 (by omega) (fun ⟨a, _⟩ => absurd (Int.le_of_dvd ρ0 a) (by omega)), hρ, hBρ]
  have hCσ : S.C (S.σ + ρ) = 0 := by
    rw [S.C_eq _ (by omega) (by omega) (fun ⟨a, _⟩ => absurd (Int.le_of_dvd (by omega) a)
      (by omega)), hBsum]
  have hCd : S.C d = S.B 0 := by
    rw [S.C_eq d (by omega) (by omega) (fun ⟨_, b⟩ => hρ0 ?_), Int.cast_natCast,
      ZMod.natCast_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using Int.dvd_add b (dvd_refl (d : ℤ))
  have hCdσ : S.C (d + S.σ + ρ) = 0 := by
    have e : ((d + S.σ + ρ : ℤ) : ZMod d) = ((S.σ + ρ : ℤ) : ZMod d) := by simp
    have hs : ¬ (d : ℤ) ∣ d + S.σ + ρ := fun a => hρσ (by
      rw [← e, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact a)
    rw [S.C_eq _ (by omega) (by omega) (fun ⟨a, _⟩ => hs a), e, hBsum]
  have h0d : ((0 : ℤ) : ZMod d) ≠ (S.A : ZMod d) := by rw [Int.cast_zero]; exact Ne.symm hρ0
  have hdd : ((d : ℤ) : ZMod d) ≠ (S.A : ZMod d) := by
    rw [Int.cast_natCast, ZMod.natCast_self]; exact Ne.symm hρ0
  have t1 := S.tested ρ 0 (S.A - S.σ - ρ) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by ring) h0d (by
      intro h
      apply hρσ
      push_cast at h ⊢
      rw [hρ] at h ⊢
      linear_combination -h) (fun _ => by omega)
  have t2 := S.tested ρ d (S.A - S.σ - d - ρ) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by ring) hdd (by
      intro h
      apply hρσ
      push_cast at h ⊢
      rw [ZMod.natCast_self, hρ] at h
      rw [hρ]
      linear_combination -h) (fun _ => by omega)
  have e1 : S.C (S.A - S.σ - ρ) = 0 := by
    rw [show S.A - S.σ - ρ = S.A - (S.σ + ρ) by ring, S.C_skew, hCσ, neg_zero]
  have e2 : S.C (S.A - S.σ - d - ρ) = 0 := by
    rw [show S.A - S.σ - d - ρ = S.A - (d + S.σ + ρ) by ring, S.C_skew, hCdσ, neg_zero]
  unfold Triple at t1 t2
  rw [e1, S.C_zero 0 le_rfl, hCρ, S.x_skew] at t1
  rw [e2, hCd, hCρ] at t2
  have a : S.x ρ = S.x 0 := by
    have : (S.x ρ - S.x 0) * S.B 0 = 0 := by linear_combination t1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
  have b : S.x ρ = S.x d := by
    have : (S.x ρ - S.x d) * S.B 0 = 0 := by linear_combination t2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0)
  rw [← a, b]

/-- A difference of two successive regular lifts forces the two levels `B i = -B 0` and
`B (i + σ) = B 0`. -/
theorem difference_levels (h0 : S.B 0 ≠ 0) (i : ℤ) (hi : -S.w ≤ i) (hi0 : i ≠ 0)
    (hiA : i + d ≤ S.A - 1) (hiρ : (i : ZMod d) ≠ (S.A : ZMod d))
    (hiσ : (i : ZMod d) ≠ -(S.σ : ZMod d)) (hne : S.x i ≠ S.x (i + d)) :
    S.B i = -S.B 0 ∧ S.B ((i + S.σ : ℤ) : ZMod d) = S.B 0 ∧ -S.σ < i ∧
      i < S.A - S.σ - d := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hA := S.hA
  obtain ⟨ρ, ρ0, ρd, hρ⟩ := S.center_ne_zero_case h0
  have hρ0 : (S.A : ZMod d) ≠ 0 := hρ ▸ cast_ne_zero_of_lt ρ0 (by omega)
  have hcast := cast_add_d (d := d) i
  have hCi : S.C i = S.B i := S.C_eq_B hi (by omega) hiρ (Or.inl hi0)
  have hCi' : S.C (i + d) = S.B i := by
    rcases eq_or_ne (i + d) 0 with h | h
    · omega
    · rw [S.C_eq_B (by omega) hiA (by rwa [hcast]) (Or.inl h), hcast]
  set l := S.A - S.σ - d - i with hl
  have hlA : l < S.A := by omega
  have hlσ : (l : ZMod d) = (S.A : ZMod d) - ((i + S.σ : ℤ) : ZMod d) := by
    rw [hl]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hlρ : (l : ZMod d) ≠ (S.A : ZMod d) := by
    intro h
    rw [hlσ] at h
    apply hiσ
    push_cast at h
    linear_combination -h
  have h0d : ((0 : ℤ) : ZMod d) ≠ (S.A : ZMod d) := by rw [Int.cast_zero]; exact Ne.symm hρ0
  have hdd : ((d : ℤ) : ZMod d) ≠ (S.A : ZMod d) := by
    rw [Int.cast_natCast, ZMod.natCast_self]; exact Ne.symm hρ0
  have hlw : -S.w ≤ l := by omega
  have t1 := S.tested (i + d) 0 l (by omega) (by omega) (by omega) (by omega) hlw
    (by omega) (by omega) h0d hlρ (fun h => absurd (hcast ▸ h) hiρ)
  have t2 := S.tested i d l hi (by omega) (by omega) (by omega) hlw
    (by omega) (by omega) hdd hlρ (fun h => absurd h hiρ)
  have hxl : S.x l = -S.x (i + d) := by
    rw [show l = S.A - S.σ - (i + d) by omega, S.x_skew]
  have hCd : S.C d = S.B 0 := by
    rw [S.C_eq d (by omega) (by omega) (fun ⟨_, b⟩ => hρ0 ?_), Int.cast_natCast,
      ZMod.natCast_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using Int.dvd_add b (dvd_refl (d : ℤ))
  unfold Triple at t1 t2
  rw [hCi', hxl, S.C_zero 0 le_rfl] at t1
  rw [hCd, hxl, hCi, ← S.zero_period h0] at t2
  have key : (S.B 0 + S.C l) * (S.x i - S.x (i + d)) = 0 := by linear_combination t2 - t1
  have hCl : S.C l = -S.B 0 :=
    eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 key).resolve_right (sub_ne_zero.2 hne))
  have hl0 : 0 < l := by
    by_contra h
    rw [S.C_zero l (by omega)] at hCl
    exact h0 (neg_eq_zero.1 hCl.symm)
  have hBt : S.B ((i + S.σ : ℤ) : ZMod d) = S.B 0 := by
    rw [S.C_eq_B hlw (by omega) hlρ (Or.inl hl0.ne'), hlσ, S.B_odd] at hCl
    exact neg_injective hCl
  have hiσ' : -S.σ < i := by
    by_contra h
    have : i + S.σ ≠ 0 := by
      intro h'
      apply hiσ
      rw [show i = -S.σ by omega, Int.cast_neg]
    rw [S.B_blank (i + S.σ) (by omega) (by omega)] at hBt
    exact h0 hBt.symm
  refine ⟨?_, hBt, hiσ', by omega⟩
  have hCt : S.C (i + S.σ) = S.B 0 := by
    rw [S.C_eq (i + S.σ) (by omega) (by omega) (fun ⟨_, b⟩ => hρ0 ?_), hBt]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rename_i a
    simpa using Int.dvd_add b a
  have hCt' : S.C (i + d + S.σ) = S.B 0 := by
    have e : ((i + d + S.σ : ℤ) : ZMod d) = ((i + S.σ : ℤ) : ZMod d) := by
      push_cast; rw [ZMod.natCast_self]; ring
    rw [S.C_eq (i + d + S.σ) (by omega) (by omega) (fun ⟨_, b⟩ => hρ0 ?_), e, hBt]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rename_i a
    simpa using Int.dvd_add b a
  have z1 := S.zero_test (i := i) (by omega) (by omega) hiρ hiσ
  have z2 := S.zero_test (i := i + d) (by omega) (by omega) (by rwa [hcast]) (by rwa [hcast])
  rw [hCi, hCt] at z1
  rw [hCi', hCt'] at z2
  have : (S.x i - S.x (i + d)) * (S.B i + S.B 0) = 0 := by linear_combination z2 - z1
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))

theorem period_ne_zero (h0 : S.B 0 ≠ 0) (i : ℤ) (hi : -S.w ≤ i)
    (hiA : 2 * i ≤ S.A - S.σ - d)
    (hiρ : (i : ZMod d) ≠ (S.A : ZMod d)) (hiσ : (i : ZMod d) ≠ -(S.σ : ZMod d)) :
    S.x i = S.x (i + d) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hA := S.hA
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [zero_add]
    exact S.zero_period h0
  by_contra hne
  obtain ⟨hBi, hBt, hiσ', hiup⟩ :=
    S.difference_levels h0 i hi hi0 (by omega) hiρ hiσ hne
  obtain ⟨ρ, ρ0, ρd, hρ⟩ := S.center_ne_zero_case h0
  have hBρ : S.B (S.A : ZMod d) = -S.B 0 := by
    have := S.B_odd 0
    rwa [sub_zero] at this
  have hσ0 : ((i + S.σ : ℤ) : ZMod d) ≠ 0 := by
    intro h
    apply hiσ
    push_cast at h
    linear_combination h
  obtain ⟨r, hr0, hrt, hrb, hmove⟩ := exists_moving_of_ne_zero S.B (S.A : ZMod d)
    ((i + S.σ : ℤ) : ZMod d) S.B_odd h0 hBt S.B_per hσ0
  set v : ℤ := (r.val : ℤ) with hv
  have hvr : (v : ZMod d) = r := by simp [v]
  have hv0 : 0 < v := by
    have : r.val ≠ 0 := fun h => hr0 ((ZMod.val_eq_zero r).1 h)
    omega
  have hvd : v < d := by have := ZMod.val_lt r; omega
  obtain ⟨j, hjr, hj0, hjw, hjd, hl0, hlA⟩ : ∃ j : ℤ, (j : ZMod d) = r ∧ j ≠ 0 ∧ -S.w ≤ j ∧
      j < d ∧ 0 < S.A - S.σ - d - i - j ∧ S.A - S.σ - d - i - j < S.A := by
    by_cases h : v < S.A - S.σ - d - i
    · exact ⟨v, hvr, by omega, by omega, hvd, by omega, by omega⟩
    · exact ⟨v - d, by rw [cast_sub_d, hvr], by omega, by omega, by omega, by omega, by omega⟩
  set l := S.A - S.σ - d - i - j with hl
  have hcast := cast_add_d (d := d) i
  have hlr : (l : ZMod d) = (S.A : ZMod d) - (r + ((i + S.σ : ℤ) : ZMod d)) := by
    rw [hl]
    push_cast
    rw [hjr, ZMod.natCast_self]
    ring
  have hlρ : (l : ZMod d) ≠ (S.A : ZMod d) := by
    intro h
    rw [hlr] at h
    exact hrt (by linear_combination -h)
  have hjρ : (j : ZMod d) ≠ (S.A : ZMod d) := fun h => hrb (by rw [← hjr, h, hBρ])
  have hCl : S.C l = -S.B (r + ((i + S.σ : ℤ) : ZMod d)) := by
    rw [S.C_eq_B (by omega) (by omega) hlρ (Or.inl hl0.ne'), hlr, S.B_odd]
  have hCj : S.C j = S.B r := by
    rw [S.C_eq_B hjw (by omega) hjρ (Or.inl hj0), hjr]
  have hCj' : S.C (j + d) = S.B r := by
    rw [S.C_eq_B (by omega) (by omega) (by rwa [cast_add_d])
      (Or.inl (by omega)), cast_add_d, hjr]
  have hCi : S.C i = S.B i := S.C_eq_B hi (by omega) hiρ (Or.inl hi0)
  have hCi' : S.C (i + d) = S.B i := by
    rw [S.C_eq_B (by omega) (by omega) (by rwa [hcast]) (Or.inl (by omega)), hcast]
  have t1 := S.tested (i + d) j l (by omega) (by omega) hjw (by omega) (by omega)
    (by omega) (by omega) hjρ hlρ (fun h => absurd (hcast ▸ h) hiρ)
  have t2 := S.tested i (j + d) l hi (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by rwa [cast_add_d]) hlρ (fun h => absurd h hiρ)
  have sub := S.subtraction (i := i) (j := j) (by rw [hCi, hCi']) (by rw [hCj, hCj']) l t1 t2
  have second : (S.x j - S.x (j + d)) * (S.C l + S.C i) = 0 := by
    by_cases hjσ : (j : ZMod d) = -(S.σ : ZMod d)
    · have : r + ((i + S.σ : ℤ) : ZMod d) = i := by
        rw [← hjr, hjσ]
        push_cast
        ring
      rw [hCl, hCi, this, neg_add_cancel, mul_zero]
    · have : S.x j = S.x (j + d) := by
        by_contra h
        obtain ⟨h1, -⟩ := S.difference_levels h0 j hjw hj0 (by omega) hjρ hjσ h
        exact hrb (hjr ▸ h1)
      rw [this, sub_self, zero_mul]
  rw [second, add_zero, hCj, hCl] at sub
  have : S.B r + -S.B (r + ((i + S.σ : ℤ) : ZMod d)) ≠ 0 := by
    rw [← sub_eq_add_neg, sub_ne_zero]
    exact Ne.symm hmove
  exact hne (sub_eq_zero.1 ((mul_eq_zero.1 sub).resolve_right this)).symm

/-- Successive regular lifts agree through `A - 1`. -/
theorem period (i : ℤ) (hi : -S.w ≤ i) (hiA : i + d ≤ S.A - 1)
    (hiρ : (i : ZMod d) ≠ (S.A : ZMod d)) (hiσ : (i : ZMod d) ≠ -(S.σ : ZMod d)) :
    S.x i = S.x (i + d) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have half : ∀ i : ℤ, -S.w ≤ i → 2 * i ≤ S.A - S.σ - d →
      (i : ZMod d) ≠ (S.A : ZMod d) → (i : ZMod d) ≠ -(S.σ : ZMod d) → S.x i = S.x (i + d) := by
    intro i hi hiA hiρ hiσ
    by_cases h0 : S.B 0 = 0
    · exact S.period_zero h0 i hi hiA hiρ hiσ
    · exact S.period_ne_zero h0 i hi hiA hiρ hiσ
  by_cases h : 2 * i ≤ S.A - S.σ - d
  · exact half i hi h hiρ hiσ
  have e : ((S.A - S.σ - d - i : ℤ) : ZMod d) = (S.A : ZMod d) - S.σ - i := by
    push_cast; rw [ZMod.natCast_self]; ring
  have hA := S.hA
  have r := half (S.A - S.σ - d - i) (by omega) (by omega)
    (fun h' => hiσ (by rw [e] at h'; linear_combination -h'))
    (fun h' => hiρ (by rw [e] at h'; linear_combination -h'))
  rw [show S.A - S.σ - d - i = S.A - S.σ - (i + d) by ring, S.x_skew,
    show S.A - S.σ - (i + d) + d = S.A - S.σ - i by ring, S.x_skew] at r
  exact (neg_injective r).symm

end Strip
end Strip

section Completion

variable {d : ℕ} [NeZero d]

/-- The representative of a residue in `[L, L + d)`. -/
def repFrom (L : ℤ) (r : ZMod d) : ℤ := L + ((r - L).val : ℤ)

theorem repFrom_cast (L : ℤ) (r : ZMod d) : ((repFrom L r : ℤ) : ZMod d) = r := by
  simp [repFrom]

theorem le_repFrom (L : ℤ) (r : ZMod d) : L ≤ repFrom L r := by
  simp only [repFrom]; omega

theorem repFrom_lt (L : ℤ) (r : ZMod d) : repFrom L r < L + d := by
  have := ZMod.val_lt (r - (L : ZMod d))
  simp only [repFrom]; omega

/-- A sum of three bounded increments. -/
theorem distribute (n M₁ M₂ M₃ : ℤ) (h : 0 ≤ n) (hn : n ≤ M₁ + M₂ + M₃) (h1 : 0 ≤ M₁)
    (h2 : 0 ≤ M₂) (h3 : 0 ≤ M₃) :
    ∃ a b c, 0 ≤ a ∧ a ≤ M₁ ∧ 0 ≤ b ∧ b ≤ M₂ ∧ 0 ≤ c ∧ c ≤ M₃ ∧ a + b + c = n :=
  ⟨min n M₁, min (n - min n M₁) M₂, n - min n M₁ - min (n - min n M₁) M₂,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace Strip

variable (S : Strip K d)

/-- The representative `s` of the center class in `[-σ, d - σ)`. -/
def s : ℤ := repFrom (-S.σ) (S.A : ZMod d)

theorem s_cast : (S.s : ZMod d) = (S.A : ZMod d) := repFrom_cast _ _

theorem s_bounds : -S.σ ≤ S.s ∧ S.s < d - S.σ := by
  have h1 := le_repFrom (-S.σ) (S.A : ZMod d)
  have h2 := repFrom_lt (-S.σ) (S.A : ZMod d)
  unfold s
  omega

/-- The completion of the regular values of `x` to the cycle. -/
def F (r : ZMod d) : K :=
  if r = (S.A : ZMod d) then S.x S.s
  else if r = -(S.σ : ZMod d) then -S.x S.s
  else S.x (repFrom (-S.w) r)

theorem F_center : S.F (S.A : ZMod d) = S.x S.s := if_pos rfl

theorem F_axis : S.F (-(S.σ : ZMod d)) = -S.x S.s := by
  unfold F
  split_ifs with h h'
  rotate_right
  · exact absurd rfl h'
  rotate_left
  · rfl
  · have : S.s = -S.σ := by
      unfold s repFrom
      rw [← h]
      simp
    rw [this, S.x_zero _ le_rfl, neg_zero]

variable [CharZero K]

theorem x_add_mul {r : ZMod d} (h1 : r ≠ (S.A : ZMod d)) (h2 : r ≠ -(S.σ : ZMod d))
    (i : ℤ) (hi : -S.w ≤ i) (hr : (i : ZMod d) = r) :
    ∀ n : ℕ, i + n * d ≤ S.A - 1 → S.x (i + n * d) = S.x i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have e : i + ((n + 1 : ℕ) : ℤ) * d = i + n * d + d := by push_cast; ring
    rw [e] at h ⊢
    have c : ((i + n * d : ℤ) : ZMod d) = r := by simp [hr]
    have hnd : 0 ≤ (n : ℤ) * d := by positivity
    rw [← S.period (i + n * d) (by omega) h (by rwa [c]) (by rwa [c]), ih (by omega)]

theorem x_eq_F (i : ℤ) (hi : -S.w ≤ i) (hiA : i ≤ S.A - 1)
    (h1 : (i : ZMod d) ≠ (S.A : ZMod d)) (h2 : (i : ZMod d) ≠ -(S.σ : ZMod d)) :
    S.x i = S.F i := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  unfold F
  rw [if_neg h1, if_neg h2]
  set j := repFrom (-S.w) (i : ZMod d) with hj
  have hjc : (j : ZMod d) = i := repFrom_cast _ _
  have hj1 : -S.w ≤ j := le_repFrom _ _
  have hj2 : j < -S.w + d := repFrom_lt _ _
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ i - j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hjc, sub_self]
  have hq0 : 0 ≤ q := by
    by_contra h
    have : (d : ℤ) * q ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  lift q to ℕ using hq0
  have e : i = j + q * d := by linear_combination hq
  have := S.x_add_mul h1 h2 j hj1 hjc q (by omega)
  rwa [← e] at this

theorem F_odd (r : ZMod d) : S.F ((S.A : ZMod d) - S.σ - r) = -S.F r := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  by_cases h1 : r = (S.A : ZMod d)
  · rw [h1, show (S.A : ZMod d) - S.σ - S.A = -(S.σ : ZMod d) by ring, F_axis, F_center]
  by_cases h2 : r = -(S.σ : ZMod d)
  · rw [h2, show (S.A : ZMod d) - S.σ - -(S.σ : ZMod d) = S.A by ring, F_axis, F_center, neg_neg]
  set i := repFrom (1 - S.σ) r with hi
  have hic : (i : ZMod d) = r := repFrom_cast _ _
  have hi1 : 1 - S.σ ≤ i := le_repFrom _ _
  have hi2 : i < 1 - S.σ + d := repFrom_lt _ _
  have c : ((S.A - S.σ - i : ℤ) : ZMod d) = (S.A : ZMod d) - S.σ - r := by push_cast; rw [hic]
  rw [← c, ← hic, ← S.x_eq_F _ (by omega) (by omega)
    (by rw [c]; intro h; exact h2 (by linear_combination -h))
    (by rw [c]; intro h; exact h1 (by linear_combination -h)),
    ← S.x_eq_F i (by omega) (by omega) (by rwa [hic]) (by rwa [hic]), S.x_skew]

theorem sum_B : ∑ r, S.B r = 0 := by
  have h : ∑ r, S.B ((S.A : ZMod d) - r) = ∑ r, S.B r :=
    Equiv.sum_comp (Equiv.subLeft (S.A : ZMod d)) S.B
  simp only [S.B_odd, sum_neg_distrib] at h
  have : (2 : K) * ∑ r, S.B r = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem sum_F : ∑ r, S.F r = 0 := by
  have h : ∑ r, S.F ((S.A : ZMod d) - S.σ - r) = ∑ r, S.F r :=
    Equiv.sum_comp (Equiv.subLeft ((S.A : ZMod d) - S.σ)) S.F
  simp only [S.F_odd, sum_neg_distrib] at h
  have : (2 : K) * ∑ r, S.F r = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

theorem C_s : S.C S.s = S.B (S.A : ZMod d) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  obtain ⟨s1, s2⟩ := S.s_bounds
  by_cases h : (S.A : ZMod d) = 0
  · have h0 : S.B 0 = 0 := by
      have := S.B_odd 0
      rw [h, sub_zero] at this
      have h2 : (2 : K) * S.B 0 = 0 := by rw [two_mul]; nth_rw 2 [this]; ring
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    have : S.s = 0 := by
      have hd : (d : ℤ) ∣ S.s := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, S.s_cast, h]
      exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    rw [this, S.C_zero 0 le_rfl, h, h0]
  have hs0 : S.s ≠ 0 := fun h' => h (by rw [← S.s_cast, h', Int.cast_zero])
  rcases lt_or_gt_of_ne hs0 with h' | h'
  · rw [S.C_zero _ h'.le, ← S.s_cast, S.B_blank _ (by omega) (by omega)]
  · rw [S.C_eq _ h' (by omega) (fun ⟨a, b⟩ => h ?_), S.s_cast]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using Int.dvd_add b a

/-- A base lift of each residue, with the number of periods it can be raised by. -/
theorem base_lift : ∃ L : ℤ, -S.w ≤ L ∧ (L = 1 ∨ (S.B 0 = 0 ∧ L = -S.w)) ∧
    ∀ a b c : ℤ, (a < L + d ∨ a = S.s) → b < L + d → c < L + d →
      (d : ℤ) ∣ S.A - S.σ - (a + b + c) → a + b + c ≤ S.A - S.σ := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  obtain ⟨s1, s2⟩ := S.s_bounds
  have hA := S.hA
  by_cases h0 : S.B 0 = 0
  · exact ⟨-S.w, le_rfl, Or.inr ⟨h0, rfl⟩, fun a b c _ _ _ _ => by omega⟩
  obtain ⟨ρ, ρ0, ρd, hρ⟩ := S.center_ne_zero_case h0
  have hA' : 3 * (d : ℤ) + ρ ≤ S.A := by
    have : (d : ℤ) ∣ S.A - ρ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hρ, sub_self]
    obtain ⟨q, hq⟩ := this
    have : 2 < q := by
      by_contra h
      have : (d : ℤ) * q ≤ d * 2 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have : (d : ℤ) * 3 ≤ d * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  refine ⟨1, by omega, Or.inl rfl, fun a b c ha hb hc h => ?_⟩
  by_contra hcon
  have := Int.le_of_dvd (by omega : 0 < a + b + c - (S.A - S.σ)) (dvd_sub_comm.1 h)
  have ha' : a ≤ d := by
    rcases ha with ha | ha <;> omega
  omega

/-- The cyclic equation for `F` and `B`, on triples with at most one argument at the center. -/
theorem cyclic_of_two {a b c : ZMod d} (habc : a + b + c = (S.A : ZMod d) - S.σ)
    (hb : b ≠ (S.A : ZMod d)) (hc : c ≠ (S.A : ZMod d)) : Triple S.F S.B a b c := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hA := S.hA
  obtain ⟨s1, s2⟩ := S.s_bounds
  obtain ⟨L, hL, hL', hbase⟩ := S.base_lift
  have lift : ∀ r : ZMod d, ∃ i₀ M : ℤ, (i₀ : ZMod d) = r ∧ -S.w ≤ i₀ ∧ 0 ≤ M ∧
      i₀ + d * M ≤ S.A - 1 ∧ L ≤ i₀ ∧ i₀ < L + d ∧ S.A - d ≤ i₀ + d * M := by
    intro r
    have h1 := le_repFrom L r
    have h2 := repFrom_lt L r
    have hd : (0 : ℤ) < d := by omega
    have hL1 : L ≤ 1 := by rcases hL' with h | ⟨-, h⟩ <;> omega
    have e := Int.mul_ediv_add_emod (S.A - 1 - repFrom L r) d
    have m0 := Int.emod_nonneg (S.A - 1 - repFrom L r) hd.ne'
    have m1 := Int.emod_lt_of_pos (S.A - 1 - repFrom L r) hd
    exact ⟨repFrom L r, (S.A - 1 - repFrom L r) / d, repFrom_cast L r, by omega,
      Int.ediv_nonneg (by omega) hd.le, by omega, h1, h2, by omega⟩
  have place : ∀ (r : ZMod d) (i : ℤ), (i : ZMod d) = r → r ≠ (S.A : ZMod d) → -S.w ≤ i →
      i ≤ S.A - 1 → L ≤ i → S.C i = S.B r := by
    intro r i hir hr h1 h2 h3
    rw [S.C_eq_B h1 h2 (by rwa [hir]), hir]
    rcases hL' with h | ⟨h, -⟩
    · exact Or.inl (by omega)
    · exact Or.inr h
  -- the first position: the grid representative, or a private lift
  obtain ⟨i₀, M₁, ic, iw, M0, itop, imax, imin, ilt, iC⟩ : ∃ i₀ M : ℤ, (i₀ : ZMod d) = a ∧
      -S.w ≤ i₀ ∧ 0 ≤ M ∧ i₀ + d * M ≤ S.A - 1 ∧ S.A - S.σ - 2 * (S.A - d) ≤ i₀ + d * M ∧
      ((a ≠ (S.A : ZMod d) ∧ L ≤ i₀ ∧ i₀ < L + d) ∨ (a = (S.A : ZMod d) ∧ i₀ = S.s ∧ M = 0)) ∧
      True ∧ True := by
    by_cases ha : a = (S.A : ZMod d)
    · exact ⟨S.s, 0, by rw [S.s_cast, ha], by omega, le_rfl, by omega, by omega,
        Or.inr ⟨ha, rfl, rfl⟩, trivial, trivial⟩
    · obtain ⟨i₀, M, h1, h2, h3, h4, h5, h6, h7⟩ := lift a
      exact ⟨i₀, M, h1, h2, h3, h4, by omega, Or.inl ⟨ha, h5, h6⟩, trivial, trivial⟩
  obtain ⟨j₀, M₂, jc, jw, N0, jtop, jL, jlt, jmax⟩ := lift b
  obtain ⟨k₀, M₃, kc, kw, P0, ktop, kL, klt, kmax⟩ := lift c
  have hdiv : (d : ℤ) ∣ S.A - S.σ - (i₀ + j₀ + k₀) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ic, jc, kc, habc, sub_self]
  have hlow : i₀ + j₀ + k₀ ≤ S.A - S.σ := by
    refine hbase i₀ j₀ k₀ ?_ jlt klt hdiv
    rcases imin with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨n, hn⟩ := hdiv
  have hn0 : 0 ≤ n := by
    by_contra h
    have : (d : ℤ) * n ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hmax : S.A - S.σ ≤ (i₀ + d * M₁) + (j₀ + d * M₂) + (k₀ + d * M₃) := by omega
  have hnM : n ≤ M₁ + M₂ + M₃ := by
    by_contra h
    have : (d : ℤ) * (M₁ + M₂ + M₃ + 1) ≤ d * n := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e : (d : ℤ) * (M₁ + M₂ + M₃ + 1) = d * M₁ + d * M₂ + d * M₃ + d := by ring
    omega
  obtain ⟨p, q, r, p0, p1, q0, q1, r0, r1, hpqr⟩ := distribute n M₁ M₂ M₃ hn0 hnM M0 N0 P0
  have mono : ∀ u v : ℤ, 0 ≤ u → u ≤ v → 0 ≤ (d : ℤ) * u ∧ (d : ℤ) * u ≤ d * v := fun u v h h' =>
    ⟨mul_nonneg (by omega) h, mul_le_mul_of_nonneg_left h' (by omega)⟩
  obtain ⟨p2, p3⟩ := mono p M₁ p0 p1
  obtain ⟨q2, q3⟩ := mono q M₂ q0 q1
  obtain ⟨r2, r3⟩ := mono r M₃ r0 r1
  set i := i₀ + d * p with hi
  set j := j₀ + d * q with hj
  set k := k₀ + d * r with hk
  have ic' : (i : ZMod d) = a := by simp [i, ic]
  have jc' : (j : ZMod d) = b := by simp [j, jc]
  have kc' : (k : ZMod d) = c := by simp [k, kc]
  have hsum : i + j + k = S.A - S.σ := by
    have e : (d : ℤ) * p + d * q + d * r = d * n := by rw [← hpqr]; ring
    omega
  have gridi : a = (S.A : ZMod d) → i = S.s := by
    intro ha
    rcases imin with ⟨h, -⟩ | ⟨-, h, hM⟩
    · exact absurd ha h
    · have : p = 0 := by omega
      rw [hi, this, mul_zero, add_zero, h]
  have test := S.tested i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hsum (by rwa [jc']) (by rwa [kc']) (fun h => by rw [gridi (ic' ▸ h)]; omega)
  have Ci : S.C i = S.B a := by
    rcases imin with ⟨h, h1, -⟩ | ⟨h, -, -⟩
    · exact place a i ic' h (by omega) (by omega) (by omega)
    · rw [gridi h, S.C_s, h]
  have Cj : S.C j = S.B b := place b j jc' hb (by omega) (by omega) (by omega)
  have Ck : S.C k = S.B c := place c k kc' hc (by omega) (by omega) (by omega)
  have term : ∀ (u v w : ZMod d) (t : ℤ), (t : ZMod d) = u → -S.w ≤ t → t ≤ S.A - 1 →
      (u = (S.A : ZMod d) → t = S.s) → u + v + w = (S.A : ZMod d) - S.σ →
      S.x t * (S.B v + S.B w) = S.F u * (S.B v + S.B w) := by
    intro u v w t htu h1 h2 hg huvw
    by_cases hu : u = (S.A : ZMod d)
    · rw [hg hu, hu, F_center]
    by_cases hu' : u = -(S.σ : ZMod d)
    · have : w = (S.A : ZMod d) - v := by rw [hu'] at huvw; linear_combination huvw
      rw [this, S.B_odd, add_neg_cancel, mul_zero, mul_zero]
    · rw [S.x_eq_F t h1 h2 (by rwa [htu]) (by rwa [htu]), htu]
  have gridj : b = (S.A : ZMod d) → j = S.s := fun h => absurd h hb
  have gridk : c = (S.A : ZMod d) → k = S.s := fun h => absurd h hc
  unfold Triple at test ⊢
  rw [Ci, Cj, Ck, term a b c i ic' (by omega) (by omega) gridi habc,
    term b c a j jc' (by omega) (by omega) gridj (by linear_combination habc),
    term c a b k kc' (by omega) (by omega) gridk (by linear_combination habc)] at test
  exact test

/-- The cyclic equation `eq:small-triple` for `F` and `B` on every triple. -/
theorem cyclic {a b c : ZMod d} (habc : a + b + c = (S.A : ZMod d) - S.σ) :
    Triple S.F S.B a b c := by
  classical
  have rot : ∀ x y z : ZMod d, Triple S.F S.B x y z → Triple S.F S.B y z x := by
    intro x y z h; unfold Triple at h ⊢; linear_combination h
  have swap : ∀ x y z : ZMod d, Triple S.F S.B x y z → Triple S.F S.B x z y := by
    intro x y z h; unfold Triple at h ⊢; linear_combination h
  have good : ∀ x y z : ZMod d, x + y + z = (S.A : ZMod d) - S.σ →
      (y ≠ S.A ∧ z ≠ S.A) ∨ (z ≠ S.A ∧ x ≠ S.A) ∨ (x ≠ S.A ∧ y ≠ S.A) →
      Triple S.F S.B x y z := by
    intro x y z h hc
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact S.cyclic_of_two h h1 h2
    · exact rot _ _ _ (rot _ _ _ (S.cyclic_of_two (a := y) (by linear_combination h) h1 h2))
    · exact rot _ _ _ (S.cyclic_of_two (a := z) (by linear_combination h) h1 h2)
  by_cases hg : (b ≠ S.A ∧ c ≠ S.A) ∨ (c ≠ S.A ∧ a ≠ S.A) ∨ (a ≠ S.A ∧ b ≠ S.A)
  · exact good a b c habc hg
  -- two arguments sit at the center: sum over all ordered triples
  set A : ZMod d := (S.A : ZMod d) with hA
  set c₀ : ZMod d := A - S.σ - A - A with hc₀
  set E : K := S.F A * (S.B A + S.B c₀) + S.F A * (S.B c₀ + S.B A) + S.F c₀ * (S.B A + S.B A)
    with hE
  set T : ZMod d → ZMod d → K := fun u v =>
    S.F u * (S.B v + S.B (A - S.σ - u - v)) + S.F v * (S.B (A - S.σ - u - v) + S.B u) +
      S.F (A - S.σ - u - v) * (S.B u + S.B v) with hT
  have hTE : Triple S.F S.B a b c := by
    have E0 : E = 0 := by
      have total : ∑ u, ∑ v, T u v = 0 := by
        have sB : ∀ e : ZMod d, ∑ v, S.B (e - v) = 0 := fun e => by
          rw [← S.sum_B]; exact Equiv.sum_comp (Equiv.subLeft e) S.B
        have sF : ∀ e : ZMod d, ∑ v, S.F (e - v) = 0 := fun e => by
          rw [← S.sum_F]; exact Equiv.sum_comp (Equiv.subLeft e) S.F
        have h1 : ∑ u, ∑ v, S.F u * S.B v = 0 := by
          simp [← mul_sum, S.sum_B]
        have h2 : ∑ u, ∑ v, S.F u * S.B (A - S.σ - u - v) = 0 := by
          simp [← mul_sum, sB]
        have h3 : ∑ u, ∑ v, S.F v * S.B (A - S.σ - u - v) = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun v _ => ?_
          rw [← mul_sum]
          have : ∀ u, A - S.σ - u - v = A - S.σ - v - u := fun u => by ring
          simp [this, sB]
        have h4 : ∑ u, ∑ v, S.F v * S.B u = 0 := by
          rw [sum_comm]; simp [← mul_sum, S.sum_B]
        have h5 : ∑ u, ∑ v, S.F (A - S.σ - u - v) * S.B u = 0 := by
          simp [← sum_mul, sF]
        have h6 : ∑ u, ∑ v, S.F (A - S.σ - u - v) * S.B v = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun v _ => ?_
          rw [← sum_mul]
          have : ∀ u, A - S.σ - u - v = A - S.σ - v - u := fun u => by ring
          simp [this, sF]
        simp only [hT, mul_add, sum_add_distrib, h1, h2, h3, h4, h5, h6, add_zero]
      set P : Finset (ZMod d × ZMod d) := {(A, A), (A, c₀), (c₀, A)} with hP
      have on : ∀ p ∈ P, T p.1 p.2 = E := by
        intro p hp
        simp only [hP, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · simp only [hT, hE, ← hc₀]
        · have : A - S.σ - A - c₀ = A := by rw [hc₀]; ring
          simp only [hT, hE, this]; ring
        · have : A - S.σ - c₀ - A = A := by rw [hc₀]; ring
          simp only [hT, hE, this]; ring
      have off : ∀ p ∉ P, T p.1 p.2 = 0 := by
        rintro ⟨u, v⟩ hp
        have h := good u v (A - S.σ - u - v) (by ring) (by
          by_contra hc
          apply hp
          simp only [hP, mem_insert, mem_singleton, Prod.mk.injEq]
          simp only [ne_eq, not_or, not_and_or, not_not] at hc
          obtain ⟨h1, h2, h3⟩ := hc
          by_cases hu : u = A
          · by_cases hv : v = A
            · exact Or.inl ⟨hu, hv⟩
            · have hw : A - S.σ - u - v = A := h1.resolve_left hv
              refine Or.inr (Or.inl ⟨hu, ?_⟩)
              rw [hu] at hw
              rw [hc₀]
              linear_combination -hw
          · have hv : v = A := h3.resolve_left hu
            have hw : A - S.σ - u - v = A := h2.resolve_right hu
            refine Or.inr (Or.inr ⟨?_, hv⟩)
            rw [hv] at hw
            rw [hc₀]
            linear_combination -hw)
        exact h
      rw [← Fintype.sum_prod_type'] at total
      rw [← sum_subset (subset_univ P) (fun p _ hp => off p hp),
        sum_congr rfl on, sum_const, nsmul_eq_mul] at total
      refine (mul_eq_zero.1 total).resolve_left ?_
      exact Nat.cast_ne_zero.2 (card_pos.2 ⟨(A, A), by simp [hP]⟩).ne'
    have two : (a = A ∧ b = A) ∨ (b = A ∧ c = A) ∨ (c = A ∧ a = A) := by
      simp only [ne_eq, not_or, not_and_or, not_not] at hg
      tauto
    unfold Triple
    have third : ∀ z : ZMod d, A + A + z = A - S.σ → z = c₀ := fun z h => by
      rw [hc₀]; linear_combination h
    rcases two with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, third c (by rw [← habc, h1, h2])]
      linear_combination E0
    · rw [h1, h2, third a (by rw [← habc, h1, h2]; ring)]
      linear_combination E0
    · rw [h1, h2, third b (by rw [← habc, h1, h2]; ring)]
      linear_combination E0
  exact hTE

end Strip
end Completion

section Period

variable {d : ℕ} [NeZero d]

/-- A function on `ZMod d` with period `k` takes its values from the residues modulo `k`. -/
theorem periodic_val_castHom {α : Type*} {k : ℕ} [NeZero k] (hk : k ∣ d) (G : ZMod d → α)
    (hG : ∀ r, G (r + k) = G r) (z : ZMod d) :
    G (((ZMod.castHom hk (ZMod k) z).val : ℕ) : ZMod d) = G z := by
  have mul : ∀ (n : ℕ) (r : ZMod d), G (r + ((n * k : ℕ) : ZMod d)) = G r := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro r
      rw [show r + (((n + 1) * k : ℕ) : ZMod d) = r + ((n * k : ℕ) : ZMod d) + k by
        push_cast; ring, hG, ih]
  have e : (ZMod.castHom hk (ZMod k) z).val = z.val % k := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have : z = ((z.val % k : ℕ) : ZMod d) + (((z.val / k) * k : ℕ) : ZMod d) := by
    rw [← Nat.cast_add, Nat.mod_add_div', ZMod.natCast_zmod_val]
  rw [e]
  conv_rhs => rw [this]
  rw [mul]

/-- The fiber of the reduction modulo `k` is an arithmetic progression. -/
theorem sum_fiber {M : Type*} [AddCommMonoid M] {k : ℕ} [NeZero k] (hk : k ∣ d)
    (G : ZMod d → M) (z : ZMod d) :
    ∑ w ∈ univ.filter (fun w => ZMod.castHom hk (ZMod k) w = ZMod.castHom hk (ZMod k) z), G w
      = ∑ m ∈ range (d / k), G (z + ((m * k : ℕ) : ZMod d)) := by
  classical
  set π := ZMod.castHom hk (ZMod k) with hπ
  have hk0 : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hdk : d / k * k = d := Nat.div_mul_cancel hk
  have img : univ.filter (fun w => π w = π z)
      = (range (d / k)).image (fun m => z + ((m * k : ℕ) : ZMod d)) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      have h0 : π (w - z) = 0 := by rw [map_sub, h, sub_self]
      have hdvd : k ∣ (w - z).val := by
        rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
        exact h0
      refine ⟨(w - z).val / k, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hk0, hdk]
        exact ZMod.val_lt _
      · rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
        ring
    · rintro ⟨m, -, rfl⟩
      rw [map_add, map_natCast]
      simp
  rw [img, sum_image]
  intro m hm m' hm' h
  simp only [coe_range, Set.mem_Iio] at hm hm'
  have lt : ∀ n, n < d / k → n * k < d := fun n hn =>
    hdk ▸ Nat.mul_lt_mul_of_pos_right hn hk0
  have := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast_of_lt (lt m hm), ZMod.val_natCast_of_lt (lt m' hm')] at this
  exact Nat.eq_of_mul_eq_mul_right hk0 this

namespace Strip

variable (S : Strip K d) [CharZero K]

theorem d_gt_one (S : Strip K d) : 1 < d := by
  obtain ⟨b1, b2, b3, -⟩ := S.bounds
  omega

/-- The completion has a proper period `k` when it is nonzero. -/
theorem exists_period (H : CyclicSeparation K) (hF : S.F ≠ 0) :
    ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ (k : ℤ) ∣ S.A ∧ (∀ r, S.F (r + k) = S.F r) ∧
      (∀ t : ℕ, (∀ r, S.F (r + t) = S.F r) → k ∣ t) ∧
      (∀ i : ZMod d, ¬ k ∣ i.val →
        ((d / k : ℕ) : K) * S.B i = ∑ m ∈ range (d / k), S.B (i + ((m * k : ℕ) : ZMod d))) := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  set a : ZMod d := (S.A : ZMod d) with ha
  have hB : S.B ≠ 0 := by
    intro h
    have : (1 : ZMod d) = 0 := S.B_per 1 (fun r => by rw [h]; rfl)
    have : Fact (1 < d) := ⟨S.d_gt_one⟩
    exact one_ne_zero ‹(1 : ZMod d) = 0›
  have hA' : (fun r => S.F (a - r)) ≠ 0 := by
    intro h
    exact hF (funext fun r => by simpa using congrFun h (a - r))
  have hB' : (fun r => S.B (a - r)) ≠ 0 := by
    intro h
    exact hB (funext fun r => by simpa using congrFun h (a - r))
  obtain ⟨k, k1, kd, kdvd, kq, kper, kleast, kavg⟩ := H d (fun r => S.F (a - r))
    (fun r => S.B (a - r)) (a + S.σ) a hA' hB'
    (fun i => by
      show S.F (a - (a + S.σ - i)) = -S.F (a - i)
      rw [show a - (a + S.σ - i) = a - S.σ - (a - i) by ring, ha, S.F_odd])
    (fun i => by
      show S.B (a - (a - i)) = -S.B (a - i)
      rw [ha, S.B_odd])
    (fun i j l h => by
      have := S.cyclic (a := a - i) (b := a - j) (c := a - l)
        (by rw [← ha]; linear_combination -h)
      exact this)
    (fun h hh => by
      refine neg_eq_zero.1 (S.B_per _ fun r => ?_)
      have := hh (a - r)
      rwa [show a - (a - r + h) = r + -h by ring, show a - (a - r) = r by ring] at this)
  have hkA : (k : ℤ) ∣ S.A := by
    have h1 : (d : ℤ) ∣ S.A - a.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ha, sub_self]
    have h2 := Int.dvd_add (dvd_trans (Int.natCast_dvd_natCast.2 kdvd) h1)
      (Int.natCast_dvd_natCast.2 kq)
    rwa [sub_add_cancel] at h2
  have Fper : ∀ r, S.F (r + k) = S.F r := by
    intro r
    have := kper (a - r - k)
    rw [show a - (a - r - k + k) = r by ring, show a - (a - r - k) = r + k by ring] at this
    exact this.symm
  refine ⟨k, k1, kd, kdvd, hkA, Fper, fun t ht => ?_, fun i hi => ?_⟩
  · refine kleast t (fun r => ?_)
    show S.F (a - (r + t)) = S.F (a - r)
    have := ht (a - (r + t))
    rw [show a - (r + t) + t = a - r by ring] at this
    exact this.symm
  · have : NeZero k := ⟨by omega⟩
    have hpa : ZMod.castHom kdvd (ZMod k) a = 0 := by
      rw [ha, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hkA
    have hi' : ¬ k ∣ (a - i).val := by
      intro h
      apply hi
      have z : ∀ w : ZMod d, k ∣ w.val ↔ ZMod.castHom kdvd (ZMod k) w = 0 := fun w => by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      rw [z] at h ⊢
      rwa [map_sub, hpa, zero_sub, neg_eq_zero] at h
    have h := kavg (a - i) hi'
    have e : ∀ m : ℕ, a - (a - i + ((m * k : ℕ) : ZMod d)) = i - ((m * k : ℕ) : ZMod d) :=
      fun m => by ring
    simp only [e, show a - (a - i) = i by ring] at h
    rw [h]
    -- both sums run over the fiber of `i`
    have odd : ∀ w, S.B w = -S.B (a - w) := fun w => by rw [ha, S.B_odd, neg_neg]
    have h' := kavg i (fun h => by
      apply hi
      exact h)
    have e' : ∀ m : ℕ, a - (i + ((m * k : ℕ) : ZMod d)) = a - i - ((m * k : ℕ) : ZMod d) :=
      fun m => by ring
    have s1 : ∑ m ∈ range (d / k), S.B (i - ((m * k : ℕ) : ZMod d))
        = ∑ m ∈ range (d / k), S.B (i + ((m * k : ℕ) : ZMod d)) := by
      rw [← sum_fiber kdvd S.B i]
      have := sum_fiber kdvd (fun w => S.B (i + i - w)) i
      rw [show (∑ m ∈ range (d / k), S.B (i - ((m * k : ℕ) : ZMod d)))
          = ∑ m ∈ range (d / k), S.B (i + i - (i + ((m * k : ℕ) : ZMod d))) from
        sum_congr rfl (fun m _ => by rw [show i + i - (i + ((m * k : ℕ) : ZMod d))
          = i - ((m * k : ℕ) : ZMod d) by ring]), ← this]
      refine sum_nbij' (fun w => i + i - w) (fun w => i + i - w) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hw ⊢
        rw [map_sub, map_add, hw, add_sub_cancel_right]
      · intro w hw
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hw ⊢
        rw [map_sub, map_add, hw, add_sub_cancel_right]
      · intro w _; ring
      · intro w _; ring
      · intro w _; rfl
    rw [s1]

/-- The first list is supported on the multiples of the period. -/
theorem B_off_period (H : CyclicSeparation K) (hF : S.F ≠ 0) {k : ℕ} [NeZero k] (k1 : 1 < k)
    (kd : k < d) (kdvd : k ∣ d) (hkA : (k : ℤ) ∣ S.A) (Fper : ∀ r, S.F (r + k) = S.F r)
    (kleast : ∀ t : ℕ, (∀ r, S.F (r + t) = S.F r) → k ∣ t)
    (kavg : ∀ i : ZMod d, ¬ k ∣ i.val →
      ((d / k : ℕ) : K) * S.B i = ∑ m ∈ range (d / k), S.B (i + ((m * k : ℕ) : ZMod d)))
    (i : ZMod d) (hi : ZMod.castHom kdvd (ZMod k) i ≠ 0) : S.B i = 0 := by
  classical
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  set π := ZMod.castHom kdvd (ZMod k) with hπ
  set a : ZMod d := (S.A : ZMod d) with ha
  have hpa : π a = 0 := by
    rw [ha, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hkA
  have zval : ∀ w : ZMod d, k ∣ w.val ↔ π w = 0 := fun w => by
    rw [hπ, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  set Bk : ZMod k → K := fun r => ∑ w ∈ univ.filter (fun w => π w = r), S.B w with hBk
  have hn : ((d / k : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact (Nat.div_pos kd.le (by omega)).ne'
  have average : ∀ w : ZMod d, π w ≠ 0 → ((d / k : ℕ) : K) * S.B w = Bk (π w) := by
    intro w hw
    rw [kavg w (fun h => hw ((zval w).1 h)), ← sum_fiber kdvd S.B w]
  have Bodd : ∀ r, Bk (-r) = -Bk r := by
    intro r
    simp only [hBk, ← sum_neg_distrib]
    refine sum_nbij' (fun w => a - w) (fun w => a - w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hw ⊢
      rw [map_sub, hpa, hw, zero_sub, neg_neg]
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hw ⊢
      rw [map_sub, hpa, hw, zero_sub]
    · intro w _; ring
    · intro w _; ring
    · intro w _
      show S.B w = -S.B (a - w)
      rw [ha, S.B_odd, neg_neg]
  have B0 : Bk 0 = 0 := by
    have := Bodd 0
    rw [neg_zero] at this
    have h2 : (2 : K) * Bk 0 = 0 := by rw [two_mul]; nth_rw 2 [this]; ring
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  -- the average vanishes on the classes met by the negative blank
  have blank : ∀ j : ℤ, -S.w ≤ j → j ≤ -1 → Bk (j : ZMod k) = 0 := by
    intro j h1 h2
    by_cases h : (j : ZMod k) = 0
    · rw [h, B0]
    have e : π (j : ZMod d) = (j : ZMod k) := map_intCast π j
    rw [← e, ← average _ (e ▸ h), S.B_blank j h1 h2, mul_zero]
  suffices hz : Bk = 0 by
    have := average i hi
    rw [hz] at this
    exact (mul_eq_zero.1 this).resolve_left hn
  have cover : ∀ (m : ℕ) [NeZero m] (r : ZMod m), r ≠ 0 → ∃ j : ℤ, -(m : ℤ) ≤ j ∧ j ≤ -1 ∧
      (j : ZMod m) = r := by
    intro m _ r hr
    have h1 : r.val < m := ZMod.val_lt r
    have h2 : r.val ≠ 0 := fun h => hr ((ZMod.val_eq_zero r).1 h)
    exact ⟨(r.val : ℤ) - m, by omega, by omega, by simp⟩
  by_cases hkw : (k : ℤ) ≤ S.w
  · funext r
    by_cases hr : r = 0
    · rw [hr, B0]; rfl
    obtain ⟨j, j1, j2, j3⟩ := cover k r hr
    rw [← j3]
    exact blank j (by omega) j2
  by_contra hBne
  set Fk : ZMod k → K := fun r => S.F ((r.val : ℕ) : ZMod d) with hFk
  have Fpi : ∀ z : ZMod d, Fk (π z) = S.F z := fun z => periodic_val_castHom kdvd S.F Fper z
  have surj : ∀ r : ZMod k, ∃ z : ZMod d, π z = r := ZMod.castHom_surjective kdvd
  have Fodd : ∀ r : ZMod k, Fk (-(S.σ : ZMod k) - r) = -Fk r := by
    intro r
    obtain ⟨z, rfl⟩ := surj r
    have : π (a - S.σ - z) = -(S.σ : ZMod k) - π z := by
      rw [map_sub, map_sub, hpa, map_intCast, zero_sub]
    rw [← this, Fpi, Fpi, ha, S.F_odd]
  have Fne : Fk ≠ 0 := by
    intro h
    exact hF (funext fun z => by rw [← Fpi z, h]; rfl)
  -- the reduced cyclic equation
  have red : ∀ x y z : ZMod k, x + y + z = -(S.σ : ZMod k) → Triple Fk Bk x y z := by
    intro x y z hxyz
    set fib : ZMod k → Finset (ZMod d) := fun r => univ.filter (fun w => π w = r) with hfib
    have mem : ∀ r w, w ∈ fib r ↔ π w = r := fun r w => by simp [hfib]
    have shift : ∀ (G : ZMod d → K) (r s : ZMod k) (e : ZMod d), π e = r + s →
        ∑ w ∈ fib r, G (e - w) = ∑ w ∈ fib s, G w := by
      intro G r s e he
      refine sum_nbij' (fun w => e - w) (fun w => e - w) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        rw [mem] at hw ⊢
        rw [map_sub, he, hw]; ring
      · intro w hw
        rw [mem] at hw ⊢
        rw [map_sub, he, hw]; ring
      · intro w _; ring
      · intro w _; ring
      · intro w _; rfl
    have card_eq : ∀ r s : ZMod k, (fib r).card = (fib s).card := by
      intro r s
      obtain ⟨e, he⟩ := surj (r + s)
      have := shift (fun _ => 1) r s e he
      simp only [sum_const, nsmul_eq_mul, mul_one] at this
      exact_mod_cast this
    have card_ne : ((fib x).card : K) ≠ 0 := by
      obtain ⟨e, he⟩ := surj x
      exact Nat.cast_ne_zero.2 (card_pos.2 ⟨e, (mem _ _).2 he⟩).ne'
    have Fsum : ∀ (r : ZMod k) (w : ZMod d), w ∈ fib r → S.F w = Fk r := fun r w hw => by
      rw [← Fpi w, (mem _ _).1 hw]
    have third : ∀ u ∈ fib x, ∀ v ∈ fib y, a - (S.σ : ZMod d) - u - v ∈ fib z := by
      intro u hu v hv
      rw [mem, map_sub, map_sub, map_sub, hpa, map_intCast, (mem _ _).1 hu, (mem _ _).1 hv]
      linear_combination -hxyz
    have total : ∑ u ∈ fib x, ∑ v ∈ fib y,
        (Fk x * (S.B v + S.B (a - S.σ - u - v)) + Fk y * (S.B (a - S.σ - u - v) + S.B u)
          + Fk z * (S.B u + S.B v)) = 0 := by
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      have h := S.cyclic (a := u) (b := v) (c := a - S.σ - u - v) (by rw [← ha]; ring)
      unfold Triple at h
      rwa [Fsum x u hu, Fsum y v hv, Fsum z _ (third u hu v hv)] at h
    have I1 : ∀ u ∈ fib x, ∑ v ∈ fib y, S.B (a - S.σ - u - v) = Bk z := by
      intro u hu
      refine shift S.B y z (a - S.σ - u) ?_
      rw [map_sub, map_sub, hpa, map_intCast, (mem _ _).1 hu]
      linear_combination -hxyz
    have I2 : ∀ r, ∑ v ∈ fib r, S.B v = Bk r := fun r => rfl
    simp only [sum_add_distrib, ← mul_sum, mul_add, sum_const, nsmul_eq_mul, I2] at total
    rw [sum_congr rfl I1] at total
    simp only [sum_const, ← mul_sum, nsmul_eq_mul, I2] at total
    rw [card_eq y x] at total
    unfold Triple
    have : ((fib x).card : K)
        * (Fk x * (Bk y + Bk z) + Fk y * (Bk z + Bk x) + Fk z * (Bk x + Bk y)) = 0 := by
      linear_combination total
    exact (mul_eq_zero.1 this).resolve_left card_ne
  obtain ⟨h, h1, hk', hdvd, hq, hper, -, -⟩ := H k Bk (fun r => Fk (-r)) 0 (S.σ : ZMod k) hBne
    (fun e => Fne (funext fun r => by simpa using congrFun e (-r)))
    (fun r => by rw [zero_sub, Bodd])
    (fun r => by
      show Fk (-((S.σ : ZMod k) - r)) = -Fk (-r)
      rw [show -((S.σ : ZMod k) - r) = -(S.σ : ZMod k) - -r by ring, Fodd])
    (fun x y z hxyz => by
      rw [zero_add] at hxyz
      have := red (-x) (-y) (-z) (by rw [← hxyz]; ring)
      have n : ∀ r, Bk (-r) = -Bk r := Bodd
      unfold Triple at this
      rw [n, n, n] at this
      linear_combination -this)
    (fun t ht => by
      have key : k ∣ t.val := by
        refine kleast _ (fun w => ?_)
        have := ht (-(π w + t))
        rw [show -(-(π w + t) + t) = π w by ring, neg_neg] at this
        rw [← Fpi w, this, ← Fpi (w + _), map_add, map_natCast, ZMod.natCast_zmod_val]
      exact (ZMod.val_eq_zero t).1 (Nat.eq_zero_of_dvd_of_lt key (ZMod.val_lt t)))
  -- the period of the average is a divisor of `σ`, shorter than the blank
  have : NeZero h := ⟨by omega⟩
  have hσh : (h : ℤ) ∣ S.σ := by
    have h1 : (k : ℤ) ∣ S.σ - (S.σ : ZMod k).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    have h2 := Int.dvd_add (dvd_trans (Int.natCast_dvd_natCast.2 hdvd) h1)
      (Int.natCast_dvd_natCast.2 hq)
    rwa [sub_add_cancel] at h2
  have hle : (h : ℤ) ≤ S.σ := Int.le_of_dvd b1 hσh
  have permul : ∀ (n : ℤ) (r : ZMod k), Bk (r + (n : ZMod k) * h) = Bk r := by
    intro n r
    have hp : Function.Periodic Bk (h : ZMod k) := hper
    exact hp.int_mul n r
  apply hBne
  funext r
  set ρh : ZMod h := ZMod.castHom hdvd (ZMod h) r with hρh
  obtain ⟨j, j1, j2, j3⟩ : ∃ j : ℤ, -(h : ℤ) < j ∧ j ≤ 0 ∧ (j : ZMod h) = ρh := by
    by_cases h0 : ρh = 0
    · exact ⟨0, by omega, le_rfl, by rw [h0, Int.cast_zero]⟩
    have l1 : ρh.val < h := ZMod.val_lt ρh
    have l2 : ρh.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero ρh).1 e)
    exact ⟨(ρh.val : ℤ) - h, by omega, by omega, by simp⟩
  have hj : Bk (j : ZMod k) = 0 := by
    rcases eq_or_lt_of_le j2 with e | e
    · rw [e, Int.cast_zero, B0]
    · exact blank j (by omega) (by omega)
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, r = (j : ZMod k) + (n : ZMod k) * h := by
    have : ZMod.castHom hdvd (ZMod h) (r - (j : ZMod k)) = 0 := by
      rw [map_sub, map_intCast, j3, hρh, sub_self]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at this
    obtain ⟨n, hn'⟩ := this
    refine ⟨n, ?_⟩
    have e := congrArg (fun m : ℕ => (m : ZMod k)) hn'
    simp only [ZMod.natCast_zmod_val, Nat.cast_mul] at e
    push_cast
    linear_combination e
  show Bk r = 0
  rw [hn', permul, hj]

end Strip
end Period

section Conclusion

variable {d : ℕ} [NeZero d]

namespace Strip

variable (S : Strip K d) [CharZero K]

/-- The lift of `F` to `(-σ, A)`, zero elsewhere. -/
def lift (i : ℤ) : K := if -S.σ < i ∧ i < S.A then S.F i else 0

/-- The lift is skew about `(A - σ) / 2`. -/
theorem lift_odd (i : ℤ) : S.lift (S.A - S.σ - i) = -S.lift i := by
  unfold lift
  by_cases h : -S.σ < i ∧ i < S.A
  · rw [if_pos (by omega), if_pos h]
    have := S.F_odd (i : ZMod d)
    push_cast
    exact this
  · rw [if_neg (by omega), if_neg h, neg_zero]

/-- `C` is supported on the multiples of the period. -/
theorem C_support {k : ℕ} [NeZero k] (kd : k ∣ d) (hkA : (k : ℤ) ∣ S.A)
    (hB : ∀ i : ZMod d, ZMod.castHom kd (ZMod k) i ≠ 0 → S.B i = 0) (i : ℤ) (hi : S.C i ≠ 0) :
    (k : ℤ) ∣ i ∧ 0 < i ∧ i < S.A := by
  have h0 : 0 < i := by
    by_contra h
    exact hi (S.C_zero i (by omega))
  have hA : i < S.A := by
    by_contra h
    apply hi
    rw [show i = S.A - (S.A - i) by ring, S.C_skew, S.C_zero _ (by omega), neg_zero]
  refine ⟨?_, h0, hA⟩
  by_cases hs : (d : ℤ) ∣ i ∧ (d : ℤ) ∣ S.A - i
  · exact dvd_trans (Int.natCast_dvd_natCast.2 kd) hs.1
  rw [S.C_eq i h0 hA hs] at hi
  by_contra h
  apply hi (hB _ ?_)
  rwa [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The negative blank of the completion. -/
theorem F_blank {k : ℕ} [NeZero k] (kd : k ∣ d) (k1 : 1 < k) (hkA : (k : ℤ) ∣ S.A)
    (Fper : ∀ r, S.F (r + k) = S.F r)
    (hB : ∀ i : ZMod d, ZMod.castHom kd (ZMod k) i ≠ 0 → S.B i = 0)
    (i : ℤ) (h1 : -S.w ≤ i) (h2 : i ≤ -S.σ - 1) : S.F i = 0 := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  have hAA := S.hA
  set π := ZMod.castHom kd (ZMod k) with hπ
  set a : ZMod d := (S.A : ZMod d) with ha
  have hpa : π a = 0 := by
    rw [ha, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hkA
  set Fk : ZMod k → K := fun r => S.F ((r.val : ℕ) : ZMod d) with hFk
  have Fpi : ∀ z : ZMod d, Fk (π z) = S.F z := fun z => periodic_val_castHom kd S.F Fper z
  have hiσ : (i : ZMod d) ≠ -(S.σ : ZMod d) := by
    intro h
    have : (d : ℤ) ∣ i + S.σ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h, neg_add_cancel]
    have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  by_cases hia : (i : ZMod d) = a
  swap
  · rw [← S.x_eq_F i h1 (by omega) hia hiσ, S.x_zero i (by omega)]
  rw [hia]
  have hBa : S.B a = 0 := hia ▸ S.B_blank i h1 (by omega)
  have hB0 : S.B 0 = 0 := by
    have := S.B_odd 0
    rw [sub_zero, ← ha, hBa] at this
    exact neg_eq_zero.1 this.symm
  have axis : S.F (-(S.σ : ZMod d)) = -S.F a := by rw [S.F_axis, ha, S.F_center]
  by_cases hkσ : (k : ℤ) ∣ S.σ
  · have e1 : S.F a = S.F 0 := by rw [← Fpi a, ← Fpi 0, hpa, map_zero]
    have e2 : S.F (-(S.σ : ZMod d)) = S.F 0 := by
      rw [← Fpi (-(S.σ : ZMod d)), ← Fpi 0, map_neg, map_intCast, map_zero,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hkσ, neg_zero]
    rw [e2, ← e1] at axis
    have h2 : (2 : K) * S.F a = 0 := by rw [two_mul]; nth_rw 2 [axis]; ring
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  -- an active position of the first list
  obtain ⟨r, hr⟩ : ∃ r, S.B r ≠ 0 := by
    by_contra h
    push Not at h
    have : (1 : ZMod d) = 0 := S.B_per 1 (fun r => by rw [h, h])
    have : Fact (1 < d) := ⟨S.d_gt_one⟩
    exact one_ne_zero ‹(1 : ZMod d) = 0›
  set j₀ : ℤ := (r.val : ℤ) with hj₀
  have hjr : (j₀ : ZMod d) = r := by simp [j₀]
  have hrk : π r = 0 := by
    by_contra h
    exact hr (hB r h)
  have hj0 : 0 < j₀ := by
    have : r.val ≠ 0 := fun h => hr (by rw [(ZMod.val_eq_zero r).1 h, hB0])
    omega
  have hjd : j₀ < d := by have := ZMod.val_lt r; omega
  have hjw : j₀ < d - S.w := by
    by_contra h
    apply hr
    exact S.B_blank_cast (i := j₀ - d) (by rw [cast_sub_d, hjr]) (by omega) (by omega)
  set j := j₀ + d with hj
  set l := S.A - S.σ - i - j with hl
  set l := S.A - S.σ - i - j with hl
  have hjc : (j : ZMod d) = r := by rw [hj, cast_add_d, hjr]
  have hl0 : 0 < l := by omega
  have hlA : l < S.A := by omega
  have hlc : (l : ZMod d) = -(S.σ : ZMod d) - r := by
    rw [hl]
    push_cast
    rw [← ha, hia, hjc]
    ring
  have hlk : π l = -(S.σ : ZMod k) := by
    rw [hlc, map_sub, map_neg, map_intCast, hrk, sub_zero]
  have hσk : (S.σ : ZMod k) ≠ 0 := fun h => hkσ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  have hlσ : (l : ZMod d) ≠ -(S.σ : ZMod d) := by
    intro h
    rw [hlc] at h
    have : r = 0 := by linear_combination -h
    exact hr (this ▸ hB0)
  have hla : (l : ZMod d) ≠ a := by
    intro h
    apply hσk
    have := congrArg π h
    rwa [hlk, hpa, neg_eq_zero] at this
  have hja : (j : ZMod d) ≠ a := fun h => hr (by rw [← hjc, h, hBa])
  have test := S.tested i j l h1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hja hla (fun _ => by omega)
  have Ci : S.C i = 0 := S.C_zero i (by omega)
  have Cj : S.C j = S.B r := by
    rw [S.C_eq_B (by omega) (by omega) hja (Or.inl (by omega)), hjc]
  have Cl : S.C l = 0 := by
    rw [S.C_eq_B (by omega) (by omega) hla (Or.inl hl0.ne')]
    exact hB _ (by rw [hlk]; exact neg_ne_zero.2 hσk)
  have xi : S.x i = 0 := S.x_zero i (by omega)
  have xl : S.x l = S.F (-(S.σ : ZMod d)) := by
    rw [S.x_eq_F l (by omega) (by omega) hla hlσ, ← Fpi l,
      ← Fpi (-(S.σ : ZMod d)), hlk, map_neg, map_intCast]
  unfold Triple at test
  rw [Ci, Cj, Cl, xi, xl] at test
  have : S.F (-(S.σ : ZMod d)) * S.B r = 0 := by linear_combination test
  have := (mul_eq_zero.1 this).resolve_right hr
  rw [this] at axis
  exact neg_eq_zero.1 axis.symm

/-- The lift of the completion pairs homogeneously with `C` on the box. -/
theorem lift_homogeneous (H : CyclicSeparation K) (i j l : ℤ) (hi : -S.w ≤ i) (hi' : i ≤ S.A)
    (hj : -S.w ≤ j) (hj' : j ≤ S.A) (hl : -S.w ≤ l) (hl' : l ≤ S.A)
    (hs : i + j + l = S.A - S.σ) : Triple S.lift S.C i j l := by
  classical
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  by_cases hF : S.F = 0
  · have : ∀ t, S.lift t = 0 := fun t => by unfold lift; rw [hF]; simp
    unfold Triple
    simp only [this, zero_mul, add_zero]
  obtain ⟨k, k1, kd, kdvd, hkA, Fper, kleast, kavg⟩ := S.exists_period H hF
  have : NeZero k := ⟨by omega⟩
  have hB := S.B_off_period H hF k1 kd kdvd hkA Fper kleast kavg
  have supp := S.C_support kdvd hkA hB
  have blank := S.F_blank kdvd k1 hkA Fper hB
  set π := ZMod.castHom kdvd (ZMod k) with hπ
  have hpa : π (S.A : ZMod d) = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hkA
  set Fk : ZMod k → K := fun r => S.F ((r.val : ℕ) : ZMod d) with hFk
  have Fpi : ∀ z : ZMod d, Fk (π z) = S.F z := fun z => periodic_val_castHom kdvd S.F Fper z
  have Fint : ∀ t t' : ℤ, (k : ℤ) ∣ t - t' → S.F t = S.F t' := by
    intro t t' h
    rw [← Fpi t, ← Fpi t', map_intCast, map_intCast]
    congr 1
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have small : ∀ t : ℤ, 0 < t → t ≤ S.w - S.σ → S.C t = 0 := by
    intro t h1 h2
    by_contra h
    obtain ⟨hk, -, -⟩ := supp t h
    have hkt := Int.le_of_dvd h1 hk
    -- the period exceeds `w - σ`
    apply hF
    funext r
    have : NeZero k := ⟨by omega⟩
    have hr : S.F r = Fk (π r) := (Fpi r).symm
    set m : ℤ := repFrom 1 (π r) with hm
    have m1 := le_repFrom 1 (π r)
    have m2 := repFrom_lt 1 (π r)
    have e : S.F r = S.F m := by
      rw [hr, ← Fpi m, map_intCast, hm, repFrom_cast]
    have odd : S.F m = -S.F ((S.A - S.σ - m : ℤ) : ZMod d) := by
      have := S.F_odd (m : ZMod d)
      push_cast
      rw [this, neg_neg]
    rw [e, odd, Fint (S.A - S.σ - m) (-S.σ - m) (by
      rw [show S.A - S.σ - m - (-S.σ - m) = S.A by ring]; exact hkA),
      blank _ (by omega) (by omega), neg_zero]
    rfl
  -- two positions other than the axis, against an active position
  have pair : ∀ i j l : ℤ, -S.w ≤ j → -S.w ≤ l → i + j + l = S.A - S.σ → j ≠ -S.σ →
      l ≠ -S.σ → S.C i * (S.lift j + S.lift l) = 0 := by
    intro i j l hj hl hs hjσ hlσ
    by_cases hC : S.C i = 0
    · rw [hC, zero_mul]
    obtain ⟨hk, hi0, hiA⟩ := supp i hC
    have big : ¬i ≤ S.w - S.σ := fun h => hC (small i hi0 h)
    have hjA : j < S.A := by omega
    have hlA : l < S.A := by omega
    have odd : S.F j + S.F l = 0 := by
      have h1 := S.F_odd (j : ZMod d)
      have e : S.F l = S.F ((S.A - S.σ - j : ℤ) : ZMod d) := Fint _ _ (by
        rw [show l - (S.A - S.σ - j) = -i by omega]
        exact dvd_neg.2 hk)
      push_cast at e
      rw [e, h1, add_neg_cancel]
    have cases : ∀ t : ℤ, -S.w ≤ t → t ≠ -S.σ → t < S.A →
        S.lift t = S.F t ∨ (S.lift t = 0 ∧ S.F t = 0) := by
      intro t t1 t2 t3
      unfold lift
      rcases lt_or_gt_of_ne t2 with h | h
      · rw [if_neg (by omega)]
        exact Or.inr ⟨rfl, blank t t1 (by omega)⟩
      · rw [if_pos ⟨h, t3⟩]
        exact Or.inl rfl
    have : S.lift j + S.lift l = 0 := by
      rcases cases j hj hjσ hjA with a | ⟨a, a'⟩ <;> rcases cases l hl hlσ hlA with b | ⟨b, b'⟩
      · rw [a, b, odd]
      · rw [a, b, add_zero]
        rwa [b', add_zero] at odd
      · rw [a, b, zero_add]
        rwa [a', zero_add] at odd
      · rw [a, b, add_zero]
    rw [this, mul_zero]
  -- one position at the axis
  have axis : ∀ i l : ℤ, -S.w ≤ i → -S.w ≤ l → i + l = S.A →
      Triple S.lift S.C i (-S.σ) l := by
    intro i l hi hl h
    have h0 : S.lift (-S.σ) = 0 := by unfold lift; rw [if_neg (by omega)]
    have c0 : S.C (-S.σ) = 0 := S.C_zero _ (by omega)
    have cl : S.C l = -S.C i := by rw [show l = S.A - i by omega, S.C_skew]
    have : S.C i * (S.lift l - S.lift i) = 0 := by
      by_cases hC : S.C i = 0
      · rw [hC, zero_mul]
      obtain ⟨hk, hi0, hiA⟩ := supp i hC
      have e1 : S.lift i = S.F i := by unfold lift; rw [if_pos ⟨by omega, hiA⟩]
      have e2 : S.lift l = S.F l := by unfold lift; rw [if_pos ⟨by omega, by omega⟩]
      rw [e1, e2, Fint l i (by
        rw [show l - i = S.A - i - i by omega]
        exact dvd_sub (dvd_sub hkA hk) hk), sub_self, mul_zero]
    unfold Triple
    rw [h0, c0, cl]
    linear_combination this
  have rot : ∀ a b c : ℤ, Triple S.lift S.C a b c → Triple S.lift S.C b c a := by
    intro a b c h; unfold Triple at h ⊢; linear_combination h
  by_cases e2 : j = -S.σ
  · rw [e2]
    exact axis i l hi hl (by omega)
  by_cases e3 : l = -S.σ
  · rw [e3]
    exact rot _ _ _ (rot _ _ _ (axis j i hj hi (by omega)))
  by_cases e1 : i = -S.σ
  · rw [e1]
    exact rot _ _ _ (axis l j hl hj (by omega))
  have p1 := pair i j l hj hl hs e2 e3
  have p2 := pair j l i hl hi (by omega) e3 e1
  have p3 := pair l i j hi hj (by omega) e1 e2
  unfold Triple
  linear_combination p1 + p2 + p3

/-- The residual `x - lift` vanishes on the regular and on the nonpositive arguments. -/
theorem residual (i : ℤ) (hi : -S.w ≤ i) (hi' : i ≤ S.A)
    (h : i ≤ 0 ∨ ((i : ZMod d) ≠ (S.A : ZMod d) ∧ (i : ZMod d) ≠ -(S.σ : ZMod d))) :
    S.x i = S.lift i := by
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  unfold lift
  split_ifs with hr
  swap
  · rcases not_and_or.1 hr with h' | h'
    · exact S.x_zero i (by omega)
    have : i = S.A := by omega
    have h0 := S.x_skew (-S.σ)
    rw [S.x_zero _ le_rfl, neg_zero, sub_neg_eq_add, sub_add_cancel] at h0
    rw [this, h0]
  by_cases h1 : (i : ZMod d) = (S.A : ZMod d)
  · have hi0 : i ≤ 0 := h.resolve_right fun h => h.1 h1
    obtain ⟨s1, s2⟩ := S.s_bounds
    have : (d : ℤ) ∣ i - S.s := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h1, S.s_cast, sub_self]
    have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    rw [h1, S.F_center, show i = S.s by omega]
  by_cases h2 : (i : ZMod d) = -(S.σ : ZMod d)
  · exfalso
    have hi0 : i ≤ 0 := h.resolve_right fun h => h.2 h2
    have : (d : ℤ) ∣ i + S.σ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, neg_add_cancel]
    have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  exact S.x_eq_F i hi (by
    rcases eq_or_lt_of_le hi' with h' | h'
    · exact absurd (h' ▸ rfl : (i : ZMod d) = (S.A : ZMod d)) h1
    · omega) h1 h2

end Strip
end Conclusion

/-- `lem:positive-excess`.  The regular values of `x` are those of a cycle `F`, odd about
`A - σ`, taking the values `x_s` and `-x_s` on the two other classes.  If `F` is nonzero it has a
proper period `k` dividing `A`, the list `C` is supported on multiples of `k`, and
`F` is blank on `[-w, -σ - 1]` and `[1, w - σ]` with `w - σ < k`.  The lift of `F` pairs
homogeneously with `C` on the box, and the residual vanishes on the regular and the nonpositive
arguments. -/
theorem positive_excess [CharZero K] (H : CyclicSeparation K) {d : ℕ} [NeZero d]
    (S : Strip K d) :
    (∀ i : ℤ, -S.w ≤ i → i ≤ S.A - 1 → (i : ZMod d) ≠ (S.A : ZMod d) →
        (i : ZMod d) ≠ -(S.σ : ZMod d) → S.x i = S.F i) ∧
      (∀ r, S.F ((S.A : ZMod d) - S.σ - r) = -S.F r) ∧
      S.F (S.A : ZMod d) = S.x S.s ∧ S.F (-(S.σ : ZMod d)) = -S.x S.s ∧
      (S.F ≠ 0 → ∃ k : ℕ, 1 < k ∧ k < d ∧ k ∣ d ∧ (k : ℤ) ∣ S.A ∧
        (∀ r, S.F (r + k) = S.F r) ∧ (∀ t : ℕ, (∀ r, S.F (r + t) = S.F r) → k ∣ t) ∧
        (∀ i : ℤ, S.C i ≠ 0 → (k : ℤ) ∣ i) ∧
        (∀ i : ℤ, -S.w ≤ i → i ≤ -S.σ - 1 → S.F i = 0) ∧
        (∀ i : ℤ, 1 ≤ i → i ≤ S.w - S.σ → S.F i = 0) ∧ S.w - S.σ < k) ∧
      (∀ i j l : ℤ, -S.w ≤ i → i ≤ S.A → -S.w ≤ j → j ≤ S.A → -S.w ≤ l → l ≤ S.A →
        i + j + l = S.A - S.σ → Triple S.lift S.C i j l) ∧
      (∀ i : ℤ, -S.w ≤ i → i ≤ S.A →
        (i ≤ 0 ∨ ((i : ZMod d) ≠ (S.A : ZMod d) ∧ (i : ZMod d) ≠ -(S.σ : ZMod d))) →
        S.x i = S.lift i) := by
  refine ⟨S.x_eq_F, S.F_odd, S.F_center, S.F_axis, fun hF => ?_,
    fun i j l h1 h2 h3 h4 h5 h6 h7 => S.lift_homogeneous H i j l h1 h2 h3 h4 h5 h6 h7,
    S.residual⟩
  obtain ⟨b1, b2, b3, b4⟩ := S.bounds
  obtain ⟨k, k1, kd, kdvd, hkA, Fper, kleast, kavg⟩ := S.exists_period H hF
  have : NeZero k := ⟨by omega⟩
  have hB := S.B_off_period H hF k1 kd kdvd hkA Fper kleast kavg
  have blank := S.F_blank kdvd k1 hkA Fper hB
  have Fpi : ∀ z : ZMod d,
      S.F ((ZMod.castHom kdvd (ZMod k) z).val : ℕ) = S.F z :=
    fun z => periodic_val_castHom kdvd S.F Fper z
  have Fint : ∀ t t' : ℤ, (k : ℤ) ∣ t - t' → S.F t = S.F t' := by
    intro t t' h
    rw [← Fpi t, ← Fpi t', map_intCast, map_intCast]
    congr 3
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h
  have positive : ∀ i : ℤ, 1 ≤ i → i ≤ S.w - S.σ → S.F i = 0 := by
    intro t h1 h2
    have odd : S.F t = -S.F ((S.A - S.σ - t : ℤ) : ZMod d) := by
      have := S.F_odd (t : ZMod d)
      push_cast
      rw [this, neg_neg]
    rw [odd, Fint (S.A - S.σ - t) (-S.σ - t) (by
      rw [show S.A - S.σ - t - (-S.σ - t) = S.A by ring]; exact hkA),
      blank _ (by omega) (by omega), neg_zero]
  refine ⟨k, k1, kd, kdvd, hkA, Fper, kleast, fun i h => (S.C_support kdvd hkA hB i h).1,
    blank, positive, ?_⟩
  by_contra h
  apply hF
  funext r
  set m : ℤ := repFrom 1 (ZMod.castHom kdvd (ZMod k) r) with hm
  have m1 := le_repFrom 1 (ZMod.castHom kdvd (ZMod k) r)
  have m2 := repFrom_lt 1 (ZMod.castHom kdvd (ZMod k) r)
  have e : S.F r = S.F m := by
    rw [← Fpi r, ← Fpi m, map_intCast, hm, repFrom_cast]
  rw [e, positive m (by omega) (by omega)]
  rfl

/-! ### The data of `lem:positive-excess` are satisfiable -/

private def witB : ZMod 5 → ℚ := fun r => if r = 2 then 1 else if r = 3 then -1 else 0

private theorem witB_odd (r : ZMod 5) : witB (-r) = -witB r := by
  fin_cases r <;> simp +decide [witB]

/-- An instance of `Strip` with a nonzero cycle. -/
example : ∃ S : Strip ℚ 5, S.B ≠ 0 := by
  refine ⟨{
    A := 15, w := 1, σ := 1
    C := fun i => if 0 < i ∧ i < 15 then witB i else 0
    x := 0, B := witB
    hA := by norm_num, hσ := by norm_num, hσw := le_rfl, hw := by norm_num
    C_skew := fun i => ?_, C_zero := fun i h => if_neg (by omega)
    x_skew := by simp, x_zero := by simp
    B_per := fun h hh => ?_
    B_odd := fun r => by
      have h15 : ((15 : ℤ) : ZMod 5) = 0 := by decide
      rw [h15, zero_sub, witB_odd]
    B_blank := fun i h1 h2 => by
      have : i = -1 := by omega
      subst this
      have e : ((-1 : ℤ) : ZMod 5) = 4 := by decide
      rw [e]
      simp +decide [witB]
    C_eq := fun i h1 h2 _ => if_pos ⟨h1, h2⟩
    tested := by intros; simp [Triple] }, ?_⟩
  · have h15 : (((15 - i : ℤ)) : ZMod 5) = -(i : ZMod 5) := by
      have : ((15 : ℤ) : ZMod 5) = 0 := by decide
      rw [Int.cast_sub, this, zero_sub]
    by_cases h : 0 < i ∧ i < 15
    · rw [if_pos (by omega), if_pos h, h15, witB_odd]
    · rw [if_neg (by omega), if_neg h, neg_zero]
  · have h2 := hh 2
    have h3 := hh 3
    revert h2 h3
    fin_cases h
    all_goals intro h2 h3
    · exact rfl
    all_goals (simp +decide [witB] at h2 h3 <;> norm_num at h2 h3)
  · intro h
    have := congrFun h 2
    simp [witB] at this

end SkewExistenceAyb.Layers
