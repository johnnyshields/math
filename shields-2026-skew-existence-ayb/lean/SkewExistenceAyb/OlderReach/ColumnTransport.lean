/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Words
import SkewExistenceAyb.History.FirstRows
import SkewExistenceAyb.Placements.Idempotence
import SkewExistenceAyb.Slab.RowFromLists
import SkewExistenceAyb.Slab.ZeroLine

/-!
# Older terms at the retained closing-column test

The coefficient support in `eq:old-undo` comes from the flat substitution and the single
old diagonal. This is used on the actual column window in `lem:older-reach`: the interior
pairs do not see the old layer, the ordinary linear correction crosses the true next cut,
and the quadratic budget does not reach the first possible shifted old product.
-/

namespace SkewExistenceAyb.OlderReach

open Finset SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
open PowerSeries (coeff constantCoeff)

/-- The input at a first exponent of the old diagonal is nonzero. An exponent beyond the
old total is not active. -/
def OldActive (X : ℕ → ℕ → HField) (m i : ℕ) : Prop := i ≤ m ∧ X i (m - i) ≠ 0

/-- The one older diagonal and the whole intervening zero interval in the normalized data.
The old support is measured on its actual exponent pairs, not on the kernel input coordinates. -/
structure OldSupport (X : ℕ → ℕ → HField) (m A p : ℕ) : Prop where
  /-- The normalized array is skew. -/
  skew : ∀ i j, X i j = -X j i
  /-- Below the pulse, only the old diagonal is present. -/
  gap : ∀ i j, i + j < A → i + j ≠ m → X i j = 0
  /-- The old support is on the measured `p`-grid, away from the small end. -/
  site : ∀ i, OldActive X m i → p ≤ i ∧ p ∣ i

/-- Undo preserves the true old reach bound `c`; it does not give a global bound by the
pulse reach `e`. -/
theorem physical_old_reach {F G : Diagram} {M c e p : ℕ} (h : Coequal F G M)
    {φ : PowerSeries HField} {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (ec : e ≤ c)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X) :
    ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0 := by
  intro i j high
  rw [physical]
  exact substXY_eq_zero (m := M - c)
    (fun a b hab => old.gap a b (by omega) (by omega)) (by omega)

private theorem powC_flat_b {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {b i s : ℕ} (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (si : s < i) (small : i - s < b) : powC φ i s = 0 :=
  History.powC_eq_zero_of_flat hφ h1 flat (by omega) (by omega)

/-- Within the budget of `eq:old-undo`, a difference between the physical and normalized
coefficient requires one old-active unshifted exponent. In particular a negative grade
between the old total and the pulse cannot be clipped purely by a global reach assumption. -/
theorem undo_eq_of_budget {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {m A p b i j : ℕ}
    (old : OldSupport X m A p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (fit : i + j < A + b) (budget : i + j < m + 2 * b)
    (guard : i + j < m + b ∨ (¬OldActive X m i ∧ ¬OldActive X m j)) :
    substXY φ X i j = X i j := by
  have term (s t : ℕ) (si : s ≤ i) (tj : t ≤ j) (off : s ≠ i ∨ t ≠ j) :
      powC φ i s * powC φ j t * X s t = 0 := by
    by_cases low₁ : s < i ∧ i - s < b
    · rw [powC_flat_b hφ h1 flat low₁.1 low₁.2, zero_mul, zero_mul]
    by_cases low₂ : t < j ∧ j - t < b
    · rw [powC_flat_b hφ h1 flat low₂.1 low₂.2, mul_zero, zero_mul]
    have shift : s + t + b ≤ i + j := by
      rcases off with off | off
      · have e : b ≤ i - s := by by_contra! z; exact low₁ ⟨by omega, z⟩
        omega
      · have e : b ≤ j - t := by by_contra! z; exact low₂ ⟨by omega, z⟩
        omega
    by_cases atOld : s + t = m
    swap
    · rw [old.gap s t (by omega) atOld, mul_zero]
    obtain low | ⟨hi, hj⟩ := guard
    · omega
    have axis : s = i ∨ t = j := by
      by_contra! h
      have e : b ≤ i - s := by by_contra! z; exact low₁ ⟨by omega, z⟩
      have e' : b ≤ j - t := by by_contra! z; exact low₂ ⟨by omega, z⟩
      omega
    have zero : X s t = 0 := by
      by_contra nz
      rcases axis with rfl | rfl
      · exact hi ⟨by omega, by rwa [show m - s = t by omega]⟩
      · have nz' : X t s ≠ 0 := fun z => nz (by rw [old.skew s t, z, neg_zero])
        exact hj ⟨by omega, by rwa [show m - t = s by omega]⟩
    rw [zero, mul_zero]
  unfold substXY
  rw [sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [powC_self hφ h1, powC_self hφ h1, mul_one, one_mul]
    · intro t ht ne
      exact term i t le_rfl (by have := mem_range.1 ht; omega) (Or.inr ne)
    · simp
  · intro s hs ne
    refine sum_eq_zero fun t ht => term s t ?_ ?_ (Or.inl ne)
    · have := mem_range.1 hs
      omega
    · have := mem_range.1 ht
      omega
  · simp

/-- Inactive unshared exponents do not receive an old correction. -/
theorem undo_eq_of_inactive {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {m A p b i j : ℕ}
    (old : OldSupport X m A p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (fit : i + j < A + b) (budget : i + j < m + 2 * b)
    (hi : ¬OldActive X m i) (hj : ¬OldActive X m j) : substXY φ X i j = X i j :=
  undo_eq_of_budget hφ h1 old flat fit budget (Or.inr ⟨hi, hj⟩)

/-- Both the shift cost and an unshifted old-active exponent are necessary for a correction. -/
theorem undo_support {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {m A p b i j : ℕ}
    (old : OldSupport X m A p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (fit : i + j < A + b) (budget : i + j < m + 2 * b)
    (hdiff : substXY φ X i j ≠ X i j) :
    m + b ≤ i + j ∧ (OldActive X m i ∨ OldActive X m j) := by
  classical
  have hg : ¬ (i + j < m + b ∨ (¬OldActive X m i ∧ ¬OldActive X m j)) :=
    fun guard => hdiff (undo_eq_of_budget hφ h1 old flat fit budget guard)
  push Not at hg
  exact ⟨by omega, or_iff_not_imp_left.2 hg.2⟩

/-- An old site has a fitting old mate, which has the same support restriction. -/
theorem old_inactive_of_small_mate {X : ℕ → ℕ → HField} {m A p i : ℕ}
    (old : OldSupport X m A p) (small : m - i < p) : ¬OldActive X m i := by
  rintro ⟨im, ne⟩
  apply not_le_of_gt small
  refine (old.site (m - i) ⟨by omega, ?_⟩).1
  rw [show m - (m - i) = i by omega, old.skew (m - i) i]
  exact neg_ne_zero.2 ne

private theorem eq_of_same_phase {b i j : ℕ} (ib : i < b) (jb : j < b)
    (d : (b : ℤ) ∣ (i : ℤ) - j) : i = j := by
  have e : (j : ℤ) ≡ i [ZMOD b] := Int.modEq_iff_dvd.2 d
  change (j : ℤ) % b = (i : ℤ) % b at e
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at e
  omega

/-- Both exponent coordinates of an actual retained period at an inactive opening are
old-inactive, including the cap axes. -/
theorem retained_exponents_inactive {X : ℕ → ℕ → HField} {M c e p b G i j : ℕ}
    (old : OldSupport X (M - c) (M - e) p)
    (cb : c < b) (bp : b ∣ p) (fit : G + b ≤ M) (Gb : b ∣ G)
    (quiet : ¬OldActive X (M - c) G) (ib : i < b) (jb : j < b) :
    ¬OldActive X (M - c) (G + i) ∧ ¬OldActive X (M - c) (M - (G + j)) := by
  have hi : ¬OldActive X (M - c) (G + i) := by
    intro active
    have bi : b ∣ i := by
      have := Nat.dvd_sub (bp.trans (old.site _ active).2) Gb
      rwa [Nat.add_sub_cancel_left] at this
    have i0 : i = 0 := by
      by_contra nz
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) bi
      omega
    exact quiet (by simpa [i0] using active)
  have hj : ¬OldActive X (M - c) (M - (G + j)) := by
    rintro ⟨jm, active⟩
    have eq : M - c - (M - (G + j)) = G + j - c := by omega
    have other : OldActive X (M - c) (G + j - c) := by
      rw [← eq]
      refine ⟨by omega, ?_⟩
      rw [show M - c - (M - c - (M - (G + j))) = M - (G + j) by omega, old.skew]
      exact neg_ne_zero.2 active
    have cj : j = c := by
      have bdiv : b ∣ G + j - c := bp.trans (old.site _ other).2
      have e := dvd_sub (Int.natCast_dvd_natCast.2 bdiv) (Int.natCast_dvd_natCast.2 Gb)
      rw [Nat.cast_sub (by omega), Nat.cast_add,
        show (G : ℤ) + j - c - G = j - c by ring] at e
      exact eq_of_same_phase jb cb e
    exact quiet (by simpa [cj] using other)
  exact ⟨hi, hj⟩

/-- On an actual retained period at an inactive opening, undo keeps every measured entry.
The hypotheses are in output/input coordinates (`M-(G+j)` is the column exponent). -/
theorem undo_retained_period {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b G i j : ℕ}
    (old : OldSupport X (M - c) (M - e) p)
    (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (ec : e ≤ c) (cb : c < b) (bp : b ∣ p) (fit : G + b ≤ M) (Gb : b ∣ G)
    (quiet : ¬OldActive X (M - c) G) (ib : i < b) (jb : j < b)
    (grade : i + e < j + b) :
    substXY φ X (G + i) (M - (G + j)) = X (G + i) (M - (G + j)) :=
  undo_eq_of_budget hφ h1 old flat (by omega) (by omega)
    (Or.inr (retained_exponents_inactive old cb bp fit Gb quiet ib jb))

/-- The normalized pulse with the separated earlier diagonal removed. -/
noncomputable def pulsePart (X : ℕ → ℕ → HField) (A i j : ℕ) : HField :=
  if A ≤ i + j then X i j else 0

private theorem undo_eq_pulse_of_low {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {m A p b i j : ℕ}
    (old : OldSupport X m A p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (mA : m ≤ A) (low : i + j < m + b)
    (inactive : ¬OldActive X m i ∨ ¬OldActive X m j) :
    substXY φ X i j = pulsePart X A i j := by
  rw [undo_eq_of_budget hφ h1 old flat (by omega) (by omega) (Or.inl low), pulsePart]
  split_ifs with fit
  · rfl
  · by_cases atOld : i + j = m
    swap
    · exact old.gap _ _ (by omega) atOld
    by_contra nz
    rcases inactive with hi | hj
    · exact hi ⟨by omega, by rwa [show m - i = j by omega]⟩
    · exact hj ⟨by omega, by rw [show m - j = i by omega, old.skew j i]; exact neg_ne_zero.2 nz⟩

/-- Each quadratic product of the retained test agrees with the pulse product. If one factor
could contain a moved older exponent, its companion is strictly below the pulse and has an
inactive unshared exponent. A factor on the earlier diagonal itself has the same zero. -/
theorem older_quad_part_eq {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {m A p b a j k : ℕ}
    (old : OldSupport X m A p) (flat : ∀ s, 2 ≤ s → s ≤ b → coeff s φ = 0)
    (mA : m ≤ A) (pulse : A ≤ m + b) (budget : a + j + k < A + (m + b))
    (ha : ¬OldActive X m a) (hj : ¬OldActive X m j) (hk : ¬OldActive X m k) :
    quadPart (substXY φ X) a j k = quadPart (pulsePart X A) a j k := by
  have product {i l i' l' : ℕ} (bd : i + l + i' + l' < A + (m + b))
      (one : ¬OldActive X m i ∨ ¬OldActive X m l)
      (two : ¬OldActive X m i' ∨ ¬OldActive X m l') :
      substXY φ X i l * substXY φ X i' l' = pulsePart X A i l * pulsePart X A i' l' := by
    by_cases L : i + l < m + b
    · by_cases R : i' + l' < m + b
      · rw [undo_eq_pulse_of_low hφ h1 old flat mA L one,
          undo_eq_pulse_of_low hφ h1 old flat mA R two]
      · have e : pulsePart X A i l = 0 := ite_eq_right (by omega)
        rw [undo_eq_pulse_of_low hφ h1 old flat mA L one, e, zero_mul, zero_mul]
    have e : pulsePart X A i' l' = 0 := ite_eq_right (by omega)
    rw [undo_eq_pulse_of_low hφ h1 old flat mA (by omega) two, e, mul_zero, mul_zero]
  unfold quadPart
  congr 1
  · congr 1
    · exact sum_congr rfl fun q hq => product (by have := mem_range.1 hq; omega)
        (Or.inl ha) (Or.inr hj)
    · exact sum_congr rfl fun q hq => product (by have := mem_range.1 hq; omega)
        (Or.inl ha) (Or.inr hk)
  · exact sum_congr rfl fun q hq => product (by have := mem_range.1 hq; omega)
      (Or.inr hk) (Or.inr hj)

/-- The addition made by undo in a measured arm. This uses the true exponent convention
`i + j = M - e + u`, even when the input index is absent. -/
noncomputable def undoArmError (φ : PowerSeries HField) (X : ℕ → ℕ → HField)
    (M e u i : ℕ) : HField :=
  armF (substXY φ X) M e u i - armF X M e u i

private theorem undo_arm_support {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b u i : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (cM : c ≤ M) (ec : e ≤ c) (cb : c < b) (ub : u < b)
    (nz : undoArmError φ X M e u i ≠ 0) :
    i ≤ M + u - e ∧ b ≤ c - e + u ∧
      (OldActive X (M - c) i ∨ OldActive X (M - c) (M + u - e - i)) := by
  have fits : i + e ≤ M + u := by
    by_contra H
    exact nz (by simp [undoArmError, armF, H])
  have ne : substXY φ X i (M + u - e - i) ≠ X i (M + u - e - i) := by
    simpa only [undoArmError, armF, ite_eq_left fits, sub_ne_zero] using nz
  obtain ⟨lo, oldSite⟩ := undo_support hφ h1 old flat (by omega) (by omega) ne
  exact ⟨by omega, by omega, oldSite⟩

/-- The fixed direction arm cannot receive an older correction in a measured test. The
old mate of the direction is small, and its other exponent after undo is `< 2b`. -/
theorem direction_undo_arm_zero {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b u t : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (cM : c ≤ M) (ec : e ≤ c) (cb : c < b) (ub : u < b) (tb : t ≤ b) (tM : t ≤ M)
    (bp : 2 * b ≤ p) : undoArmError φ X M e u (M - t) = 0 := by
  by_contra nz
  obtain ⟨-, -, h | h⟩ := undo_arm_support hφ h1 old flat cM ec cb ub nz
  · exact old_inactive_of_small_mate old (by omega) h
  · have := (old.site _ h).1
    omega

private theorem one_period_left {b : ℕ} {x : ℤ} (hb : 0 < b)
    (lo : -(2 * b : ℤ) < x) (hi : x < b) (dvd : (b : ℤ) ∣ x) : x = -(b : ℤ) ∨ x = 0 := by
  obtain ⟨q, eq⟩ := dvd
  have upper : q ≤ 0 := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega) (show (0 : ℤ) ≤ b by omega)
    omega
  have lower : -1 ≤ q := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show q ≤ (-2 : ℤ) by omega) (show (0 : ℤ) ≤ b by omega)
    omega
  have : q = -1 ∨ q = 0 := by omega
  rcases this with rfl | rfl
  · left
    simpa using eq
  · right
    simpa using eq

private theorem active_mate {X : ℕ → ℕ → HField} {m A p i : ℕ}
    (old : OldSupport X m A p) (active : OldActive X m i) : OldActive X m (m - i) := by
  obtain ⟨im, ne⟩ := active
  refine ⟨by omega, ?_⟩
  rw [show m - (m - i) = i by omega, old.skew (m - i) i]
  exact neg_ne_zero.2 ne

private theorem ent_cross_cut {F G : Diagram} {M e cut : ℕ} {h : Coequal F G M}
    {hr : ∀ i j, i + j + e < M → SkewExistenceAyb.ent h.xM i j = 0}
    (hc : IsCut F cut) {x j : ℤ} (xc : x ≤ cut) (cj : (cut : ℤ) < j) :
    (h.board e hr).ent x j = 0 := by
  by_cases out : x < 0 ∨ (M : ℤ) < j
  · exact board_ent_outside out
  push Not at out
  obtain ⟨i, eqi⟩ : ∃ i : ℕ, (i : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨y, eqj⟩ : ∃ y : ℕ, (y : ℤ) = j := ⟨j.toNat, by omega⟩
  rw [← eqi, ← eqj]
  exact board_ent_cut hc (by omega) (by omega) (by omega)

/-- The correction at the private differentiated row multiplies two entries which are
individually zero. Its only possible source is one period before the opening; the
moving arm crosses the true opening cut and the fixed arm clips beyond the true end. -/
theorem row_undo_correction_cancels {F G : Diagram} {M c e p b u o k t I : ℕ}
    {h : Coequal F G M} {hr : ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0}
    {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (cM : c ≤ M) (ec : e ≤ c) (cb : c < b) (ub : u < b) (bp : b ∣ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o)
    (cut : 0 < o → IsCut F (o - 1))
    (Ieq : (I : ℤ) = (o : ℤ) + k + t - e) (Ipos : o < I)
    (Ihi : I < o + b + (c - e)) (priv : ¬b ∣ I) :
    undoArmError φ X M e u I *
      ((h.board c hr).ent ((o : ℤ) + k - u) (o + c : ℕ)
        - (h.board c hr).ent ((M : ℤ) - t) ((M : ℤ) - t + c - k + u)) = 0 := by
  by_cases nz : undoArmError φ X M e u I = 0
  · rw [nz, zero_mul]
  obtain ⟨fit, cost, active | mate⟩ := undo_arm_support hφ h1 old flat cM ec cb ub nz
  · exact (priv (bp.trans (old.site _ active).2)).elim
  have mateLe := mate.1
  have eqm : M - c - (M + u - e - I) = I - (c - e + u) := by omega
  have source : OldActive X (M - c) (I - (c - e + u)) :=
    eqm ▸ active_mate old mate
  have sourceDvd : b ∣ I - (c - e + u) := bp.trans (old.site _ source).2
  have moves : (b : ℤ) ∣ ((I - (c - e + u) : ℕ) : ℤ) - o :=
    dvd_sub (Int.natCast_dvd_natCast.2 sourceDvd) (Int.natCast_dvd_natCast.2 ob)
  have eq : ((I - (c - e + u) : ℕ) : ℤ) - o = -(b : ℤ) := by
    rcases one_period_left (by omega) (by omega) (by omega) moves with z | z
    · exact z
    · have q : I - (c - e + u) = o := by omega
      exact (quiet (q ▸ source)).elim
  have left : (h.board c hr).ent ((o : ℤ) + k - u) (o + c : ℕ) = 0 := by
    by_cases o0 : o = 0
    · exact board_ent_outside (Or.inl (by omega))
    · exact ent_cross_cut (cut (Nat.pos_of_ne_zero o0)) (by omega) (by omega)
  have right : (h.board c hr).ent ((M : ℤ) - t) ((M : ℤ) - t + c - k + u) = 0 :=
    board_ent_outside (Or.inr (by omega))
  rw [left, right, sub_zero, mul_zero]

/-- At an inactive free closing the moving-column correction is confined to the singular
grade `b-(c-e)`, which is retained with its actual bracket, not replaced by a period. -/
theorem closing_undo_arm_support {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b u o : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (fit : o + c ≤ M) (ec : e ≤ c) (cb : c < b) (ub : u < b)
    (bp : b ∣ p) (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o)
    (ne : undoArmError φ X M e u (M - (o + c)) ≠ 0) :
    u = b - (c - e) ∧ OldActive X (M - c) (o + b) := by
  obtain ⟨-, cost, act | act⟩ := undo_arm_support hφ h1 old flat (by omega) ec cb ub ne
  · have := active_mate old act
    rw [show M - c - (M - (o + c)) = o by omega] at this
    exact (quiet this).elim
  rw [show M + u - e - (M - (o + c)) = o + (c - e + u) by omega] at act
  have d := Nat.dvd_sub (bp.trans (old.site _ act).2) ob
  rw [Nat.add_sub_cancel_left] at d
  have eq : c - e + u = b := by
    obtain ⟨q, hq⟩ := d
    have q1 : q = 1 := by
      rcases q with _ | _ | q
      · rw [mul_zero] at hq
        omega
      · rfl
      · have le := Nat.mul_le_mul_left b (show 2 ≤ q + 1 + 1 by omega)
        omega
    rwa [q1, mul_one] at hq
  exact ⟨by omega, by rwa [eq] at act⟩

/-- At a true terminal next column the potential old source is the final site of the old
diagonal. It has mate zero and is inactive, so no older correction enters that column. -/
theorem terminal_closing_undo_arm_zero {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b u o : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (terminal : o + b + c = M) (ec : e ≤ c) (cb : c < b) (ub : u < b)
    (bp : b ∣ p) (p0 : 0 < p) (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o) :
    undoArmError φ X M e u (M - (o + c)) = 0 := by
  by_contra ne
  have act := (closing_undo_arm_support hφ h1 old flat (by omega) ec cb ub bp ob quiet ne).2
  exact old_inactive_of_small_mate old (by omega) act

private theorem singular_bracket_eq {F G : Diagram} {M c b o i t : ℕ}
    {h : Coequal F G M} {hr : ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0}
    (ihi : i < b + c) (iB : i ≠ b) (it : i < b + t) (t0 : 0 < t)
    (before : IsCut F (o + b - 1)) (after : IsCut F (o + b + c)) (initial : IsCut F c)
    (retained : ∀ a j : ℕ, 0 < a → a ≤ j → j < c →
      (h.board c hr).ent (o + b + a : ℕ) (o + b + j : ℕ) = (h.board c hr).ent a j)
    (quiet : t = c → b < i →
      (h.board c hr).ent (o + i : ℕ) (o + b + c : ℕ) = (h.board c hr).ent ((i : ℤ) - b) c) :
    (h.board c hr).ent (o + i : ℕ) (o + b + t : ℕ) = (h.board c hr).ent ((i : ℤ) - b) t := by
  by_cases ib : i < b
  · exact (ent_cross_cut before (by push_cast; omega) (by push_cast; omega)).trans
      (board_ent_outside (Or.inl (by omega))).symm
  have bi : b < i := by omega
  rcases lt_trichotomy t c with tc | tc | ct
  · have e := retained (i - b) t (by omega) (by omega) tc
    rwa [show o + b + (i - b) = o + i by omega, Nat.cast_sub (by omega : b ≤ i)] at e
  · subst t
    exact quiet rfl bi
  · exact (ent_cross_cut after (by push_cast; omega) (by push_cast; omega)).trans
      (ent_cross_cut initial (by omega) (by omega)).symm

/-- The part of one measured ordered column grade due to undo of the older layer.
The three errors are at the actual row, complementary column, and direction exponents.
The four entries are those in `eq:padded-arms`. -/
noncomputable def olderColumnArm (B : Board HField) (φ : PowerSeries HField)
    (X : ℕ → ℕ → HField) (e c o k t I u : ℕ) : HField :=
  let row := undoArmError φ X B.l e u I
  let close := undoArmError φ X B.l e u (B.l - (o + c))
  let dir := undoArmError φ X B.l e u (B.l - t)
  (row + dir) * B.ent ((o : ℤ) + k - u) (o + c : ℕ)
    - (close + dir) * B.ent I ((o : ℤ) + c + t - e + u)
    + close * B.ent ((t : ℤ) - c + k - u) t
    - row * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + c - k + u)

/-- The added older terms cancel at each measured grade of the actual retained closing
column. At the singular grade the remaining coefficient is kept on its two real entries.
At a true terminal that coefficient has no old source; otherwise the retained upper
comparison, actual cuts or the quiet positive closing row give the bracket equality. -/
theorem older_column_arm_eq_zero {F G : Diagram} {M c e p b u o k t i : ℕ}
    {h : Coequal F G M} {hr : ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0}
    {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (ec : e < c) (cb : c < b) (ub : u < b) (bp : b ∣ p) (bigp : 2 * b ≤ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o)
    (fit : o + b + c ≤ M) (kB : k < b) (t0 : 0 < t) (tB : t ≤ b)
    (ieq : (i : ℤ) = (k : ℤ) + t - e) (i0 : 0 < i)
    (ihi : i < b + (c - e)) (priv : ¬b ∣ i)
    (cut : 0 < o → IsCut F (o - 1))
    (before : IsCut F (o + b - 1)) (after : o + b + c < M → IsCut F (o + b + c))
    (initial : IsCut F c)
    (retained : ∀ a j : ℕ, 0 < a → a ≤ j → j < c →
      (h.board c hr).ent (o + b + a : ℕ) (o + b + j : ℕ) = (h.board c hr).ent a j)
    (nextQuiet : o + b + c < M → t = c → b < i →
      (h.board c hr).ent (o + i : ℕ) (o + b + c : ℕ) = (h.board c hr).ent ((i : ℤ) - b) c) :
    olderColumnArm (h.board c hr) φ X e c o k t (o + i) u = 0 := by
  have cM : c ≤ M := by omega
  have priv' : ¬b ∣ o + i := fun dvd => priv (by
    have d := Nat.dvd_sub dvd ob
    rwa [Nat.add_sub_cancel_left] at d)
  have row := row_undo_correction_cancels (h := h) (hr := hr) hφ h1 old flat cM ec.le cb ub
    bp ob quiet cut (by push_cast; omega : ((o + i : ℕ) : ℤ) = (o : ℤ) + k + t - e)
    (by omega) (by omega) priv'
  have dir := direction_undo_arm_zero hφ h1 old flat cM ec.le cb ub tB (by omega) bigp
  have close : undoArmError φ X M e u (M - (o + c)) *
      ((h.board c hr).ent ((t : ℤ) - c + k - u) t
        - (h.board c hr).ent (o + i : ℕ) ((o : ℤ) + c + t - e + u)) = 0 := by
    by_cases ne : undoArmError φ X M e u (M - (o + c)) = 0
    · rw [ne, zero_mul]
    have uk := (closing_undo_arm_support hφ h1 old flat (by omega) ec.le cb ub bp ob quiet ne).1
    have proper : o + b + c < M := by
      by_contra n
      exact ne (terminal_closing_undo_arm_zero hφ h1 old flat (by omega)
        ec.le cb ub bp (by omega) ob quiet)
    have same := singular_bracket_eq (h := h) (hr := hr) (i := i) (by omega)
      (fun z => priv (z.symm ▸ (dvd_rfl : b ∣ b))) (by omega) t0
      before (after proper) initial retained
      (nextQuiet proper)
    rw [show (t : ℤ) - c + k - u = (i : ℤ) - b by omega,
      show (o : ℤ) + c + t - e + u = ((o + b + t : ℕ) : ℤ) by omega, same, sub_self, mul_zero]
  unfold olderColumnArm
  change (_ + undoArmError φ X M e u (M - t)) * _
    - (undoArmError φ X M e u (M - (o + c)) + undoArmError φ X M e u (M - t)) * _
    + undoArmError φ X M e u (M - (o + c)) * _
    - undoArmError φ X M e u (o + i) * _ = 0
  rw [dir, add_zero, add_zero]
  change undoArmError φ X M e u (o + i) * (h.board c hr).ent ((o : ℤ) + k - u) (o + c : ℕ)
    - undoArmError φ X M e u (M - (o + c)) *
        (h.board c hr).ent (o + i : ℕ) ((o : ℤ) + c + t - e + u)
    + undoArmError φ X M e u (M - (o + c)) * (h.board c hr).ent ((t : ℤ) - c + k - u) t
    - undoArmError φ X M e u (o + i) *
        (h.board c hr).ent ((M : ℤ) - t) ((M : ℤ) - t + c - k + u) = 0
  linear_combination row + close

private theorem column_unshared_inactive {X : ℕ → ℕ → HField} {M c e p b o i t : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (bp : b ∣ p) (bigp : 2 * b ≤ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o) (fit : o + c ≤ M)
    (tM : t ≤ M) (tB : t ≤ b) (cb : c < b) (priv : ¬b ∣ i) :
    ¬OldActive X (M - c) (o + i) ∧ ¬OldActive X (M - c) (M - (o + c)) ∧
      ¬OldActive X (M - c) (M - t) := by
  refine ⟨?_, ?_, old_inactive_of_small_mate old (by omega)⟩
  · intro act
    have dv := Nat.dvd_sub (bp.trans (old.site _ act).2) ob
    apply priv
    rwa [Nat.add_sub_cancel_left] at dv
  · intro act
    have act' := active_mate old act
    rw [show M - c - (M - (o + c)) = o by omega] at act'
    exact quiet act'

/-- The physical grades strictly before the pulse contribute nothing to the ordered column
test. This evaluates the three actual exponents; it does not assume negative grades vanish
on the rest of the physical diagram. -/
theorem older_grades_before_pulse_zero {F G : Diagram} {M c e p b o i t v : ℕ}
    {h : Coequal F G M} {hr : ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0}
    {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ n, 2 ≤ n → n ≤ b → coeff n φ = 0)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X) (vR : v < c - e)
    (cb : c < b) (bp : b ∣ p) (bigp : 2 * b ≤ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o) (fit : o + c ≤ M)
    (tM : t ≤ M) (tB : t ≤ b) (priv : ¬b ∣ i) :
    (h.board c hr).arm v (o + i) = 0 ∧ (h.board c hr).arm v (M - (o + c)) = 0 ∧
      (h.board c hr).arm v (M - t) = 0 := by
  obtain ⟨a, b', k⟩ := column_unshared_inactive old bp bigp ob quiet fit tM tB cb priv
  have arm (s : ℕ) (hs : ¬OldActive X (M - c) s) : (h.board c hr).arm v s = 0 := by
    change armF (SkewExistenceAyb.ent h.xM) M c v s = 0
    rw [physical, armF]
    split_ifs with fits
    · rw [undo_eq_pulse_of_low hφ h1 old flat (by omega) (by omega) (Or.inl hs), pulsePart,
        ite_eq_right (by omega)]
    · rfl
  exact ⟨arm _ a, arm _ b', arm _ k⟩

/-- At the retained derivative pair a negative grade has the actual intervening zero.
The full quadratic part, evaluated at the three physical exponents, sees only the pulse.
The equality of the remaining pulse values at two translated placements is a separate
period producer. -/
theorem retained_derivative_quad_transport {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b o k t i : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ k, 2 ≤ k → k ≤ b → coeff k φ = 0)
    (ec : e ≤ c) (cb : c < b) (bp : b ∣ p) (bigp : 2 * b ≤ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o)
    (fit : o + c ≤ M) (tM : t ≤ M) (kB : k < b) (tB : t ≤ b)
    (ieq : (i : ℤ) = (k : ℤ) + t - e)
    (ihi : i < b + (c - e)) (priv : ¬b ∣ i) :
    substXY φ X (o + i) (M - (o + c)) = pulsePart X (M - e) (o + i) (M - (o + c)) ∧
      quadPart (substXY φ X) (o + i) (M - (o + c)) (M - t) =
        quadPart (pulsePart X (M - e)) (o + i) (M - (o + c)) (M - t) := by
  obtain ⟨row, col, dir⟩ := column_unshared_inactive old bp bigp ob quiet fit tM tB cb priv
  refine ⟨?_, older_quad_part_eq hφ h1 old flat (by omega) (by omega) (by omega) row col dir⟩
  by_cases high : M - e ≤ o + i + (M - (o + c))
  · rw [pulsePart, ite_eq_left high]
    exact undo_eq_of_inactive hφ h1 old flat (by omega) (by omega) row col
  · exact undo_eq_pulse_of_low hφ h1 old flat (by omega) (by omega) (Or.inl row)

/-- The normalized coefficient of one ordered grade. This has the same physical individual
entries as `Board.armsZ`; only the three arm factors use the pulse array. -/
noncomputable def normalizedColumnGrade (B : Board HField) (X : ℕ → ℕ → HField)
    (e c o k t I u : ℕ) : HField :=
  let R := armF X B.l e u I
  let C := armF X B.l e u (B.l - (o + c))
  let T := armF X B.l e u (B.l - t)
  (R + T) * B.ent ((o : ℤ) + k - u) (o + c : ℕ)
    - (C + T) * B.ent I ((o : ℤ) + c + t - e + u)
    + C * B.ent ((t : ℤ) - c + k - u) t
    - R * B.ent ((B.l : ℤ) - t) ((B.l : ℤ) - t + c - k + u)

private theorem reindex_arm {X : ℕ → ℕ → HField} {M c e u i : ℕ} (ec : e ≤ c) :
    armF X M c (u + (c - e)) i = armF X M e u i := by
  unfold armF
  refine if_congr (by omega) ?_ rfl
  rw [show M + (u + (c - e)) - c - i = M + u - e - i by omega]

/-- The older-linear summand is exactly the difference between the physical ordered grade
and its normalized grade, with no change to the individual kernel on which it acts. -/
theorem older_column_arm_is_difference (B : Board HField) {φ : PowerSeries HField}
    {X : ℕ → ℕ → HField} {e c o k t I u : ℕ} (he : B.e = c) (ec : e ≤ c)
    (physical : B.X = substXY φ X) :
    B.armsZ ((o : ℤ) + k + (c - e : ℕ)) ((e : ℤ) - k) t I (o + c) (u + (c - e))
      - normalizedColumnGrade B X e c o k t I u = olderColumnArm B φ X e c o k t I u := by
  unfold Board.armsZ Board.arm normalizedColumnGrade olderColumnArm undoArmError
  rw [he, physical, reindex_arm ec, reindex_arm ec, reindex_arm ec]
  have r : ((c - e : ℕ) : ℤ) = c - e := by rw [Nat.cast_sub ec]
  push_cast
  rw [r]
  have first : (o : ℤ) + k + (c - e) - (u + (c - e)) = o + k - u := by ring
  have second : (o : ℤ) + c + t - c + (u + (c - e)) = o + c + t - e + u := by ring
  have small : (t : ℤ) - ((e : ℤ) - k) - (u + (c - e)) = t - c + k - u := by ring
  have large : (B.l : ℤ) - t + ((e : ℤ) - k) + (u + (c - e)) = B.l - t + c - k + u := by ring
  rw [first, second, small, large]
  ring

/-- On the retained heat window the physical difference is the pulse with the older
diagonal removed. This includes the actual zero-input column when it is in the window. -/
theorem undo_retained_eq_pulse {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField} {M c e p b o i j : ℕ}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ s, 2 ≤ s → s ≤ b → coeff s φ = 0)
    (ec : e ≤ c) (cb : c < b) (bp : b ∣ p) (ob : b ∣ o) (room : o + b ≤ M)
    (quiet : ¬OldActive X (M - c) o) (ib : i < b) (jb : j < b) (grade : i + e < j + b) :
    substXY φ X (o + i) (M - (o + j)) = pulsePart X (M - e) (o + i) (M - (o + j)) := by
  rw [undo_retained_period hφ h1 old flat ec cb bp room ob quiet ib jb grade, pulsePart]
  split_ifs with yes
  · rfl
  · by_contra nz
    have eq : o + i + (M - (o + j)) = M - c := by
      by_contra he
      exact nz (old.gap _ _ (by omega) he)
    have inactive := (retained_exponents_inactive old cb bp room ob quiet ib jb).1
    exact inactive ⟨by omega, by rwa [show M - c - (o + i) = M - (o + j) by omega]⟩

/-- The physical ordered equation reduces to the measured normalized grades on the retained
column plus the displayed high tail. No periodicity of the pulse or vanishing of the high
tail is used. -/
theorem ordered_column_pulse_reduction {F G : Diagram} {M c e p b o k t i : ℕ}
    {h : Coequal F G M} {hr : ∀ i j, i + j + c < M → SkewExistenceAyb.ent h.xM i j = 0}
    {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ n, 2 ≤ n → n ≤ b → coeff n φ = 0)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X)
    (ec : e < c) (cb : c < b) (bp : b ∣ p) (bigp : 2 * b ≤ p)
    (ob : b ∣ o) (quiet : ¬OldActive X (M - c) o)
    (fit : o + b + c ≤ M) (kB : k < b) (t0 : 0 < t) (tB : t ≤ b)
    (ieq : (i : ℤ) = (k : ℤ) + t - e) (i0 : 0 < i)
    (ihi : i < b + (c - e)) (priv : ¬b ∣ i)
    (cut : 0 < o → IsCut F (o - 1))
    (before : IsCut F (o + b - 1)) (after : o + b + c < M → IsCut F (o + b + c))
    (initial : IsCut F c)
    (retained : ∀ a j : ℕ, 0 < a → a ≤ j → j < c →
      (h.board c hr).ent (o + b + a : ℕ) (o + b + j : ℕ) = (h.board c hr).ent a j)
    (nextQuiet : o + b + c < M → t = c → b < i →
      (h.board c hr).ent (o + i : ℕ) (o + b + c : ℕ) = (h.board c hr).ent ((i : ℤ) - b) c) :
    (h.board c hr).deriv (o + i) (M - (o + c)) (M - t) =
      ∑ u ∈ range b, normalizedColumnGrade (h.board c hr) X e c o k t (o + i) u +
      (∑ v ∈ Ico (c - e + b) (M + c + 1),
        (h.board c hr).armsZ ((o : ℤ) + k + (c - e : ℕ)) ((e : ℤ) - k) t (o + i) (o + c) v) +
      quadPart (pulsePart X (M - e)) (o + i) (M - (o + c)) (M - t) := by
  let B := h.board c hr
  let r := c - e
  let x : ℤ := (o : ℤ) + k + r
  let T : ℤ := (e : ℤ) - k
  let F (v : ℕ) := B.armsZ x T t (o + i) (o + c) v
  have rZ : (r : ℤ) = c - e := Nat.cast_sub ec.le
  have Il : o + i ≤ B.l := by change o + i ≤ M; omega
  have Jl : o + c ≤ B.l := by change o + c ≤ M; omega
  have tl : t ≤ B.l := by change t ≤ M; omega
  have U : B.e + B.l < M + c + 1 := by change c + M < M + c + 1; omega
  have eq := B.ordered_armsZ (x := x) (T := T) (t := t) (I := o + i) (J := o + c)
    (U := M + c + 1) (by change ((o + i : ℕ) : ℤ) = x + t - c; dsimp [x]; omega)
    (by dsimp [x, T]; rw [rZ]; ring) Il Jl t0 tl U
  have physicalQuad : quadPart B.X (o + i) (M - (o + c)) (M - t) =
      quadPart (pulsePart X (M - e)) (o + i) (M - (o + c)) (M - t) := by
    change quadPart (SkewExistenceAyb.ent h.xM) (o + i) (M - (o + c)) (M - t) = _
    rw [physical]
    exact (retained_derivative_quad_transport hφ h1 old flat ec.le cb bp bigp ob quiet
      (by omega) (by omega) kB tB ieq ihi priv).2
  change B.deriv (o + i) (M - (o + c)) (M - t) =
    (∑ v ∈ range (M + c + 1), F v) + quadPart B.X (o + i) (M - (o + c)) (M - t) at eq
  rw [physicalQuad] at eq
  have low : ∑ v ∈ range r, F v = 0 := by
    refine sum_eq_zero fun v hv => ?_
    obtain ⟨a, j, k'⟩ := older_grades_before_pulse_zero (h := h) (hr := hr) hφ h1 old flat
      physical (mem_range.1 hv) cb bp bigp ob quiet (by omega) (by omega) tB priv
    simp only [F, Board.armsZ, B, a, show (h.board c hr).l = M from rfl, j, k',
      add_zero, zero_mul, sub_self]
  have mid : ∑ v ∈ Ico r (r + b), F v =
      ∑ u ∈ range b, normalizedColumnGrade B X e c o k t (o + i) u := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun u hu => ?_
    have transport := older_column_arm_is_difference B (φ := φ) (X := X) (e := e) (c := c)
      (o := o) (k := k) (t := t) (I := o + i) (u := u) rfl ec.le physical
    rw [older_column_arm_eq_zero (h := h) (hr := hr) hφ h1 old flat ec cb (mem_range.1 hu)
      bp bigp ob quiet fit kB t0 tB ieq i0 ihi priv cut before after initial retained nextQuiet]
      at transport
    exact sub_eq_zero.1 (by simpa [F, x, T, r, Nat.add_comm] using transport)
  have hi : r + b ≤ M + c + 1 := by dsimp [r]; omega
  have lo : r ≤ r + b := Nat.le_add_right _ _
  rw [← sum_range_add_sum_Ico F (lo.trans hi), low, zero_add,
    ← sum_Ico_consecutive F lo hi, mid] at eq
  exact eq

section Compensated

open Matrix

/-- One of the two factors in the actual compensated product. The `true` factor is
the difference in interval coordinates, with `X` in exponent coordinates. -/
noncomputable def heatFactor {F G : Diagram} {M : ℕ} (h : Coequal F G M)
    (X : ℕ → ℕ → HField) (varies : Bool) (i j : ℕ) : HField :=
  if varies then X i (M - j) else cI h i j

/-- The actual heat product restricted to a fitted period. The interval includes every
intermediate at the pulse grade, including the closing diagonal. -/
noncomputable def retainedHeatProduct {F G : Diagram} {M : ℕ} (h : Coequal F G M)
    (X : ℕ → ℕ → HField) (a b : Bool) (o width I J : ℕ) : HField :=
  ∑ p ∈ Ico o (o + width), ∑ q ∈ Ico o (o + width),
    heatFactor h X a I p * (if q ≤ p then coeff (p - q) (heatW h) else 0) *
      heatFactor h X b q J

private theorem heat_factor_cut {F G : Diagram} {M : ℕ} {h : Coequal F G M} {i j k : ℕ}
    (cF : IsCut F k) (cG : IsCut G k) (ik : i ≤ k) (kj : k < j) (jl : j ≤ M) (a : Bool) :
    heatFactor h (SkewExistenceAyb.ent h.xM) a i j = 0 := by
  have f := cM_eq_zero_of_cut h.left h.span_left cF ik kj jl
  have g := cM_eq_zero_of_cut h.right h.span_right cG ik kj jl
  have il : i < M + 1 := by omega
  have jl' : M - j < M + 1 := by omega
  cases a
  · exact f
  · change SkewExistenceAyb.ent h.xM i (M - j) = 0
    rw [Coequal.xM, ent_of_lt _ il jl', Matrix.sub_apply,
      ← ent_of_lt (cM h.right h.span_right) il jl', ← ent_of_lt (cM h.left h.span_left) il jl',
      g, f, sub_self]

open private sandwich from SkewExistenceAyb.Slab.ZeroLine in
/-- The complete incident compensated product clips to the actual retained period by its
two true cuts, on both boards. On the clipped rectangle the older terms disappear from
every difference factor. The Boolean choices include both mixed products and the
quadratic product in `eq:force-identity`; no whole-force equality is assumed. -/
theorem retained_heat_product_of_cuts {F G : Diagram} {M c e p b o k : ℕ}
    (h : Coequal F G M) {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ s, 2 ≤ s → s ≤ b → coeff s φ = 0)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X)
    (ec : e ≤ c) (cb : c < b) (bp : b ∣ p) (ob : b ∣ o)
    (quiet : ¬OldActive X (M - c) o) (room : o + b ≤ M) (ek : e ≤ k) (kb : k < b)
    (beforeF : 0 < o → IsCut F (o - 1)) (beforeG : 0 < o → IsCut G (o - 1))
    (nextF : IsCut F (o + b - 1)) (nextG : IsCut G (o + b - 1)) (a a' : Bool) :
    SkewExistenceAyb.ent ((if a then h.xM else cM h.left h.span_left) * h.compensator *
        (if a' then h.xM else cM h.left h.span_left)) (o + k - e) (M - (o + c)) =
      retainedHeatProduct h (pulsePart X (M - e)) a a' o b (o + k - e) (o + c) := by
  let I := o + k - e
  let J := o + c
  change SkewExistenceAyb.ent (_ * h.compensator * _) I (M - J) = _
  unfold Coequal.compensator
  rw [sandwich h _ _ (by dsimp [I]; omega) (by dsimp [J]; omega)]
  have use (d : Bool) (i j : ℕ) :
      SkewExistenceAyb.ent (if d then h.xM else cM h.left h.span_left) i (M - j) =
        heatFactor h (SkewExistenceAyb.ent h.xM) d i j := by cases d <;> rfl
  simp only [use, retainedHeatProduct]
  have subset : Ico o (o + b) ⊆ range (M + 1) := by
    intro i hi
    have := (mem_Ico.1 hi).2
    exact mem_range.2 (by omega)
  have out (v w : ℕ) (vM : v ≤ M) (wM : w ≤ M) (wv : w ≤ v)
      (bad : v ∉ Ico o (o + b) ∨ w ∉ Ico o (o + b)) :
      heatFactor h (SkewExistenceAyb.ent h.xM) a I v *
            (if w ≤ v then coeff (v - w) (heatW h) else 0)
          * heatFactor h (SkewExistenceAyb.ent h.xM) a' w J = 0 := by
    by_cases vp : o + b ≤ v
    · rw [heat_factor_cut (h := h) (i := I) (j := v) nextF nextG (by dsimp [I]; omega)
        (by omega) vM a, zero_mul, zero_mul]
    have wlo : w < o := by
      rcases bad with vnot | wnot
      · by_contra z
        exact vnot (mem_Ico.2 ⟨by omega, by omega⟩)
      · by_contra z
        exact wnot (mem_Ico.2 ⟨by omega, by omega⟩)
    rw [heat_factor_cut (h := h) (i := w) (j := J) (beforeF (by omega)) (beforeG (by omega))
      (by omega) (by dsimp [J]; omega) (by dsimp [J]; omega) a', mul_zero]
  have left_cut :
      ∑ v ∈ range (M + 1), ∑ w ∈ range (M + 1),
        heatFactor h (SkewExistenceAyb.ent h.xM) a I v *
            (if w ≤ v then coeff (v - w) (heatW h) else 0) *
          heatFactor h (SkewExistenceAyb.ent h.xM) a' w J =
      ∑ v ∈ Ico o (o + b), ∑ w ∈ Ico o (o + b),
        heatFactor h (SkewExistenceAyb.ent h.xM) a I v *
            (if w ≤ v then coeff (v - w) (heatW h) else 0) *
          heatFactor h (SkewExistenceAyb.ent h.xM) a' w J := by
    rw [← sum_subset subset]
    · refine sum_congr rfl fun v hv => (sum_subset subset fun w hw nw => ?_).symm
      · by_cases le : w ≤ v
        · exact out _ _ (by have := mem_range.1 (subset hv); omega)
            (by have := mem_range.1 hw; omega) le (Or.inr nw)
        · rw [ite_eq_right le, mul_zero, zero_mul]
    · intro v hv nv
      refine sum_eq_zero fun w hw => ?_
      by_cases le : w ≤ v
      · exact out _ _ (by have := mem_range.1 hv; omega)
          (by have := mem_range.1 hw; omega) le (Or.inl nv)
      · rw [ite_eq_right le, mul_zero, zero_mul]
  rw [left_cut]
  have escape (i j : ℕ) (ib : i < b) (jb : j < b) (grade : i + e < j + b) (v : Bool) :
      heatFactor h (SkewExistenceAyb.ent h.xM) v (o + i) (o + j) =
        heatFactor h (pulsePart X (M - e)) v (o + i) (o + j) := by
    cases v
    · rfl
    change SkewExistenceAyb.ent h.xM (o + i) (M - (o + j)) =
      pulsePart X (M - e) (o + i) (M - (o + j))
    rw [physical]
    exact undo_retained_eq_pulse hφ h1 old flat ec cb bp ob room quiet ib jb grade
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  obtain ⟨vlo, vhi⟩ := mem_Ico.1 hv
  obtain ⟨wlo, whi⟩ := mem_Ico.1 hw
  have e₁ := escape (k - e) (v - o) (by omega) (by omega) (by omega) a
  have e₂ := escape (w - o) c (by omega) cb (by omega) a'
  rw [show o + (k - e) = I by dsimp [I]; omega, Nat.add_sub_of_le vlo] at e₁
  rw [Nat.add_sub_of_le wlo] at e₂
  rw [e₁, show J = o + c from rfl, e₂]

/-- The physical compensated idempotence gives the identical retained equation for the pulse
on a quiet column, using the full fitted window, including its actual intermediate diagonal.
This is a local identity and makes no assertion about equality of two different seam loads. -/
theorem retained_pulse_idempotence {F G : Diagram} {M c e p b o k : ℕ}
    (h : Coequal F G M) {φ : PowerSeries HField} (hφ : constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p) (flat : ∀ s, 2 ≤ s → s ≤ b → coeff s φ = 0)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X)
    (ec : e ≤ c) (cb : c < b) (bp : b ∣ p) (ob : b ∣ o)
    (quiet : ¬OldActive X (M - c) o) (room : o + b ≤ M) (ek : e ≤ k) (kb : k < b)
    (beforeF : 0 < o → IsCut F (o - 1)) (beforeG : 0 < o → IsCut G (o - 1))
    (nextF : IsCut F (o + b - 1)) (nextG : IsCut G (o + b - 1)) :
    -retainedHeatProduct h (pulsePart X (M - e)) false true o b (o + k - e) (o + c)
      - retainedHeatProduct h (pulsePart X (M - e)) true false o b (o + k - e) (o + c)
      = pulsePart X (M - e) (o + k - e) (M - (o + c)) +
        retainedHeatProduct h (pulsePart X (M - e)) true true o b (o + k - e) (o + c) := by
  let I := o + k - e
  let J := M - (o + c)
  have il : I < M + 1 := by dsimp [I]; omega
  have jl : J < M + 1 := by dsimp [J]; omega
  have coordinate := congrArg (fun C => SkewExistenceAyb.ent C I J) h.xM_idempotence
  have sub' (C D : Matrix (Fin (M + 1)) (Fin (M + 1)) HField) :
      SkewExistenceAyb.ent (C - D) I J =
        SkewExistenceAyb.ent C I J - SkewExistenceAyb.ent D I J := by
    simp only [ent_of_lt _ il jl, Matrix.sub_apply]
  have add' (C D : Matrix (Fin (M + 1)) (Fin (M + 1)) HField) :
      SkewExistenceAyb.ent (C + D) I J =
        SkewExistenceAyb.ent C I J + SkewExistenceAyb.ent D I J := by
    simp only [ent_of_lt _ il jl, Matrix.add_apply]
  have neg' (C : Matrix (Fin (M + 1)) (Fin (M + 1)) HField) :
      SkewExistenceAyb.ent (-C) I J = -SkewExistenceAyb.ent C I J := by
    simp only [ent_of_lt _ il jl, Matrix.neg_apply]
  simp only [sub', add', neg'] at coordinate
  have replace := retained_heat_product_of_cuts h hφ h1 old flat physical ec cb bp ob quiet
    room ek kb beforeF beforeG nextF nextG
  have mixed₁ := replace false true
  have mixed₂ := replace true false
  have quadratic := replace true true
  simp only [Bool.false_eq_true, ite_false, ite_true] at mixed₁ mixed₂ quadratic
  change -SkewExistenceAyb.ent _ (o + k - e) (M - (o + c)) -
      SkewExistenceAyb.ent _ (o + k - e) (M - (o + c)) =
      SkewExistenceAyb.ent h.xM (o + k - e) (M - (o + c)) +
        SkewExistenceAyb.ent _ (o + k - e) (M - (o + c)) at coordinate
  have entry := undo_retained_eq_pulse hφ h1 old flat ec cb bp ob room quiet
    (i := k - e) (j := c) (by omega) cb (by omega)
  rw [show o + (k - e) = o + k - e by omega] at entry
  rwa [mixed₁, mixed₂, quadratic, physical, entry] at coordinate
end Compensated

/-- An offset of at least `b` in a chain-rule term cannot reach the pulse at a measured
total `< A+b`. The potential remaining old coefficient is zero at the unshifted exponent.
This is the support test for both one-coordinate shifts, before multiplying by the
coefficient of the vector field. -/
theorem shifted_chain_entries_zero {X : ℕ → ℕ → HField} {m A p b i j u : ℕ}
    (old : OldSupport X m A p) (fit : i + j < A + b) (bu : b ≤ u)
    (hi : ¬OldActive X m i) (hj : ¬OldActive X m j) :
    (u ≤ i → X (i - u) j = 0) ∧ (u ≤ j → X i (j - u) = 0) := by
  constructor
  · intro ui
    by_cases eq : i - u + j = m
    · by_contra ne
      apply hj
      refine ⟨by omega, ?_⟩
      rw [show m - j = i - u by omega, old.skew]
      exact neg_ne_zero.2 ne
    · exact old.gap _ _ (by omega) eq
  · intro uj
    by_cases eq : i + (j - u) = m
    · by_contra ne
      apply hi
      exact ⟨by omega, by rwa [show m - i = j - u by omega]⟩
    · exact old.gap _ _ (by omega) eq

/-- The initial raw bound when no possible first exponent below `Q` is old-active.
All preimages of the row stay below `Q`; no global physical reach bound is used. -/
theorem undo_initial_raw_zero {φ : PowerSeries HField} {X : ℕ → ℕ → HField}
    {m A p Q i j : ℕ} (old : OldSupport X m A p)
    (quiet : ∀ s < Q, ¬OldActive X m s) (iQ : i < Q) (low : i + j < A) :
    substXY φ X i j = 0 := by
  unfold substXY
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => ?_
  have := mem_range.1 hs
  have := mem_range.1 ht
  have z : X s t = 0 := by
    by_cases eq : s + t = m
    · by_contra ne
      exact quiet s (by omega) ⟨by omega, by rwa [show m - s = t by omega]⟩
    · exact old.gap _ _ (by omega) eq
  rw [z, mul_zero]

/-- The whole logarithmic derivative row above `i+e` is zero before the first old-active
exponent (`eq:old-raw`), using the true paired weight in `eq:log-row`. -/
theorem initial_raw_log_row_zero {F G : Diagram} {M c e p Q i : ℕ}
    (h : Coequal F G M) {φ : PowerSeries HField} {X : ℕ → ℕ → HField}
    (old : OldSupport X (M - c) (M - e) p)
    (physical : SkewExistenceAyb.ent h.xM = substXY φ X)
    (quiet : ∀ s < Q, ¬OldActive X (M - c) s) (iQ : i < Q) (iM : i ≤ M)
    (ℓ : ℕ+) (ℓM : (ℓ : ℕ) ≤ M) (high : i + e < (ℓ : ℕ)) :
    coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) = 0 := by
  rw [h.log_row ℓ ℓM iM]
  refine sum_eq_zero fun a ha => ?_
  rw [mem_range] at ha
  rw [physical, undo_initial_raw_zero old quiet iQ (by omega), zero_mul]

end SkewExistenceAyb.OlderReach
