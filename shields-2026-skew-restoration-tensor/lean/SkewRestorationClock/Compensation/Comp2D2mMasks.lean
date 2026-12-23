/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mMasks.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mLists
import SkewRestorationClock.Compensation.Comp2UnionBridge

/-!
# `d = 2m`: the two sectors have the same masks

`prop:private-period`, the case `d = 2m`: "If `d = 2m`, the rises are exactly `0, m`. Apply
`lem:two-input` separately to `Q_0, Q_m` with `T = u_*`. ... Hence the positive upper triangles of
their first `m` sites agree.  Both are cut squares ... The northeast rank tests of `sec:clock` give
both literal flag lists, since the lower triangular gauges do not change the ranks.  Restoring the
common `11` makes the two sectors identical."

`d2m_masks`: with the permanent rises of the union walk exactly the multiples of `μ`, `d = 2μ`, and
the cyclic projections `Q_0`, `Q_μ` of the rotated, rise-suppressed selections agreeing at the entries
`(k, j)`, `0 < k ≤ j < μ` (the conclusion of `lem:two-input` for both), the masks `A`, `B` of the union
agree on the two sectors: `k ∈ A ↔ μ + k ∈ A`, `k ∈ B ↔ μ + k ∈ B` modulo `d`, `k < μ`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Matrix Finset

open Classical

variable {m : ℕ} (d : ℕ) (A B : Finset ℕ)

theorem bal_of_rises {μ : ℕ} (hμ : 0 < μ) (hd0 : 0 < d)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (hris : ∀ k, IsRise (walkW d A B) k ↔ μ ∣ k) {r : ℕ} (hr : μ ∣ r) :
    (rcnt d A B r μ : ℤ) = walkW d A B (r + μ) - walkW d A B r := by
  have hrise : IsRise (walkW d A B) r := (hris r).2 hr
  have h1 : rcnt d A B r μ = 1 := by
    unfold rcnt
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, hris]
    constructor
    · rintro ⟨hk, hdv⟩
      have : μ ∣ k := (Nat.dvd_add_right hr).1 hdv
      obtain ⟨c, hc⟩ := this
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · simpa using hc
      · nlinarith
    · rintro rfl
      exact ⟨hμ, by simpa using hr⟩
  obtain ⟨k', hk'r, hk'rise, hk'lev, hbetween⟩ := next_rise (walkW_step_le d A B)
    (walkW_add_period d A B hd0) (walkW_zero d A B) (walkW_pos_of_first d A B hd0 hfirst) hd0 hrise
  have hμk' : μ ∣ k' := (hris k').1 hk'rise
  have hrμ : IsRise (walkW d A B) (r + μ) := (hris _).2 (dvd_add hr dvd_rfl)
  have hk1 : r + μ ≤ k' := by
    obtain ⟨c, hc⟩ := hr
    obtain ⟨c', hc'⟩ := hμk'
    have : c < c' := by
      by_contra hcon
      push_neg at hcon
      have : μ * c' ≤ μ * c := Nat.mul_le_mul_left μ hcon
      omega
    nlinarith
  have hk2 : k' ≤ r + μ := by
    by_contra hcon
    push_neg at hcon
    exact hbetween (r + μ) (by omega) hcon hrμ
  have : k' = r + μ := le_antisymm hk2 hk1
  rw [h1, ← this, hk'lev]
  push_cast; ring

theorem mem_qCols {r N : ℕ} (k : Fin (m + 1)) :
    k ∈ qCols d A B m r N ↔
      (k : ℕ) < N ∧ ((r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k)) := by
  simp [qCols]

theorem mem_qRows {r N : ℕ} (k : Fin (m + 1)) :
    k ∈ qRows d B m r N ↔ (k : ℕ) < N ∧ (r + k) % d ∉ B := by
  simp [qRows]

/-- **The two sectors have the same masks.** -/
theorem d2m_masks {μ : ℕ} (hμ : 0 < μ) (hμm : μ ≤ m + 1) (hd0 : 0 < d)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (hris : ∀ k, IsRise (walkW d A B) k ↔ μ ∣ k)
    (L0 Lμ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧)
    (h0 : IsPaddedInverse (phaseMat (m + 1) jtSeries) L0 (qCols d A B m 0 (m + 1))
      (qRows d B m 0 (m + 1)))
    (hμ' : IsPaddedInverse (phaseMat (m + 1) jtSeries) Lμ (qCols d A B m μ (m + 1))
      (qRows d B m μ (m + 1)))
    (hagree : ∀ k j : ℕ, 0 < k → k ≤ j → j < μ →
      coeff k (cycApply (cycProj L0 jtSeries (cycSig L0 jtSeries ⟨0, Nat.succ_pos m⟩)) (X ^ j)) =
        coeff k (cycApply (cycProj Lμ jtSeries (cycSig Lμ jtSeries ⟨0, Nat.succ_pos m⟩)) (X ^ j))) :
    ∀ k, k < μ → ((k % d ∈ A ↔ (μ + k) % d ∈ A) ∧ (k % d ∈ B ↔ (μ + k) % d ∈ B)) := by
  have hr0 : IsRise (walkW d A B) 0 := (hris 0).2 (dvd_zero _)
  have hrμ : IsRise (walkW d A B) μ := (hris μ).2 dvd_rfl
  obtain ⟨L0', A0, B0, hp0, hA0, hB0, hent0, hrow0⟩ := sector_block d A B (r := 0) hr0 hμ hμm
    (bal_of_rises d A B hμ hd0 hfirst hris (dvd_zero _)) L0 h0
  obtain ⟨Lμ', Aμ, Bμ, hpμ, hAμ, hBμ, hentμ, hrowμ⟩ := sector_block d A B (r := μ) hrμ hμ hμm
    (bal_of_rises d A B hμ hd0 hfirst hris dvd_rfl) Lμ hμ'
  have hMlow : ∀ i c : Fin μ, i < c →
      blk μ hμm (constM (phaseMat (m + 1) (jtSeries : LambdaField⟦X⟧))) i c = 0 :=
    fun i c hic => isLower_constM_phaseMat _ _ _ (by
      rw [Fin.lt_def] at hic ⊢; simp only [Fin.val_castLE]; exact hic)
  have hlists := lists_eq_of_upper_eq hp0 hpμ hMlow hMlow hA0 hB0 hAμ hBμ (fun a b hab => by
    by_cases ha : (a : ℕ) = 0
    · have e1 := hrow0 b
      have e2 := hrowμ b
      have ea : a = ⟨0, hμ⟩ := Fin.ext ha
      subst ea
      rw [e1, e2]
    · rw [← hent0 a b, ← hentμ a b]
      exact hagree a b (Nat.pos_of_ne_zero ha) (Fin.le_def.1 hab) b.2)
  obtain ⟨hC, hI⟩ := hlists
  intro k hk
  have hkm : k < m + 1 := by omega
  have hCk := Finset.ext_iff.1 hC ⟨k, hk⟩
  have hIk := Finset.ext_iff.1 hI ⟨k, hk⟩
  simp only [mem_sel, mem_qCols, mem_qRows] at hCk hIk
  simp only [Fin.val_castLE, zero_add] at hCk hIk
  refine ⟨?_, ?_⟩
  · by_cases hk0 : k = 0
    · subst hk0
      have h1 := (isRise_walkW_mem d A B hr0).1
      have h2 := (isRise_walkW_mem d A B hrμ).1
      simp only [zero_add, add_zero] at h1 h2 ⊢
      exact ⟨fun _ => h2, fun _ => h1⟩
    · have n1 : ¬ IsRise (walkW d A B) k := fun h => by
        have := (hris k).1 h
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk this
      have n2 : ¬ IsRise (walkW d A B) (μ + k) := fun h => by
        have := (hris _).1 h
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk ((Nat.dvd_add_right dvd_rfl).1 this)
      constructor
      · intro hA
        exact (hCk.1 ⟨hkm, hA, n1⟩).2.1
      · intro hA
        exact (hCk.2 ⟨hkm, hA, n2⟩).2.1
  · constructor
    · intro hB
      by_contra hnB
      exact (hIk.2 ⟨hkm, hnB⟩).2 hB
    · intro hB
      by_contra hnB
      exact (hIk.1 ⟨hkm, hnB⟩).2 hB

end SkewRestorationClock.Compensation
