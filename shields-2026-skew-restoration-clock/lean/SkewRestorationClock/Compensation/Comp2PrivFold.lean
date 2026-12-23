/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PrivKernel
import SkewRestorationClock.Compensation.Comp2PrivTranslate
import SkewRestorationClock.Compensation.Comp2PrivIntExtD

/-!
# A template at `d` makes the one-sided projection `d`-periodic off the `d`-grid

For a balanced neutral reading `D` and `d ∣ p` with a template at `d`
(`|maskIn| + |maskOut| = d + 1`), the entries of the one-sided projection satisfy
`P(i, b + d) = [d ≤ i] P(i - d, b)` for every row `i` that is not a multiple of `d`
(`reading_entry_fold`).  This is `Comp2PrivKernel.proj_shift_offgrid` instantiated at the prefixes
`m = N d`: the reading supplies the padded inverse and the strip signal, the template supplies the
count `|A| + |B| = d + 1` of the folded system.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Domino

section Fold

variable (D : NeutralReading) {d : ℕ}

theorem foldHyp0_of_reading (hd : d ∣ D.p) (N : ℕ)
    (L : Matrix (Fin (N * d + 1)) (Fin (N * d + 1)) LambdaField) (u : LambdaField⟦X⟧)
    (hL : IsPaddedInverse (mulMat (N * d) jtSeries) L (selCols D (N * d)) (selRows D (N * d)))
    (hs : IsStripSignal (N * d) (selCols D (N * d)) (selRows D (N * d)) jtSeries u) :
    FoldHyp0 d N (maskIn D d) (maskOut D d) jtSeries u L (selCols D (N * d))
      (selRows D (N * d)) := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd D.hp
  refine ⟨hdpos, ?_, ?_, ?_, ?_, hL, hs, ?_, ?_⟩
  · intro r hr
    unfold maskIn at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hdpos
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ hdpos
  · intro r hr
    unfold maskOut at hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hdpos
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ hdpos
  · unfold maskIn; exact Finset.mem_insert_self _ _
  · unfold maskOut; exact Finset.mem_insert_self _ _
  · intro k hk
    rw [mem_selCols] at hk
    unfold maskIn
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k : ℕ) % D.p, hk.2, ?_⟩)
    exact (Nat.mod_mod_of_dvd _ hd)
  · intro k hk0 hkB
    rw [mem_selRows]
    refine ⟨hk0, ?_⟩
    by_contra hnot
    apply hkB
    unfold maskOut
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(k : ℕ) % D.p, ?_, ?_⟩)
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ D.hp), hnot⟩
    · exact (Nat.mod_mod_of_dvd _ hd)

theorem foldHyp_of_reading (hd : d ∣ D.p) (hT : Template D d) (N : ℕ)
    (L : Matrix (Fin (N * d + 1)) (Fin (N * d + 1)) LambdaField) (u : LambdaField⟦X⟧)
    (hL : IsPaddedInverse (mulMat (N * d) jtSeries) L (selCols D (N * d)) (selRows D (N * d)))
    (hs : IsStripSignal (N * d) (selCols D (N * d)) (selRows D (N * d)) jtSeries u) :
    FoldHyp d N (maskIn D d) (maskOut D d) jtSeries u L (selCols D (N * d)) (selRows D (N * d)) :=
  ⟨foldHyp0_of_reading D hd N L u hL hs, hT⟩

/-- **The excess of the union at `d` is at least one**: `d + 1 ≤ |maskIn| + |maskOut|` for every
balanced reading and `d ∣ p`.  A template at `d` is the minimal case. -/
theorem excess_ge_one_of_reading (hbal : D.C.card = D.I.card) (hd : d ∣ D.p) :
    d + 1 ≤ (maskIn D d).card + (maskOut D d).card := by
  obtain ⟨m, hm, hpm, L, u, hL, hs, hrel⟩ := reading_at' D hbal 1
  obtain ⟨N, hN⟩ : ∃ N, m = N * d := by
    obtain ⟨c, hc⟩ := dvd_trans hd hpm
    exact ⟨c, by rw [hc, Nat.mul_comm]⟩
  subst hN
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd D.hp
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at hm
    · exact h0
  exact excess_ge_one (foldHyp0_of_reading D hd N L u hL hs) hNpos

/-- **A template is the minimal excess.** -/
theorem template_iff_excess_le (hbal : D.C.card = D.I.card) (hd : d ∣ D.p) :
    Template D d ↔ (maskIn D d).card + (maskOut D d).card ≤ d + 1 := by
  have := excess_ge_one_of_reading D hbal hd
  unfold Template
  omega

/-- **Entries of `P` across a shift by `d`, off the `d`-grid** (template at `d`). -/
theorem reading_entry_fold (hbal : D.C.card = D.I.card) (hd : d ∣ D.p)
    (hT : Template D d) (i b : ℕ) (hi : ¬ d ∣ i) :
    D.P i (b + d) = if d ≤ i then D.P (i - d) b else 0 := by
  obtain ⟨m, hm, hpm, L, u, hL, hs, hrel⟩ := reading_at' D hbal (i + b + d)
  obtain ⟨N, hN⟩ : ∃ N, m = N * d := by
    obtain ⟨c, hc⟩ := dvd_trans hd hpm
    exact ⟨c, by rw [hc, Nat.mul_comm]⟩
  subst hN
  have hF := foldHyp_of_reading D hd hT N L u hL hs
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd D.hp
  have hj : (⟨b, by omega⟩ : Fin (N * d + 1)) ≠ (⟨b + d, by omega⟩ : Fin (N * d + 1)) :=
    fun h => by have := congrArg Fin.val h; simp at this; omega
  have h := proj_shift_offgrid hF (Pi.single (⟨b, by omega⟩ : Fin (N * d + 1)) 1)
    ⟨i, by omega⟩ hi
  rw [shiftMat_single d ⟨b, by omega⟩ ⟨b + d, by omega⟩ rfl, mulVec_single_apply_blk,
    shiftMat_mulVec, ] at h
  have e1 := hrel ⟨i, by omega⟩ ⟨b + d, by omega⟩
  by_cases hid : d ≤ i
  · rw [dif_pos hid, mulVec_single_apply_blk] at h
    rw [if_pos hid]
    have e2 := hrel ⟨i - d, by omega⟩ ⟨b, by omega⟩
    exact e1.trans (h.trans e2.symm)
  · rw [dif_neg hid] at h
    rw [if_neg hid]
    exact e1.trans h

/-- **`prop:private-period`, (3) implies (2).**  A balanced reading with a template at some
`d ∣ d_*` (`d ∣ p`) has period `d_*` at every signed reach on the rows off the `g`-grid, for
every `g ∣ d`. -/
theorem cond2_of_template (hbal : D.C.card = D.I.card) (hd : d ∣ D.p)
    (hT : Template D d) (g dstar : ℕ) (hg : g ∣ d) (hdd : d ∣ dstar) :
    Cond2 D.p g dstar D.P :=
  cond2_of_fold D.hp (Nat.pos_of_dvd_of_pos hd D.hp) hd D.P
    (fun i b hi => reading_entry_fold D hbal hd hT i b hi) g dstar hg hdd

/-- **A template at `d` gives period `d` at every signed reach on all rows off the `d`-grid**
(the last sentence of `prop:private-period`). -/
theorem period_of_template (hbal : D.C.card = D.I.card) (hd : d ∣ D.p)
    (hT : Template D d) (t i : ℤ) (hi : ¬ (d : ℤ) ∣ i) :
    plist D.p D.P t (i + d) = plist D.p D.P t i := by
  have := intExt_period_d D.hp (Nat.pos_of_dvd_of_pos hd D.hp) hd D.P
    (fun i b hi => reading_entry_fold D hbal hd hT i b hi) i (i + t) hi
  simp only [plist]
  rw [show i + (d : ℤ) + t = i + t + d by ring]
  exact this

/-- **The implication (3) ⇒ (2) and the period-`d` clause of `PrivatePeriodCriterion`**, for a
balanced reading. -/
theorem criterion_of_template_clauses (hbal : D.C.card = D.I.card) (g dstar : ℕ)
    (hds : dstar ∣ D.p) :
    ((∃ d, g ∣ d ∧ d ∣ dstar ∧ Template D d) → Cond2 D.p g dstar D.P) ∧
    (∀ d, g ∣ d → d ∣ dstar → Template D d →
      ∀ t i : ℤ, ¬ (d : ℤ) ∣ i → plist D.p D.P t (i + d) = plist D.p D.P t i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hgd, hdd, hT⟩
    exact cond2_of_template D hbal (dvd_trans hdd hds) hT g dstar hgd hdd
  · intro d _ hdd hT t i hi
    exact period_of_template D hbal (dvd_trans hdd hds) hT t i hi

end Fold

end SkewRestorationClock.Compensation
