/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A varying binary seat determines every stride bias

This is the finite-path algebra of `rs:cap-log-gradients`. A stride of length `t` is
represented by two genuine indices of `Fin M` with difference `t`. The isolated-seat
edge equations are inputs; the argument does not establish any physical projection.
-/

namespace SkewRestorationBash

/-- An edge of each feasible stride contains any given adjacent step of the finite path. -/
theorem fin_stride_contains_adjacent {M : ℕ} {a b : Fin M}
    (hab : (b : ℕ) = (a : ℕ) + 1) {t : ℕ} (ht : 0 < t) (htM : t < M) :
    ∃ x y : Fin M, x ≤ a ∧ b ≤ y ∧ (y : ℕ) - (x : ℕ) = t := by
  let j := min (a : ℕ) (M - 1 - t)
  have hj := Nat.min_le_left (a : ℕ) (M - 1 - t)
  have hk := Nat.min_le_right (a : ℕ) (M - 1 - t)
  change j ≤ (a : ℕ) at hj
  change j ≤ M - 1 - t at hk
  have hjM : j < M := hj.trans_lt a.isLt
  have hjtM : j + t < M := by omega
  have hb : (b : ℕ) ≤ j + t := by
    have hbound := b.isLt
    by_cases h : (a : ℕ) ≤ M - 1 - t
    · have he : j = (a : ℕ) := min_eq_left h
      omega
    · have he : j = M - 1 - t := min_eq_right (by omega)
      omega
  exact ⟨⟨j, hjM⟩, ⟨j + t, hjtM⟩, hj, hb, by change j + t - j = t; omega⟩

/-- Variation on a finite path is witnessed by an actual adjacent pair. -/
theorem exists_fin_adjacent_ne {M : ℕ} {α : Type*} [PartialOrder α] (u : Fin M → α)
    (hvar : ∃ a b, u a ≠ u b) :
    ∃ a b : Fin M, (b : ℕ) = (a : ℕ) + 1 ∧ u a ≠ u b := by
  classical
  obtain ⟨a, b, hne⟩ := hvar
  cases M with
  | zero => exact Fin.elim0 a
  | succ n =>
    by_contra h
    have heq (i : Fin n) : u i.castSucc = u i.succ := by
      by_contra hi
      exact h ⟨i.castSucc, i.succ, rfl, hi⟩
    have hm : Monotone u := Fin.monotone_iff_le_succ.mpr (fun i => (heq i).le)
    have ha : Antitone u := Fin.antitone_iff_succ_le.mpr (fun i => (heq i).symm.le)
    rcases le_total a b with hab | hba
    · exact hne (le_antisymm (hm hab) (ha hab))
    · exact hne (le_antisymm (ha hba) (hm hba))

/-- Every feasible stride sees a change on a nonconstant monotone or antitone path. -/
theorem exists_fin_stride_ne {M : ℕ} {α : Type*} [PartialOrder α] (u : Fin M → α)
    (hdir : Monotone u ∨ Antitone u) (hvar : ∃ a b, u a ≠ u b)
    {t : ℕ} (ht : 0 < t) (htM : t < M) :
    ∃ x y : Fin M, (y : ℕ) - (x : ℕ) = t ∧ u x ≠ u y := by
  obtain ⟨a, b, hab, hne⟩ := exists_fin_adjacent_ne u hvar
  have hab' : a ≤ b := Fin.le_def.mpr (by omega)
  obtain ⟨x, y, hx, hy, hlen⟩ := fin_stride_contains_adjacent hab ht htM
  refine ⟨x, y, hlen, ?_⟩
  rcases hdir with hm | ha
  · exact ne_of_lt ((hm hx).trans_lt ((lt_of_le_of_ne (hm hab') hne).trans_le (hm hy)))
  · exact ne_of_gt ((ha hy).trans_lt ((lt_of_le_of_ne (ha hab') hne.symm).trans_le (ha hx)))

/-- The two literal complementary bits give the isolated-seat strain, with the sign
of the bias as in `rs:cap-log-gradients`. The source value and projected edge are inputs. -/
theorem binary_strain_of_complementary_edge {R : Type*} [CommRing R] (a b c : R)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hedge : 1 = b * a + (1 - b) * (1 - a) - c * (b - a)) :
    (b - a) ^ 2 = -c * (b - a) := by
  have hproduct : b * a + (1 - b) * (1 - a) = 1 - (b - a) ^ 2 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, pow_two]
  rw [hproduct] at hedge
  linear_combination hedge

private theorem binary_strain_cases {R : Type*} [Ring R] (a b c : R)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : (b - a) ^ 2 = -c * (b - a)) :
    a = b ∨ (a = 0 ∧ b = 1 ∧ c = -1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) := by
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact Or.inl (ha.trans hb.symm)
  · have hc : (1 : R) = -c := by simpa [ha, hb] using h
    exact Or.inr (Or.inl ⟨ha, hb, by simpa using congrArg (fun x : R => -x) hc.symm⟩)
  · have hc : (1 : R) = c := by simpa [ha, hb, pow_two] using h
    exact Or.inr (Or.inr ⟨ha, hb, hc.symm⟩)
  · exact Or.inl (ha.trans hb.symm)

/-- An isolated varying binary seat forces one sign on all true edges and fixes the same
bias at every actual stride. In particular the only edge for `M = 2` is not supplemented
by any hypothetical preceding or following edge (`rs:cap-log-gradients`). -/
theorem binary_stride_bias_of_variation {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : ℕ} (u : Fin M → R) (c : ℕ → R) (hbit : ∀ i, u i = 0 ∨ u i = 1)
    (hvar : ∃ a b, u a ≠ u b)
    (hstrain : ∀ a b, a < b → (u b - u a) ^ 2 = -c ((b : ℕ) - (a : ℕ)) * (u b - u a)) :
    ((c 1 = -1 ∧ Monotone u) ∨ (c 1 = 1 ∧ Antitone u)) ∧
      (∀ t, 0 < t → t < M → c t = c 1 ∧
        ∃ x y : Fin M, (y : ℕ) - (x : ℕ) = t ∧ u x ≠ u y) ∧
      (∀ a b, a < b → u b - u a = 0 ∨ u b - u a = -c 1) := by
  cases M with
  | zero =>
    obtain ⟨a, _, _⟩ := hvar
    exact Fin.elim0 a
  | succ n =>
    obtain ⟨a, b, hab, hne⟩ := exists_fin_adjacent_ne u hvar
    have hlt : a < b := Fin.lt_def.mpr (by omega)
    have hlen : (b : ℕ) - (a : ℕ) = 1 := by omega
    have hfirst := binary_strain_cases (u a) (u b) (c 1) (hbit a) (hbit b)
      (by simpa only [hlen] using hstrain a b hlt)
    have hunit : c 1 = -1 ∨ c 1 = 1 := by
      rcases hfirst with heq | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact (hne heq).elim
      · exact Or.inl h
      · exact Or.inr h
    have hsign : (1 : R) ≠ -1 :=
      ne_of_gt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one)
    have hadj (i : Fin n) :
        u i.castSucc = u i.succ ∨
          (u i.castSucc = 0 ∧ u i.succ = 1 ∧ c 1 = -1) ∨
          (u i.castSucc = 1 ∧ u i.succ = 0 ∧ c 1 = 1) := by
      have hlen' : ((i.succ : Fin (n + 1)) : ℕ) - (i.castSucc : ℕ) = 1 := by
        change (i : ℕ) + 1 - (i : ℕ) = 1
        omega
      exact binary_strain_cases (u i.castSucc) (u i.succ) (c 1) (hbit _) (hbit _)
        (by simpa only [hlen'] using hstrain i.castSucc i.succ i.castSucc_lt_succ)
    have hdir : (c 1 = -1 ∧ Monotone u) ∨ (c 1 = 1 ∧ Antitone u) := by
      rcases hunit with h | h
      · refine Or.inl ⟨h, Fin.monotone_iff_le_succ.mpr fun i => ?_⟩
        rcases hadj i with heq | ⟨h₀, h₁, _⟩ | ⟨_, _, hc⟩
        · exact heq.le
        · rw [h₀, h₁]; exact zero_le_one
        · exact (hsign (hc.symm.trans h)).elim
      · refine Or.inr ⟨h, Fin.antitone_iff_succ_le.mpr fun i => ?_⟩
        rcases hadj i with heq | ⟨_, _, hc⟩ | ⟨h₁, h₀, _⟩
        · exact heq.symm.le
        · exact (hsign (h.symm.trans hc)).elim
        · rw [h₀, h₁]; exact zero_le_one
    have hbias (t : ℕ) (ht : 0 < t) (htM : t < n + 1) : c t = c 1 ∧
        ∃ x y : Fin (n + 1), (y : ℕ) - (x : ℕ) = t ∧ u x ≠ u y := by
      obtain ⟨x, y, hdist, hdiff⟩ :=
        exists_fin_stride_ne u (hdir.imp And.right And.right) hvar ht htM
      have hxy : x < y := Fin.lt_def.mpr (by omega)
      refine ⟨?_, x, y, hdist, hdiff⟩
      have h := binary_strain_cases (u x) (u y) (c t) (hbit x) (hbit y)
        (by simpa only [hdist] using hstrain x y hxy)
      rcases h with heq | ⟨hx, hy, hc⟩ | ⟨hx, hy, hc⟩
      · exact (hdiff heq).elim
      · rcases hdir with ⟨hc₁, _⟩ | ⟨_, ha⟩
        · exact hc.trans hc₁.symm
        · have hbad := ha hxy.le
          rw [hx, hy] at hbad
          exact (not_le_of_gt zero_lt_one hbad).elim
      · rcases hdir with ⟨_, hm⟩ | ⟨hc₁, _⟩
        · have hbad := hm hxy.le
          rw [hx, hy] at hbad
          exact (not_le_of_gt zero_lt_one hbad).elim
        · exact hc.trans hc₁.symm
    refine ⟨hdir, hbias, ?_⟩
    intro x y hxy
    have hval : (x : ℕ) < (y : ℕ) := Fin.lt_def.mp hxy
    have hyM := y.isLt
    have hct := (hbias ((y : ℕ) - (x : ℕ)) (by omega) (by omega)).1
    have h := binary_strain_cases (u x) (u y) _ (hbit x) (hbit y) (hstrain x y hxy)
    rw [hct] at h
    rcases h with heq | ⟨hx, hy, hc⟩ | ⟨hx, hy, hc⟩
    · exact Or.inl (sub_eq_zero.mpr heq.symm)
    · exact Or.inr (by simp [hx, hy, hc])
    · exact Or.inr (by simp [hx, hy, hc])

end SkewRestorationBash
