/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2RotatedSolve.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2UnionWalk

/-!
# The rotated, rise-suppressed weak solve

`prop:private-period`: "Rotate the union to start at `r`, suppress the input at every permanent
rise and restore the unit input just at zero.  This weak solve has input `f_r` and a normalized
projection `Q_r`."

For the union walk `walkW d A B` and a permanent rise `r`, the finite section of the rotated,
rise-suppressed system on the positions `k < N` selects the columns
`{k : (r + k) % d ∈ A, r + k is not a permanent rise}` and the rows `{k : (r + k) % d ∉ B}`; the
position `0` belongs to neither, being the unit input restored at zero.  When the rises in
`[r, r + N)` number `W(r + N) - W r` the two selections have the same size and satisfy the
prefix-counting condition, so `exists_padded_of_counts` gives a padded inverse of the Jordan
transfer matrix on them.

* `qCols`, `qRows`: the selected columns and rows;
* `exists_Qr_inverse`: the padded inverse exists when the rise count is balanced;
* `exists_Qr_inverse_period`: the balance holds for `N` a multiple of `d`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix Finset
open Classical

section Rotated

variable (d : ℕ) (A B : Finset ℕ) {r : ℕ}

/-- A permanent rise of the union walk is an occupied position of both masks. -/
theorem isRise_walkW_mem {k : ℕ} (h : IsRise (walkW d A B) k) : k % d ∈ A ∧ k % d ∈ B := by
  have h1 := IsRise.step_one (walkW_step_le d A B) h
  rw [walkW_succ] at h1
  unfold stepW at h1
  by_cases ha : k % d ∈ A <;> by_cases hb : k % d ∈ B <;> simp [ha, hb] at h1 ⊢

/-- Occupied positions of a mask in the window `[r, r + n)`. -/
noncomputable def cntA (r n : ℕ) : ℕ := ((range n).filter fun k => (r + k) % d ∈ A).card

/-- Permanent rises in the window `[r, r + n)`. -/
noncomputable def rcnt (r n : ℕ) : ℕ := ((range n).filter fun k => IsRise (walkW d A B) (r + k)).card

theorem walkW_rot (r n : ℕ) :
    walkW d A B (r + n) - walkW d A B r = (cntA d A r n : ℤ) + cntA d B r n - n := by
  induction n with
  | zero => simp [cntA]
  | succ n ih =>
    rw [← add_assoc, walkW_succ, show walkW d A B (r + n) + stepW d A B (r + n) - walkW d A B r
      = (walkW d A B (r + n) - walkW d A B r) + stepW d A B (r + n) by ring, ih]
    unfold cntA stepW
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases h1 : (r + n) % d ∈ A <;> by_cases h2 : (r + n) % d ∈ B <;>
      simp [h1, h2] <;> ring

theorem card_fin_filter {m : ℕ} (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (hn : n ≤ m + 1) :
    (Finset.univ.filter fun k : Fin (m + 1) => (k : ℕ) < n ∧ P k).card
      = ((range n).filter P).card := by
  refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  · intro a _ b _ h
    exact Fin.ext h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩

theorem card_filter_le {m N x : ℕ} (hN : N ≤ m + 1) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun k : Fin (m + 1) => (k : ℕ) < N ∧ P k).filter
      fun k : Fin (m + 1) => (k : ℕ) ≤ x).card = ((range (min N (x + 1))).filter P).card := by
  rw [Finset.filter_filter, ← card_fin_filter (m := m) P (min N (x + 1)) (by omega)]
  congr 1
  apply Finset.filter_congr
  intro k _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨lt_min h1 (by omega), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨lt_of_lt_of_le h1 (min_le_left _ _), h2⟩, by
      have := lt_of_lt_of_le h1 (min_le_right _ _); omega⟩

/-- The selected columns of the rotated, rise-suppressed section on positions `< N`. -/
noncomputable def qCols (m r N : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k => (k : ℕ) < N ∧
    ((r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k))

/-- The prohibited rows of the rotated section on positions `< N`. -/
noncomputable def qRows (m r N : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k => (k : ℕ) < N ∧ (r + k) % d ∉ B

theorem card_cols (hr : IsRise (walkW d A B) r) (n : ℕ) :
    (((range n).filter fun k => (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k)).card : ℤ)
      = cntA d A r n - rcnt d A B r n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (range n).filter fun k => (r + k) % d ∈ A) (fun k => IsRise (walkW d A B) (r + k))
  rw [Finset.filter_filter, Finset.filter_filter] at h
  have h2 : ((range n).filter fun k => (r + k) % d ∈ A ∧ IsRise (walkW d A B) (r + k))
      = (range n).filter fun k => IsRise (walkW d A B) (r + k) := by
    apply Finset.filter_congr
    intro k _
    exact ⟨fun h => h.2, fun h => ⟨(isRise_walkW_mem d A B h).1, h⟩⟩
  rw [h2] at h
  unfold cntA rcnt
  omega

theorem card_rows (n : ℕ) :
    (((range n).filter fun k => (r + k) % d ∉ B).card : ℤ) = n - cntA d B r n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := range n) (fun k => (r + k) % d ∈ B)
  simp only [Finset.card_range] at h
  unfold cntA
  omega

/-- The permanent rises in a window are at most the height gained over it. -/
theorem rcnt_le (hd : 0 < d) (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (hr : IsRise (walkW d A B) r) (n : ℕ) (hn : 1 ≤ n) :
    (rcnt d A B r n : ℤ) ≤ walkW d A B (r + n) - walkW d A B r := by
  have hstep := walkW_step_le d A B
  have hpos' : ∀ n, 1 ≤ n → 1 ≤ (fun n => walkW d A B (r + n) - walkW d A B r) n := by
    intro n hn
    have := hr (r + n) (by omega)
    simp only
    omega
  have h := rises_card_le (fun n => walkW d A B (r + n) - walkW d A B r) hpos' n
  have hsub : (range n).filter (fun k => IsRise (walkW d A B) (r + k)) ⊆
      (range n).filter fun k =>
        (fun n => walkW d A B (r + n) - walkW d A B r) (k + 1)
          = (fun n => walkW d A B (r + n) - walkW d A B r) k + 1 ∧
        ∀ j, k + 1 ≤ j → (fun n => walkW d A B (r + n) - walkW d A B r) (k + 1)
          ≤ (fun n => walkW d A B (r + n) - walkW d A B r) j := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨hk.1, ?_, ?_⟩
    · have := IsRise.step_one hstep hk.2
      beta_reduce
      rw [← add_assoc]
      omega
    · intro j hj
      have := IsRise.stays hstep hk.2 (j := r + j) (by omega)
      beta_reduce
      rw [← add_assoc]
      omega
  have h2 := (Finset.card_le_card hsub).trans h
  have h3 : 0 ≤ walkW d A B (r + n) - walkW d A B r := by
    have := hpos' n hn
    simp only at this
    omega
  have h4 := Int.toNat_of_nonneg h3
  unfold rcnt
  omega

variable {m : ℕ}

/-- The finite rotated, rise-suppressed section has a padded inverse of the Jordan transfer matrix
on its selected columns and prohibited rows, provided the rise count over `[r, r + N)` is the
height gained, which holds at every multiple of the period. -/
theorem exists_Qr_inverse (hd : 0 < d) (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (hr : IsRise (walkW d A B) r) {N : ℕ} (hN : 1 ≤ N) (hNm : N ≤ m + 1)
    (hbal : (rcnt d A B r N : ℤ) = walkW d A B (r + N) - walkW d A B r) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      IsPaddedInverse (mulMat m jtSeries) L (qCols d A B m r N) (qRows d B m r N) := by
  have hrot := walkW_rot d A B r
  have hcols : ∀ n, n ≤ m + 1 → (n = N ∨ 1 ≤ n) →
      (((univ.filter fun k : Fin (m + 1) => (k : ℕ) < n ∧
        ((r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k))).card : ℕ) : ℤ)
        = cntA d A r n - rcnt d A B r n := by
    intro n hn _
    rw [card_fin_filter (m := m) (fun k => (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k)) n hn]
    exact card_cols d A B hr n
  have hrows : ∀ n, n ≤ m + 1 →
      (((univ.filter fun k : Fin (m + 1) => (k : ℕ) < n ∧ (r + k) % d ∉ B).card : ℕ) : ℤ)
        = n - cntA d B r n := by
    intro n hn
    rw [card_fin_filter (m := m) (fun k => (r + k) % d ∉ B) n hn]
    exact card_rows d B n
  refine exists_padded_of_counts _ _ ?_ ?_
  · have h1 := hcols N hNm (Or.inl rfl)
    have h2 := hrows N hNm
    have h3 := hrot N
    unfold qCols qRows
    omega
  · intro x
    unfold qCols qRows
    rw [card_filter_le (m := m) (x := x) hNm (fun k => (r + k) % d ∉ B),
      card_filter_le (m := m) (x := x) hNm
        (fun k => (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k))]
    have hn1 : 1 ≤ min N (x + 1) := by omega
    have hn2 : min N (x + 1) ≤ m + 1 := by omega
    have h1 := card_cols d A B hr (min N (x + 1))
    have h2 := card_rows d B (r := r) (min N (x + 1))
    have h3 := hrot (min N (x + 1))
    have h4 := rcnt_le d A B hd hfirst hr (min N (x + 1)) hn1
    omega

/-- Over `q` periods the window `[r, r + q d)` holds exactly `q (W d)` permanent rises. -/
theorem rcnt_period (hd : 0 < d) (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s) (r q : ℕ) :
    rcnt d A B r (q * d) = q * (walkW d A B d).toNat := by
  have hpos := walkW_pos_of_first d A B hd hfirst
  induction q with
  | zero => simp [rcnt]
  | succ q ih =>
    have hw := rises_window_count (walkW_step_le d A B) (walkW_add_period d A B hd)
      (walkW_zero d A B) hpos hd (r + q * d)
    unfold rcnt at ih ⊢
    rw [add_mul, one_mul, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih]
    have : ∑ x ∈ range d, (if IsRise (walkW d A B) (r + (q * d + x)) then 1 else 0)
        = (walkW d A B d).toNat := by
      rw [← hw, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_assoc]
    rw [this]
    ring

theorem exists_Qr_inverse_period (hd : 0 < d)
    (hfirst : ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d A B s)
    (hr : IsRise (walkW d A B) r) {q : ℕ} (hq : 1 ≤ q) (hqm : q * d ≤ m + 1) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      IsPaddedInverse (mulMat m jtSeries) L (qCols d A B m r (q * d))
        (qRows d B m r (q * d)) := by
  refine exists_Qr_inverse d A B hd hfirst hr (by nlinarith) hqm ?_
  have hpos := walkW_pos_of_first d A B hd hfirst
  have h1 := walk_add_mul (walkW_add_period d A B hd) r q
  have h2 := rcnt_period d A B hd hfirst r q
  have h3 := hpos d hd
  rw [h1, h2]
  have := Int.toNat_of_nonneg (show 0 ≤ walkW d A B d by omega)
  push_cast
  rw [this]
  ring

end Rotated

end SkewRestorationClock.Compensation
