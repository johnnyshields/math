/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Anchor
import SkewExistenceAyb.FullDiagonal.Period
import SkewExistenceAyb.FullDiagonal.Transfers
import SkewExistenceAyb.Top.Instance

/-!
# The homogeneous averages

`eq:homogeneous-average` of `shields-2026-skew-existence-ayb.tex` on the zero class and the regular
classes: for `q ≠ p` at every position whose third leg exists, and for `q = p` on the zero class at
the positions below `p` and at those with `r ≤ N - p - a`.
-/

namespace SkewExistenceAyb.EquationsLate

open Function Finset SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal

variable {K : Type*} [Field K] [CharZero K] {N p d E H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}
  {v : ℕ}

/-- **`eq:homogeneous-average`, `q = p`, the zero class**, with no hypothesis on the periods of the
lower lists: at a position `a < p`, or with `r ≤ N - p - a`. -/
theorem homogeneous_average_zero (M : Meas N p E H G x y v) (hv : (v : ℤ) ≠ H) {a : ℤ}
    (ha : E ∣ a) (ha0 : 0 ≤ a) {r : ℕ} (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p)
    (hfit : a < p ∨ (r : ℤ) ≤ N - p - a) {j : ℤ} (hj : E ∣ j) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  have T := M.top
  have hp := T.p_pos
  have hfive := M.five
  by_cases hap : a < p
  · refine sum_eq_zero fun w hw => ?_
    rw [mem_range] at hw
    by_cases hx : x w a = 0
    · rw [hx, zero_mul]
    have hEw : E ∣ (w : ℤ) := M.cost (by omega) hx ha (by omega)
    have hsv : E ∣ ((r - w : ℕ) : ℤ) - v := by
      have := hrv.sub hEw
      rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
    have h := M.small hv (u := w) (s := r - w) (by omega) hsv (by omega) hEw ha ha0 hap hj
    linear_combination -h
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun c => M.not_dvd_grade hrv (by
    rw [c]; exact dvd_zero E)
  exact M.zero_hom hv ha (le_of_not_gt hap) (τ := N - p - a) rfl (by omega) hp T.d_dvd
    (dvd_refl p) hrp (Or.inl (by omega))
    (fun s _ _ w _ _ t _ => by
      have := cyc_add_mul y p (s - w) t 1
      rwa [one_mul] at this) le_rfl hrv hj

/-- **`eq:homogeneous-average`, `q ≠ p`.**  Let `x^w_a` and `x^w_k` be on the grid `E` below `p`,
and `x^w` regular.  Then the average vanishes at every position `0 ≤ j < p` of the zero class
(`v ≠ H`) or of a regular class whose third leg `k = N + H - r - a - j` exists.

The hypotheses on `E` are those produced by the measured divisor: `hgrid` is the definition of the
counted exponents, `trans` the transfers at modulus `E`. -/
theorem homogeneous_average_later (T : TopData N p E H q G x y) (hqp : q ≠ p)
    (hgrid : ∀ (w : ℕ) (i : ℤ), 0 < w → (w : ℤ) < p → x w i ≠ 0 → E ∣ i ∧ E ∣ (w : ℤ))
    (trans : ∀ s : ℕ, 0 < s → (s : ℤ) < p → YRegular N p E H y s ∧ YSingular N p E H q y s)
    (hv0 : 0 < v) (hvE : (v : ℤ) < E) {a : ℤ} (ha : E ∣ a) (ha0 : 0 ≤ a) {r : ℕ}
    (hrv : E ∣ (r : ℤ) - v) (hrp : (r : ℤ) < p) {j : ℤ} (hj0 : 0 ≤ j) (hjp : j < p)
    (hk : 0 ≤ N + H - r - a - j) (hkN : N + H - r - a - j ≤ N) (haN : a ≤ N)
    (hcl : (E ∣ j ∧ (v : ℤ) ≠ H) ∨ (¬E ∣ j ∧ ¬E ∣ H - v - j)) :
    ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := T.five
  have h2p := T.two_mul_le hqp
  have hEp : E ∣ p := T.d_dvd
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun c => by
    rw [c, Nat.cast_zero, zero_sub, dvd_neg] at hrv
    have := Int.le_of_dvd (by omega) hrv
    omega
  have hEr : ¬E ∣ (r : ℤ) := fun c => by
    have h1 := c.sub hrv
    rw [sub_sub_cancel] at h1
    have := Int.le_of_dvd (by omega) h1
    omega
  have hvH : (v : ℤ) ≠ H → ∀ s : ℤ, E ∣ s - v → ¬E ∣ s - H := by
    intro h s hs c
    have h1 : E ∣ (v : ℤ) - H := by
      have := c.sub hs
      rwa [sub_sub_sub_cancel_left] at this
    exact h (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by omega, by omega⟩)))
  set k : ℤ := N + H - r - a - j with hkdef
  have hEk : ¬E ∣ k := by
    intro c
    have h1 : E ∣ H - v - j := by
      have := ((c.add ha).sub hEN).add hrv
      rwa [show k + a - N + ((r : ℤ) - v) = H - v - j by omega] at this
    rcases hcl with ⟨hj, hv⟩ | ⟨-, h2⟩
    · have h3 := h1.add hj
      rw [sub_add_cancel] at h3
      exact hv (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
        (show E ∣ (v : ℤ) - H by
          have := h3.neg_right
          rwa [neg_sub] at this) (abs_lt.2 ⟨by omega, by omega⟩)))
    · exact h2 h1
  have h := T.full_sum r hrp.le a j k ha0 haN hj0 (by omega) hk hkN (by omega)
  have h2 : ∀ w ∈ range (r + 1), x w j = 0 := fun w hw => by
    rw [mem_range] at hw
    by_contra c
    have := (T.x_supp w j c).1
    omega
  have h3 : ∀ w ∈ range (r + 1), x w k = 0 := fun w hw => by
    rw [mem_range] at hw
    by_contra c
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · exact hEk (hEp.trans (T.x_zero k c))
    · exact hEk (hgrid w k hw0 (by omega) c).1
  have h4 : x r a = 0 := by
    by_contra c
    exact hEr (hgrid r a hr0 hrp c).2
  rw [sum_congr rfl fun w hw => by
    rw [h2 w hw, h3 w hw, zero_mul, zero_mul, add_zero, add_zero], sum_range_succ,
    h4, zero_mul, add_zero] at h
  refine (sum_congr rfl fun w hw => ?_).trans h
  rw [mem_range] at hw
  by_cases hxw : x w a = 0
  · rw [hxw, zero_mul, zero_mul]
  have hEw : E ∣ (w : ℤ) := by
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · exact dvd_zero E
    exact (hgrid w a hw0 (by omega) hxw).2
  have hsv : (((r - w : ℕ)) : ℤ) = r - w := by omega
  have c1 : cyc y p (r - w) j = y (r - w) j := by rw [cyc, Int.emod_eq_of_lt hj0 hjp]
  have c2 : cyc y p (r - w) (j + a + w) = y (r - w) (j + a + w) := by
    have hs0 : 0 < r - w := by omega
    have hsp : ((r - w : ℕ) : ℤ) < p := by omega
    have hm : ¬E ∣ ((r - w : ℕ) : ℤ) - H ∨
        (¬E ∣ j + a + w ∧ ¬E ∣ H - ((r - w : ℕ) : ℤ) - (j + a + w)) := by
      rcases hcl with ⟨-, hv⟩ | ⟨h5, h6⟩
      · refine Or.inl (hvH hv _ ?_)
        have := hrv.sub hEw
        rwa [show (r : ℤ) - v - w = ((r - w : ℕ) : ℤ) - v by omega] at this
      refine Or.inr ⟨fun c => h5 ?_, fun c => h6 ?_⟩
      · have := (c.sub ha).sub hEw
        rwa [show j + a + (w : ℤ) - a - w = j by ring] at this
      · have := (c.add ha).add hrv
        rwa [show H - ((r - w : ℕ) : ℤ) - (j + a + w) + a + ((r : ℤ) - v) = H - v - j by
          omega] at this
    exact (FullDiagonal.read_mod T hqp (trans _ hs0 hsp).1 (trans _ hs0 hsp).2 hm (by omega)
      (by omega)).symm
  rw [c1, c2]

/-- **`eq:homogeneous-average` at a later first site** (`q ≠ p`), with the measured divisor
produced: `E` is the gcd of `p` and the exponents of the carrier pairs below `p`. -/
theorem homogeneous_average_q_ne_p (T : TopLists N p d H q G x y) (hqp : q ≠ p) :
    ∃ E : ℤ, 0 < E ∧ AddSubgroup.closure (insert p (countedExponents x N p q))
        = AddSubgroup.zmultiples E ∧ d ∣ E ∧ E ∣ p ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ a : ℤ, E ∣ a → 0 ≤ a → a ≤ N → ∀ r : ℕ,
        E ∣ (r : ℤ) - v → (r : ℤ) < p → ∀ j : ℤ, 0 ≤ j → j < p →
        0 ≤ N + H - r - a - j → N + H - r - a - j ≤ N →
        ((E ∣ j ∧ (v : ℤ) ≠ H) ∨ (¬E ∣ j ∧ ¬E ∣ H - v - j)) →
        ∑ w ∈ range r, x w a * (cyc y p (r - w) j - cyc y p (r - w) (j + a + w)) = 0 := by
  obtain ⟨E, hE0, hE, hdE, hEp, -⟩ := T.measured_step (fun h => hqp h.1)
  refine ⟨E, hE0, hE, hdE, hEp, fun v hv0 hvE a ha ha0 haN r hrv hrp j hj0 hjp hk hkN hcl => ?_⟩
  have hp := T.p_pos
  have hHd := T.H_lt
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hEN : E ∣ N := hEp.trans T.p_dvd_N
  have TE : TopData N p E H q G x y :=
    { T.toTopData with
      d_pos := hE0
      d_dvd := hEp
      H_lt := by omega
      G_periodic := fun i => by
        obtain ⟨c, hc⟩ := hdE
        have := Periodic.int_mul T.G_periodic c i
        simp only [Int.cast_id] at this
        rwa [show i + E = i + c * d by rw [hc]; ring] }
  have hmem : ∀ e ∈ countedExponents x N p q, E ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
  have hcount : ∀ (u : ℕ) (b : ℤ), 0 < u → (u : ℤ) < p → x u b ≠ 0 →
      N - b ∈ countedExponents x N p q ∧ b + u ∈ countedExponents x N p q := fun u b h1 h2 h3 =>
    ⟨⟨u, b, h1, h2, h3, fun h => absurd h hqp, Or.inl rfl⟩,
      ⟨u, b, h1, h2, h3, fun h => absurd h hqp, Or.inr rfl⟩⟩
  have hgrid : ∀ (u : ℕ) (b : ℤ), 0 < u → (u : ℤ) < p → x u b ≠ 0 → E ∣ b ∧ E ∣ (u : ℤ) := by
    intro u b h1 h2 h3
    have c := hcount u b h1 h2 h3
    have hb : E ∣ b := by
      have := hEN.sub (hmem _ c.1)
      rwa [sub_sub_cancel] at this
    refine ⟨hb, ?_⟩
    have := (hmem _ c.2).sub hb
    rwa [add_sub_cancel_left] at this
  have trans := transfers_of_grid TE hqp fun u h1 h2 b hb => Or.inl (hgrid u b h1 h2 hb)
  exact homogeneous_average_later TE hqp hgrid trans hv0 hvE ha ha0 hrv hrp hj0 hjp hk hkN haN hcl

/-- The hypotheses of `homogeneous_average_q_ne_p` are satisfiable. -/
example := homogeneous_average_q_ne_p Top.topLists_instance (by norm_num)

end SkewExistenceAyb.EquationsLate
