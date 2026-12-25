/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Anchor

/-!
# The full period of the opposite lists

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:all-earlier`: outside the case of the
empty principal square, with `E` the gcd of `p` and the exponents of the counted carrier pairs
below `p`, every `y^v`, `0 < v < E`, has period `E` on its whole fitted range, off `E ℤ` when
`v = H`.

* `full_period_anchor`: `q = p`.
* `full_period_of_not_caseA`: every `q`.
-/

namespace SkewExistenceAyb.FullDiagonal

open Function Finset SkewExistenceAyb.Top

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

namespace Meas

variable {E : ℤ} {v : ℕ} (M : Meas N p E H G x y v)
include M

/-- `y^v`, `0 < v < E`, is read modulo `p` at every fitted position, off `E ℤ` when `v = H`. -/
theorem read_all {i : ℤ} (hi0 : 0 ≤ i) (hiH : i ≤ N + H - v) (hi : (v : ℤ) = H → ¬E ∣ i) :
    y v i = cyc y p v i := by
  have T := M.top
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := M.five
  have h2E := M.two_mul
  have hv0 := M.v_pos
  have hvE := M.v_lt
  by_cases hiN : N < i
  · have h1 : y v i = 0 := by
      by_contra h
      have := (T.y_supp _ _ h).2.2.1
      omega
    have h3 : i % p = i - N := by
      obtain ⟨c, hc⟩ := T.p_dvd_N
      rw [show i = (i - N) + p * c by omega, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [h1, cyc, h3]
    by_contra h
    have := (T.y_supp _ _ (Ne.symm h)).2.1
    omega
  have tr := M.transfers v hv0 (by omega)
  refine TopData.y_emod (N := N) (H := H) (y := y) (v := v) hp
    (fun j => (v : ℤ) = H → ¬E ∣ j) (fun j c => ?_) (fun j hj h0 h1 h2 => ?_) hi hi0 (by omega) hiH
  · rw [dvd_add_left (T.d_dvd.mul_left c)]
  by_cases hv : (v : ℤ) = H
  · have h3 := hj hv
    refine tr.2.2.1 j h3 (fun c => h3 ?_) h0 h1 h2
    rwa [hv, sub_self, zero_sub, dvd_neg] at c
  have hvv : E ∣ (v : ℤ) - v := by
    rw [sub_self]
    exact dvd_zero E
  have hstrip : ∀ k, ¬Strip N p E H p v k := fun k ⟨_, m, hm, hm0, hmv, _⟩ => by
    have := Int.le_of_dvd hm0 hm
    omega
  exact tr.2.2.2.1 (M.not_dvd_sub hv hvv) j h0 h1 h2 (hstrip _) (hstrip _)

/-- **Both periods of a counted pair** on every class which the statement prescribes. -/
theorem pair_both {a : ℤ} {u : ℕ} (hu0 : 0 < u) (hup : (u : ℤ) < p) (hx : x u a ≠ 0)
    (ha : E ∣ a) (haN : a ≠ N - p) (haq : a + u ≠ p) {t : ℤ} (ht : (v : ℤ) = H → ¬E ∣ t) :
    cyc y p v (t + (a + u)) = cyc y p v t := by
  have T := M.top
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHE := T.H_lt
  have hfive := M.five
  have h2E := M.two_mul
  have hv0 := M.v_pos
  have hvE := M.v_lt
  have hEp : E ∣ p := T.d_dvd
  have hEu : E ∣ (u : ℤ) := M.cost hup hx ha haN
  by_cases hc : E ∣ H - v - t
  swap
  · exact M.counted_period hu0 hup hx ha haN haq hc (j := t) (by
      rw [sub_self]
      exact dvd_zero E)
  have hv : (v : ℤ) ≠ H := fun e => ht e (by
    rwa [e, sub_self, zero_sub, dvd_neg] at hc)
  -- the class of `H - v` is the reflection of the zero class
  have odd : ∀ s, cyc y p v (H - v - s) = -cyc y p v s := fun s => by
    have h1 := Int.emod_nonneg s hp.ne'
    have h2 := Int.emod_lt_of_pos s hp
    have h3 := M.read_all (i := N + H - v - s % p) (by omega) (by omega) (fun e => absurd e hv)
    rw [T.y_odd] at h3
    change y v ((H - v - s) % p) = -y v (s % p)
    rw [h3]
    refine cyc_congr y v ?_
    have h4 : p ∣ s - s % p := by
      rw [Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    have := (T.p_dvd_N.neg_right).sub h4
    rwa [show -N - (s - s % p) = H - v - s - (N + H - v - s % p) by ring] at this
  set s : ℤ := H - v - t - (a + u) with hs
  have hs1 : ¬E ∣ H - v - s := fun e => by
    have h1 : E ∣ t := by
      have := e.sub (ha.add hEu)
      rwa [show H - (v : ℤ) - s - (a + u) = t by rw [hs]; ring] at this
    have h2 : E ∣ H - v := by
      have := hc.add h1
      rwa [sub_add_cancel] at this
    have := M.v_pos
    have := M.v_lt
    exact hv (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have h := M.counted_period hu0 hup hx ha haN haq hs1 (j := s) (by
    rw [sub_self]
    exact dvd_zero E)
  rw [show s + (a + u) = H - v - t by rw [hs]; ring,
    show s = H - v - (t + (a + u)) by rw [hs]; ring, odd, odd, neg_inj] at h
  exact h.symm

end Meas

/-- **The full period, `q = p`.**  Outside the case of the empty principal square, let `E` be the
gcd of `p` and the counted exponents.  Then `d ∣ E ∣ p`, `2 E ≤ q`, and every `y^v`, `0 < v < E`,
has period `E` at all fitted positions, off `E ℤ` when `v = H`. -/
theorem full_period_anchor (T : TopLists N p d H q G x y) (hqp : q = p)
    (hA : ¬CaseA x N p q) :
    ∃ E : ℤ, 0 < E ∧ AddSubgroup.closure (insert p (countedExponents x N p q))
        = AddSubgroup.zmultiples E ∧ d ∣ E ∧ E ∣ p ∧ 2 * E ≤ q ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i + E ≤ N →
        i + E ≤ N + H - v → y v (i + E) = y v i := by
  obtain ⟨E, hE0, hE, hdE, hEp, h2E⟩ := T.measured_step hA
  refine ⟨E, hE0, hE, hdE, hEp, h2E, fun v hv0 hvE i hi hi0 hiN hiH => ?_⟩
  have hp := T.p_pos
  have hH0 := T.H_nonneg
  have hHd := T.H_lt
  have hdE' : d ≤ E := Int.le_of_dvd hE0 hdE
  have hlt : E < p := by omega
  have hmem : ∀ e ∈ countedExponents x N p q, E ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
  obtain ⟨TE, all⟩ := T.measured_transfers hqp hE0 hdE hEp hlt hmem
  have hdp : d < p := by omega
  have hvan : ∀ u : ℕ, 0 < u → (u : ℤ) ≤ H → ∀ i, x u i = 0 := fun u h0 h =>
    (T.low_grades hqp hdp u h0 (by omega)).2.2.2.2
  subst q
  have M : Meas N p E H G x y v :=
    { top := TE
      lt := hlt
      transfers := all
      vanish := hvan
      v_pos := hv0
      v_lt := hvE }
  -- the periods of `y^v` on the prescribed classes form a subgroup
  set C : ℤ → Prop := fun t => (v : ℤ) = H → ¬E ∣ t with hC
  have hstab : ∀ t s, E ∣ s → C t → C (t + s) := fun t s hs ht h c =>
    ht h (by
      have := c.sub hs
      rwa [add_sub_cancel_right] at this)
  let S : AddSubgroup ℤ :=
    { carrier := {s | E ∣ s ∧ ∀ t, C t → cyc y p v (t + s) = cyc y p v t}
      zero_mem' := ⟨dvd_zero E, fun t _ => by rw [add_zero]⟩
      add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun t ht => by
        rw [← add_assoc, hb.2 _ (hstab t a ha.1 ht), ha.2 t ht]⟩
      neg_mem' := fun {a} ha => ⟨ha.1.neg_right, fun t ht => by
        have := ha.2 (t + -a) (hstab t _ ha.1.neg_right ht)
        rwa [neg_add_cancel_right, eq_comm] at this⟩ }
  have hS : E ∈ S := by
    have h1 : AddSubgroup.closure (insert p (countedExponents x N p p)) ≤ S := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro e (he | ⟨u, a, hu0, hup, hx, hne, he⟩)
      · subst e
        refine ⟨hEp, fun t _ => ?_⟩
        have := cyc_add_mul y p v t 1
        rwa [one_mul] at this
      obtain ⟨hne1, hne2⟩ := hne rfl
      have hgrid : E ∣ a ∧ E ∣ (u : ℤ) := by
        rcases (all u hu0 hup).2.1 a hx with h | ⟨-, h | h⟩
        · exact h
        · exact absurd (show a + (u : ℤ) = p by omega) hne2
        · exact absurd (show N - a = p by omega) hne1
      obtain ⟨ha, hEu⟩ := hgrid
      have haN : a ≠ N - p := by omega
      rcases he with rfl | rfl
      swap
      · exact ⟨ha.add hEu, fun t ht => M.pair_both hu0 hup hx ha haN hne2 ht⟩
      have hb : x u (N - u - a) ≠ 0 := by
        rw [TE.x_odd]
        exact neg_ne_zero.2 hx
      have e : N - a = N - u - a + u := by ring
      rw [e]
      exact ⟨(M.dvd_N.sub hEu).sub ha |>.add hEu, fun t ht =>
        M.pair_both hu0 hup hb ((M.dvd_N.sub hEu).sub ha) (by omega) (by omega) ht⟩
    rw [hE, AddSubgroup.zmultiples_le] at h1
    exact h1
  have key := hS.2 i hi
  rw [M.read_all hi0 (by omega) hi, M.read_all (by omega) hiH (hstab i E dvd_rfl hi)]
  exact key

/-- **The full period.**  For every `q`, outside the case of the empty principal square. -/
theorem full_period_of_not_caseA (T : TopLists N p d H q G x y) (hA : ¬CaseA x N p q) :
    ∃ E : ℤ, 0 < E ∧ AddSubgroup.closure (insert p (countedExponents x N p q))
        = AddSubgroup.zmultiples E ∧ d ∣ E ∧ E ∣ p ∧ 2 * E ≤ q ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = H → ¬E ∣ i) → 0 ≤ i → i + E ≤ N →
        i + E ≤ N + H - v → y v (i + E) = y v i := by
  by_cases hqp : q = p
  · exact full_period_anchor T hqp hA
  · exact full_period T hqp

end SkewExistenceAyb.FullDiagonal
