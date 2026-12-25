/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Equation
import SkewExistenceAyb.History.Linked

/-!
# The linked equations on the regular lists of the normalized arrays

`linked_lists` with every hypothesis taken from the data of an entry and the arrays of
`eq:lower-original`: the unit `s ∣ p`, the total `k = n + v`, `v < s`, the last score
`R = a + W = ⌊N/s⌋`, and `X` on `s ℤ²` through total `R s + v`.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- **The regular lists of the arrays.**  Every table has period `P = p / s`, and every term of
every equation vanishes on the whole `P`-cycle. -/
theorem linked_lists_of_arrays (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W τ σ : ℕ} (s0 : 0 < s) (sp : s ∣ p) {l' γ : ℤ}
    (split : RegularSplit s n ((N : ℤ) - n) v l' τ σ (m / s + W : ℕ) γ)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W,
      let H₀ := l' - ((N : ℤ) - σ) / s
      let V := table Y n v s τ
      (∀ i, H₀ + w ≤ i → i ≤ ((N : ℤ) - τ) / s → tableExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y
          * (tableExt V H₀ (p / s) (w - j) x
            - tableExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, _⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have vs : v < s := by exact_mod_cast split.vs
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
  -- the score `j`, up to `W`
  set A : ℕ → ℕ → HField := fun j y => if j ≤ W then score X a s j y else 0 with hA
  have lead : ∀ y, A 0 y = leadScore h m s y := by
    intro y
    simp only [hA, ite_eq_left (Nat.zero_le W)]
    rcases Nat.eq_zero_or_pos y with rfl | y0
    · have z : leadScore h m s 0 = 0 := ite_eq_right (by omega)
      rw [z]
      unfold score
      split_ifs
      · rw [Nat.zero_mul, H.X_row]
      · rfl
    · exact (leadScore_eq_score H sm y0).symm
  have inA : ∀ j y, A j y ≠ 0 → j ≤ W ∧ y < a + j ∧ score X a s j y ≠ 0 := by
    intro j y ne
    simp only [hA] at ne
    split_ifs at ne with c
    · refine ⟨c, ?_, ne⟩
      by_contra big
      exact ne (ite_eq_right big)
    · exact absurd rfl ne
  have pos : ∀ j y, score X a s j y ≠ 0 → 0 < y := by
    intro j y ne
    refine Nat.pos_of_ne_zero fun c => ne ?_
    subst c
    unfold score
    split_ifs
    · rw [Nat.zero_mul, H.X_row]
    · rfl
  have RN : (a + W) * s ≤ N := by
    have e := split.total
    have g := split.γ0
    have : (((a + W) * s : ℕ) : ℤ) ≤ N := by
      rw [Nat.cast_mul]
      omega
    exact_mod_cast this
  have L : LinkedLists a (Q / s) (p / s) (a + W) W (l' - ((N : ℤ) - σ) / s) (((N : ℤ) - τ) / s)
      l' A (table Y n v s τ) := by
    have bounds := regular_bounds split
    have en : (n : ℤ) + ((N : ℤ) - n) = N := by ring
    rw [en] at bounds
    refine
      { P_pos := P0, q_pos := q0, P_dvd := Pq, large := large, total := rfl
        H_lo := bounds.1, H_hi := bounds.2.1, B_le := bounds.2.2.1, length := bounds.2.2.2
        sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
        mirror := fun j y _ _ ne => ?_
        anchor := by rw [lead]; exact anchor
        anchor_only := fun j j0 jP => ?_
        repeats := fun y _ yq ne => absurd (by
          rw [lead]
          exact leadScore_eq_zero_below data s0 sQ yq) ne
        generate := fun f fq act => generate (fun y _ yq ne => absurd
          (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
            act y qy (by rwa [lead])
        equation := fun w wW y y0 yw i i0 il iB iu => ?_ }
    · obtain ⟨jW, yj, sc⟩ := inA j y ne
      simp only [hA, ite_eq_left jW]
      rw [score_skew H (pos j y sc) yj]
      exact neg_ne_zero.2 sc
    · simp only [hA]
      split_ifs with jW
      · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0 jP ?_
        have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
        rw [add_mul, as] at this
        omega
      · rfl
    · obtain ⟨i, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, (Int.toNat_of_nonneg i0).symm⟩
      have sz : (0 : ℤ) < s := by exact_mod_cast s0
      have τ0 := split.τ0
      have σ0 := split.σ0
      -- the third exponent
      have γeq : ∃ g : ℕ, y * s + (i * s + τ) + g = n + v + (a + w) * s ∧
          (g : ℤ) = ((a : ℤ) + w + l' - y - i) * s + σ := by
        have nn : 0 ≤ ((a : ℤ) + w + l' - y - i) * s + σ :=
          add_nonneg (mul_nonneg (by omega) sz.le) σ0.le
        refine ⟨(((a : ℤ) + w + l' - y - i) * s + σ).toNat, ?_, Int.toNat_of_nonneg nn⟩
        have : ((y * s + (i * s + τ)
            + (((a : ℤ) + w + l' - y - i) * s + σ).toNat : ℕ) : ℤ)
            = ((n + v + (a + w) * s : ℕ) : ℤ) := by
          push_cast [Int.toNat_of_nonneg nn]
          linear_combination -split.split
        exact_mod_cast this
      obtain ⟨g, total, gz⟩ := γeq
      have gσ : ¬s ∣ g := by
        intro d
        have d' : (s : ℤ) ∣ (σ : ℤ) := by
          have c : (s : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.2 d
          rw [gz] at c
          exact (Int.dvd_add_right (dvd_mul_left _ _)).1 c
        have := Int.le_of_dvd σ0 d'
        have := split.σs
        omega
      have nτ : ¬s ∣ τ := fun d => by
        have := Nat.le_of_dvd (by exact_mod_cast τ0) d
        have : τ < s := by exact_mod_cast split.τs
        omega
      have yN : y * s ≤ N :=
        (Nat.mul_le_mul_right s (show y ≤ a + W by omega)).trans RN
      have βN : i * s + τ ≤ N := by
        have := (Int.le_ediv_iff_mul_le sz).1 iB
        have : ((i * s + τ : ℕ) : ℤ) ≤ N := by
          push_cast
          omega
        exact_mod_cast this
      have gN : g ≤ N := by
        have le : (a : ℤ) + w + l' - y - i ≤ ((N : ℤ) - σ) / s := by omega
        have := (Int.le_ediv_iff_mul_le sz).1 le
        have : (g : ℤ) ≤ N := by
          rw [gz]
          omega
        exact_mod_cast this
      have e := table_equation_regular (a := a) (w := w) (v := v) (s := s) (τ := τ) (i := i)
        (y := y) H as s0 vs y0 (fun u u' le => grid u u' (le.trans (by
          have := Nat.mul_le_mul_right s (show a + w ≤ a + W by omega)
          omega))) total nτ gσ yN βN gN
      refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) e
      have : j ≤ W := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans wW
      simp only [hA, ite_eq_left this]
  intro w wW
  have concl := linked_lists L w wW
  refine ⟨concl.1, fun j jw y x => ?_⟩
  have e := concl.2 j jw y x
  simp only [hA, ite_eq_left (jw.trans wW)] at e
  exact e

end SkewExistenceAyb.History
