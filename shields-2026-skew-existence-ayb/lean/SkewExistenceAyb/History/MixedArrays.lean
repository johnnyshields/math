/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Equation
import SkewExistenceAyb.History.Mixed

/-!
# The linked equations on the mixed lists of the normalized arrays

`mixed_lists` with every hypothesis taken from the data of an entry and the arrays of
`eq:lower-original`, at the total `k = n + v = l s + σ`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
  SkewExistenceAyb.Boxes SkewExistenceAyb.Induction

variable {F B : Diagram} {N m n Q t D q₀ p l : ℕ} {h : Coequal F B N}
  {X Y : ℕ → ℕ → HField} {W' : ℤ → HField}

/-- `H₀` is `0` or `1` on the mixed lists, and `l ≥ R - 1`. -/
theorem mixed_bounds {s n' e v l' σ R γ : ℕ} (vs : v < s) (es : e < s) (γs : γ < s)
    (total : n' + e = R * s + γ) (split : n' + v = l' * s + σ) (σ0 : 0 < σ) (σs : σ < s)
    (R0 : 0 < R) :
    R ≤ l' + 1 ∧ (((n' + e - σ) / s : ℕ) : ℤ) ≤ l' ∧ l' - (n' + e - σ) / s ≤ 1 := by
  have s0 : 0 < s := by omega
  have q : (n' + e - σ) / s = if σ ≤ γ then R else R - 1 := by
    split_ifs with c
    · rw [show n' + e - σ = (γ - σ) + R * s by omega, Nat.add_mul_div_right _ _ s0,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
      rw [add_mul, one_mul] at total
      rw [show n' + e - σ = (s + γ - σ) + M * s by omega, Nat.add_mul_div_right _ _ s0,
        Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_sub_cancel]
  have lo : R ≤ l' + 1 := by
    by_contra c
    have := Nat.mul_le_mul_right s (show l' + 2 ≤ R by omega)
    rw [add_mul] at this
    omega
  have hi : l' ≤ R + 1 := by
    by_contra c
    have := Nat.mul_le_mul_right s (show R + 2 ≤ l' by omega)
    rw [add_mul] at this
    omega
  refine ⟨lo, ?_⟩
  rw [q]
  have cases : l' + 1 = R ∨ l' = R ∨ l' = R + 1 := by omega
  rcases cases with c | c | c
  · rw [← c, add_mul, one_mul] at total
    split_ifs <;> omega
  · subst c
    split_ifs <;> omega
  · rw [c, add_mul, one_mul] at split
    split_ifs <;> omega

/-- **The mixed lists of the arrays.**  Every table has period `P = p / s`, and every term of
every equation vanishes on the whole `P`-cycle. -/
theorem mixed_lists_of_arrays (data : Entry h m n Q t D q₀) (LD : LeadingData h m n p l W')
    (pQ : p ∣ Q) (low : 2 * Q + p ≤ m) (mN : m ≤ N) (pre : Prepared h m Q p X Y)
    {s v W e l' σ γ : ℕ} (s0 : 0 < s) (sp : s ∣ p) (vs : v < s) (es : e < s) (γs : γ < s)
    (nN : n + e = N) (total : n + e = (m / s + W) * s + γ) (split : n + v = l' * s + σ)
    (σ0 : 0 < σ) (σs : σ < s) (WP : W < p / s)
    (grid : ∀ u u', u + u' ≤ (m / s + W) * s + v → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') :
    ∀ w ≤ W,
      let H₀ := l' - (N - σ) / s
      let V := table Y n v s 0
      (∀ i : ℕ, max 1 (w + H₀) ≤ i → i ≤ m / s + W → mixedExt V H₀ (p / s) w i = V w i) ∧
        ∀ j ≤ w, ∀ (y : ℕ) (x : ℤ), score X (m / s) s j y
          * (mixedExt V H₀ (p / s) (w - j) x
            - mixedExt V H₀ (p / s) (w - j) (x + y - (m / s : ℕ) - j)) = 0 := by
  have H := arrayFacts data pre
  obtain ⟨P0, q0, Pq, Pa, large, sites, _, anchor, generate, gdiv⟩ :=
    leadScore_facts data LD pQ low mN s0 sp
  have sm : s ∣ m := sp.trans LD.p_dvd
  have sQ : s ∣ Q := sp.trans pQ
  set a := m / s with ha
  have as : a * s = m := Nat.div_mul_cancel sm
  have p0 := LD.p_pos
  have Qm : Q < m := by omega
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
  have RN : (a + W) * s ≤ N := by omega
  have bounds := mixed_bounds vs es γs total split σ0 σs (by omega : 0 < a + W)
  rw [nN] at bounds
  have L : MixedLists a (Q / s) (p / s) (a + W) W (l' - (N - σ) / s) l' A (table Y n v s 0) := by
    refine
      { P_pos := P0, q_pos := q0, P_dvd := Pq, P_dvd_a := Pa, large := large, total := rfl
        W_lt := WP, H_le := by omega, l_ge := bounds.1
        sites := fun j y ne => ⟨pos j y (inA j y ne).2.2, (inA j y ne).2.1⟩
        skew := fun j y y0 yj => ?_
        lead_dvd := fun y ne => (sites y (by rwa [← lead])).2.2
        anchor := by rw [lead]; exact anchor
        anchor_only := fun j j0 jP => ?_
        repeats := fun y _ yq ne => absurd (by
          rw [lead]
          exact leadScore_eq_zero_below data s0 sQ yq) ne
        generate := fun f fq act => generate (fun y _ yq ne => absurd
          (leadScore_eq_zero_below data s0 sQ yq) ne) f fq fun y qy ne =>
            act y qy (by rwa [lead])
        generate_div := by simpa only [lead] using gdiv
        equation := fun w wW i y i1 iR y1 yR lo hi => ?_ }
    · simp only [hA]
      split_ifs
      · exact score_skew H y0 yj
      · rw [neg_zero]
    · simp only [hA]
      split_ifs with jW
      · refine score_anchor_eq_zero s0 sp LD.p_dvd pQ Qm pre.2 j0
          (fun d => absurd (Nat.le_of_dvd j0 d) (by omega)) ?_
        have := Nat.mul_le_mul_right s (show a + j ≤ a + W by omega)
        rw [add_mul, as] at this
        omega
      · rfl
    · have sz : (0 : ℤ) < s := by exact_mod_cast s0
      -- the third exponent
      have nn : y + i ≤ a + w + l' := by omega
      set g : ℕ := (a + w + l' - y - i) * s + σ with hg
      have gtot : y * s + i * s + g = n + v + (a + w) * s := by
        have : y * s + i * s + (a + w + l' - y - i) * s = (a + w + l') * s := by
          rw [← add_mul, ← add_mul]
          congr 1
          omega
        rw [add_mul (a + w)] at this
        omega
      have gσ : ¬s ∣ g := by
        intro d
        have := Nat.le_of_dvd σ0 ((Nat.dvd_add_right (dvd_mul_left _ _)).1 d)
        omega
      have yN : y * s ≤ N := (Nat.mul_le_mul_right s yR).trans RN
      have iN : i * s ≤ N := (Nat.mul_le_mul_right s iR).trans RN
      have gN : g ≤ N := by
        have le : a + w + l' - y - i ≤ (N - σ) / s := by
          have := bounds.2.1
          have : (N - σ) / s ≤ l' := by exact_mod_cast this
          omega
        have := (Nat.le_div_iff_mul_le s0).1 le
        have σN : σ ≤ N := by
          have : s ≤ a * s := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
      have e := cutoff_sum_mixed (a := a) (w := w) (v := v) (s := s) (y := y) (i := i) (γ := g)
        H as s0 vs (by omega) (by omega) (fun u u' le => grid u u' (le.trans (by
          have := Nat.mul_le_mul_right s (show a + w ≤ a + W by omega)
          omega))) gtot gσ yN iN gN
      have gz : (g : ℤ) = n + v + (a + w) * s - y * s - i * s := by
        have := congrArg (Nat.cast : ℕ → ℤ) gtot
        push_cast at this
        linear_combination this
      have conv : ∀ (y i : ℕ), (g : ℤ) = n + v + (a + w) * s - y * s - i * s →
          ∀ j ∈ range (w + 1),
          atZ Y (((i * s : ℕ) : ℤ) - ((a : ℤ) + j - y) * s) g
              = table Y n v s 0 (w - j) ((i : ℤ) + y - a - j) ∧
            atZ Y ((i * s : ℕ) : ℤ) ((g : ℤ) - ((a : ℤ) + j - y) * s)
              = table Y n v s 0 (w - j) i := by
        intro y i gz j hj
        have jw : j ≤ w := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have c : ((w - j : ℕ) : ℤ) = w - j := Nat.cast_sub jw
        unfold table
        rw [c, gz]
        push_cast
        simp only [add_zero]
        constructor
        · congr 1
          · ring
          · ring
        · congr 1
          ring
      have one := conv y i gz
      have two := conv i y (by rw [gz]; ring)
      rw [sum_add_distrib, ← neg_eq_zero, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
      refine Eq.trans (congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_)
        (sum_congr rfl fun j hj => ?_)) e
      · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
        rw [(one j hj).1, (one j hj).2]
        simp only [hA, ite_eq_left jW]
        ring
      · have jW : j ≤ W := (Nat.lt_succ_iff.1 (mem_range.1 hj)).trans wW
        rw [(two j hj).1, (two j hj).2]
        simp only [hA, ite_eq_left jW]
        ring
  intro w wW
  have concl := mixed_lists L w wW
  refine ⟨concl.1, fun j jw y x => ?_⟩
  have e := concl.2 j jw y x
  simp only [hA, ite_eq_left (jw.trans wW)] at e
  exact e

end SkewExistenceAyb.History
