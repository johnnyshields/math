/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Slab.FirstStrip

/-!
# Copying between windows

A window square determines its inverse, so two windows of one word with the same masks have the
same individual kernels.  In particular equal words on two windows between cuts give equal
entries: the copies through a weak head, with or without the added bit, in `prop:upper-chain`.
-/

namespace SkewExistenceAyb.Slab

open SkewGluing SkewRestorationClock.Words Finset Matrix

variable {N n s s' i j : ℕ} {F : Diagram} {hF : IsConnectedSkew F} {hN : span F = N}

/-- The padded inverse of a square is unique. -/
lemma paddedInverse_unique {K : Type*} [Field K] {m : ℕ} {T L L' : Matrix (Fin m) (Fin m) K}
    {S P : Finset (Fin m)} (h : IsPaddedInverse T S P L) (h' : IsPaddedInverse T S P L') :
    L = L' := by
  ext x y
  by_cases hx : x ∈ S
  swap
  · rw [show L x y = 0 from by_contra fun c => hx (h.support x y c).1,
      show L' x y = 0 from by_contra fun c => hx (h'.support x y c).1]
  by_cases hy : y ∈ P
  swap
  · rw [show L x y = 0 from by_contra fun c => hy (h.support x y c).2,
      show L' x y = 0 from by_contra fun c => hy (h'.support x y c).2]
  have e1 : (L * T * L') x y = L' x y := by
    rw [mul_apply, sum_eq_single x]
    · rw [h.left x hx x hx, ite_eq_left rfl, one_mul]
    · intro a _ ha
      by_cases haS : a ∈ S
      · rw [h.left x hx a haS, ite_eq_right (Ne.symm ha), zero_mul]
      · rw [show L' a y = 0 from by_contra fun c => haS (h'.support a y c).1, mul_zero]
    · exact fun c => absurd (mem_univ x) c
  have e2 : (L * T * L') x y = L x y := by
    rw [Matrix.mul_assoc, mul_apply, sum_eq_single y]
    · rw [h'.right y hy y hy, ite_eq_left rfl, mul_one]
    · intro a _ ha
      by_cases haP : a ∈ P
      · rw [h'.right a haP y hy, ite_eq_right ha, mul_zero]
      · rw [show L x a = 0 from by_contra fun c => haP (h.support x a c).2, zero_mul]
    · exact fun c => absurd (mem_univ y) c
  rw [← e1, e2]

/-- **Windows of one word with the same masks have the same kernels.** -/
theorem wK_eq_of_masks (w : Window hF hN s n) (w' : Window hF hN s' n) (hS : wS w = wS w')
    (hP : wP w = wP w') : wK w = wK w' := by
  have h := isPaddedInverse_window w
  have h' := isPaddedInverse_window w'
  rw [← hS, ← hP] at h'
  rw [wK_eq w, wK_eq w', paddedInverse_unique h h']

/-- **The copy between two windows with equal words.**  The entries inside them agree: this
covers a weak head compared with the initial pieces, the added bit sitting before the window. -/
theorem ent_eq_of_window_words (w : Window hF hN s n) (w' : Window hF hN s' n)
    (hlt : s + n < N) (hlt' : s' + n < N)
    (words : ∀ k, 0 < k → k ≤ n → wordX F (s + k) = wordX F (s' + k)
      ∧ wordY F (s + k) = wordY F (s' + k))
    (hi : i < n) (hj : j < n) :
    ent (cM hF hN) (s + 1 + i) (N - (s + 1 + j))
      = ent (cM hF hN) (s' + 1 + i) (N - (s' + 1 + j)) := by
  classical
  have mem : ∀ a : Fin n,
      ((pos w a).val ∈ boundaryY F ↔ (pos w' a).val ∈ boundaryY F) ∧
      (((pos w a).val ∈ boundaryX F ∧ (pos w a).val ≠ N) ↔
        ((pos w' a).val ∈ boundaryX F ∧ (pos w' a).val ≠ N)) := by
    intro a
    have ha := a.isLt
    have h := words (a.val + 1) (Nat.succ_pos _) ha
    rw [show s + (a.val + 1) = s + 1 + a.val by omega,
      show s' + (a.val + 1) = s' + 1 + a.val by omega] at h
    simp only [pos_val, boundaryY, boundaryX, mem_filter, mem_range]
    rw [h.1, h.2]
    refine ⟨and_congr_left fun _ => by omega, ?_⟩
    exact ⟨fun c => ⟨⟨by omega, c.1.2⟩, by omega⟩, fun c => ⟨⟨by omega, c.1.2⟩, by omega⟩⟩
  have hS : wS w = wS w' := by
    ext a
    unfold wS
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (mem a).1
  have hP : wP w = wP w' := by
    ext a
    unfold wP
    rw [mem_filter, mem_filter]
    exact and_congr_right fun _ => (mem a).2
  have h := congrFun (congrFun (wK_eq_of_masks w w' hS hP) ⟨i, hi⟩) ⟨j, hj⟩
  exact h

/-- The same from cuts: two stretches of one word between cuts, with equal words, carry equal
entries. -/
theorem ent_eq_of_cut_words {p q : ℕ} (hp : p = 0 ∨ IsCut F p) (hq : q = 0 ∨ IsCut F q)
    (hp' : IsCut F (p + n)) (hq' : IsCut F (q + n))
    (words : ∀ k, 0 < k → k ≤ n → wordX F (p + k) = wordX F (q + k)
      ∧ wordY F (p + k) = wordY F (q + k))
    (hi : i < n) (hj : j < n) :
    ent (cM hF hN) (p + 1 + i) (N - (p + 1 + j))
      = ent (cM hF hN) (q + 1 + i) (N - (q + 1 + j)) := by
  have h1 : p + n < N := hN ▸ hp'.1
  have h2 : q + n < N := hN ▸ hq'.1
  have sep : ∀ a, a = 0 ∨ IsCut F a → Sep hF hN a := by
    rintro a (rfl | ha)
    · exact sep_zero hF hN
    · exact sep_of_isCut hF hN ha
  exact ent_eq_of_window_words ⟨h1.le, sep p hp, sep_of_isCut hF hN hp'⟩
    ⟨h2.le, sep q hq, sep_of_isCut hF hN hq'⟩ h1 h2 words hi hj

/-- **`eq:free-closing`, the conclusion.**  If `(B (h + t) - B h) * D = 0` for every residue `h`
but one and `t` is not zero, `B` of least period `d`, then `D = 0`. -/
theorem free_closing_vanishes {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d]
    (B : ZMod d → K) (least : ∀ p, (∀ i, B (p + i) = B i) → p = 0) {t h₀ : ZMod d} (ht : t ≠ 0)
    {D : K} (eqn : ∀ h, h ≠ h₀ → (B (h + t) - B h) * D = 0) : D = 0 := by
  by_contra hD
  have off : ∀ h, h ≠ h₀ → B (h + t) - B h = 0 := fun h hh =>
    (mul_eq_zero.1 (eqn h hh)).resolve_right hD
  have total : ∑ h, (B (h + t) - B h) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight t) B
  rw [sum_eq_single h₀ (fun h _ hh => off h hh) (fun c => absurd (mem_univ _) c)] at total
  refine ht (least t fun i => ?_)
  rw [add_comm]
  by_cases hi : i = h₀
  · rw [hi]
    exact sub_eq_zero.1 total
  · exact sub_eq_zero.1 (off i hi)

/-! ### An instance of the copy -/

/-- The hypotheses of `ent_eq_of_cut_words` hold at two different places of one word: the two
items of `twoBumps`. -/
theorem ent_eq_of_cut_words_nonvacuous :
    ∃ F : Diagram, IsConnectedSkew F ∧ IsCut F 1 ∧ IsCut F 3 ∧ IsCut F (1 + 2) ∧
      IsCut F (3 + 2) ∧ ∀ k, 0 < k → k ≤ 2 → wordX F (1 + k) = wordX F (3 + k)
        ∧ wordY F (1 + k) = wordY F (3 + k) := by
  obtain ⟨F, D, hF, -, h2, h4⟩ := ent_eq_of_items_nonvacuous
  refine ⟨F, hF, h2.cut_left, h2.cut_right, h2.cut_right, h4.cut_right, fun k hk hk2 => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : j ≤ 1 := by omega
  rw [show 1 + (j + 1) = 2 + j by omega, show 3 + (j + 1) = 4 + j by omega]
  exact ⟨(h2.wordX_eq j hj).symm.trans (h4.wordX_eq j hj),
    (h2.wordY_eq j hj).symm.trans (h4.wordY_eq j hj)⟩

end SkewExistenceAyb.Slab
