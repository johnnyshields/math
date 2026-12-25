/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Wide.Diagonal
import SkewExistenceAyb.Placements.CellEnds

/-!
# The diagonal entries at `n = N` with no item wider than the step

`shields-2026-skew-existence-ayb.tex`, `subsec:empty-colors`.  The two end cells are copies of
other cells because the word repeats at the first site `q` near both of its ends, so no case
distinction between `q = p` and `q > p`, `g < p` or `g = p` is needed.

* `end_labels_of_repeats`: the labels of the end cells from the repetition of the word.
* `stationary_short`: the diagonal entries of the cells agree and the private labels are
  stationary.

**Differs from the paper's route**: the end cells are copied by the repetition of the word, not by
the agreements of the two end caps.
-/

namespace SkewExistenceAyb.Wide

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements SkewGluing SkewRestorationClock SkewRestorationClock.Words Finset

variable {N g H q M d n L₀ L₁ : ℕ} {F B : Diagram} {h : Coequal F B N}
  {hr : ∀ i j, i + j + H < N → SkewExistenceAyb.ent h.turn.xM i j = 0}
  {φ : PowerSeries HField} {Φ : ℕ → ZMod g → HField} {B₀ : ZMod d → HField}

/-- **The labels of the end cells**: the cell at `q` carries the labels of the first cell, and the
last cell those of the cell `M - 1 - q/g`. -/
theorem end_labels_of_repeats (hF : IsConnectedSkew F) (hN : SkewGluing.span F = N) (g0 : 0 < g)
    (NM : N = M * g) (q0 : 0 < q) (gq : g ∣ q) (room : q + g < N)
    (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < M ∧ k₂ + 2 ≤ M ∧
      (∀ a, 0 < a → a < g → wordX F (k₁ * g + a) = wordX F a ∧
        wordY F (k₁ * g + a) = wordY F a) ∧
      ∀ a, 0 < a → a < g → wordX F ((M - 1) * g + a) = wordX F (k₂ * g + a) ∧
        wordY F ((M - 1) * g + a) = wordY F (k₂ * g + a) := by
  obtain ⟨j, hj⟩ := gq
  have j1 : 0 < j := Nat.pos_of_ne_zero fun c => by
    rw [c, Nat.mul_zero] at hj
    omega
  have qj : j * g = q := by rw [hj, Nat.mul_comm]
  have jM : j + 1 < M := by
    refine Nat.lt_of_mul_lt_mul_right (a := g) ?_
    rw [← NM, Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨j, M - 1 - j, j1, by omega, by omega, fun a a0 ag => ?_, fun a a0 ag => ?_⟩
  · rw [qj]
    exact R.words a (by omega) (lt_of_lt_of_le ag R.le)
  have e1 : (M - 1) * g + a = N - (g - a) := by
    have h1 : (M - 1) * g + g = M * g := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  have e2 : (M - 1 - j) * g + a = N - (q + (g - a)) := by
    have h1 : (M - 1 - j) * g + (j * g + g) = M * g := by
      rw [← Nat.succ_mul, ← Nat.add_mul]
      congr 1
      omega
    omega
  have w := R'.words (g - a) (by omega) (lt_of_lt_of_le (by omega) R'.le)
  rw [wordX_rotate hF (by omega), wordY_rotate hF (by omega),
    wordX_rotate hF (by omega), wordY_rotate hF (by omega), hN] at w
  rw [e1, e2]
  exact ⟨w.2.symm, w.1.symm⟩

/-- **The diagonal entries at `n = N`, no item wider than the step** (`subsec:empty-colors`): from
`P(g)` (in `AtStable`), the stable step, the lists with their growth chain and the repetition of
the word near both ends, the diagonal entries of the cells agree and the private labels are
stationary. -/
theorem stationary_short [NeZero d] [NeZero g] (S : AtStable g H q M h hr)
    (T : Stable n g H h hr φ) (span : N = n + H) (H0 : H = 0) (L : Lists h.turn H g Φ)
    (C : Chain H d g B₀ Φ) (R : Repeats F N q g L₀) (R' : Repeats (rotate F) N q g L₁) :
    (∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a)) ∧
    StationaryPrivate F g := by
  subst H0
  obtain rfl : N = n := span
  have g2 := S.two
  have g0 : 0 < g := by omega
  obtain ⟨gq, room⟩ := S.bounds
  have M3 : 3 ≤ M := by
    have := S.span
    by_contra c
    have : M * g ≤ 2 * g := Nat.mul_le_mul_right _ (by omega)
    omega
  have five := T.five
  -- the lists of the words are those of `Lists`
  have list : ∀ v < g, wordList g h hr v = fun s : ZMod g => Φ v (s + (v : ZMod g)) := by
    intro v vg
    funext s
    unfold wordList stableList
    split_ifs with c
    · have v0 : v = 0 := by omega
      rw [c.1, v0, C.lead, map_zero]
      have := C.blank 0 le_rfl
      rw [Nat.cast_zero, neg_zero] at this
      rw [this]
    have rv := ZMod.val_lt (s + (v : ZMod g))
    have cast : ((2 * g + (s + (v : ZMod g)).val : ℕ) : ZMod g) = s + v := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        ZMod.natCast_zmod_val]
    have off : ((2 * g + (s + (v : ZMod g)).val : ℕ) : ZMod g) ≠ 0 ∨ v ≠ 0 := by
      rcases Nat.eq_zero_or_pos v with v0 | v0
      · exact Or.inl (by rw [cast]; exact fun q => c ⟨q, Or.inr v0⟩)
      · exact Or.inr v0.ne'
    have a := L.arms v vg (2 * g + (s + (v : ZMod g)).val) (by omega) (by omega) (by omega) off
    change armF (SkewExistenceAyb.ent h.turn.xM) N 0 v (2 * g + (s + (v : ZMod g)).val) = _
    rw [armF, ite_eq_left (by omega), a, cast]
  have grow : ∀ n, 0 < n → n < g → ∀ x : ZMod g, x ≠ 0 →
      (∀ v < n, Function.Periodic (wordList g h hr v) x) → n < x.val :=
    fun m m0 mg x x0 per => (lists_grow C).1 m m0 mg x x0 fun v vm => by
      rw [← list v (by omega)]
      exact per v vm
  have full : ∀ x : ZMod g, (∀ v < g, Function.Periodic (wordList g h hr v) x) → x = 0 :=
    fun x per => (lists_grow C).2 x fun v vg => by
      rw [← list v vg]
      exact per v vg
  obtain ⟨k₁, k₂, k10, k1M, k2, first, last⟩ :=
    end_labels_of_repeats h.left h.span_left g0 S.span S.site.pos S.dvd room R R'
  have M0 : 0 < M := by omega
  have diag : ∀ k < M, ∀ a, 0 < a → a < g →
      SkewExistenceAyb.ent (cM h.left h.span_left) (k * g + a) (N - (k * g + a))
        = SkewExistenceAyb.ent (cM h.left h.span_left) a (N - a) := by
    refine diag_of_words S T M3 grow full ?_ ?_
    · refine ⟨⟨k₁, k1M⟩, k10, fun r j r0 rg j0 jg => ?_⟩
      rw [cellDiff_eq _ _ _ M0, sub_eq_zero]
      refine cellDiff_eq_zero_of_labels S k1M M0 (fun a a0 ag => ?_) r j r0 rg j0 jg
      rw [Nat.zero_mul, Nat.zero_add]
      exact first a a0 ag
    · intro k hk
      refine ⟨⟨k₂, by omega⟩, k2, fun r j r0 rg j0 jg => ?_⟩
      have e : k.val = M - 1 := by omega
      rw [cellDiff_eq _ _ _ M0, cellDiff_eq _ _ _ M0, e,
        cellDiff_eq_zero_of_labels S (by omega) (by omega) last r j r0 rg j0 jg]
  exact ⟨diag, S.stationary_of_diag diag⟩

end SkewExistenceAyb.Wide
