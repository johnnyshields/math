/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropCoincidentActualPair

/-! Higher ordered arms on the actual selected private pair. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset

/-- The two moving weights at `H<u<b` agree at any genuinely fitted roots
of the same private phase, not just the canonical pair. -/
theorem actual_pair_mid_high_weights {F B : Diagram} {N H Q b c d i j t u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (bi : b ≤ i) (bj : b ≤ j) (fit : i + t + c < N) (fit' : j + t + c < N)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (out : (i : ZMod b) + t ≠ 0) (Hu : H < u) (ub : u < b) :
    let D := h.turn.board (H + c) S.reach
    D.ent ((i : ℤ) + H - u) (i + c : ℕ) =
        D.ent ((j : ℤ) + H - u) (j + c : ℕ) ∧
    D.ent (i + t : ℕ) ((i + c : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u) =
        D.ent (j + t : ℕ) ((j + c : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u) := by
  let D := h.turn.board (H + c) S.reach
  let R := c + u - H
  let z := i + H - u
  let z' := j + H - u
  let w := i + t
  let w' := j + t
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have cb : c < b := by omega
  have Rc : c < R := by dsimp [R]; omega
  have z_end : z + R = i + c := by dsimp [z, R]; omega
  have z'_end : z' + R = j + c := by dsimp [z', R]; omega
  have zwSame : (z : ZMod b) = z' := by
    dsimp [z, z']
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, same]
  have wwSame : (w : ZMod b) = w' := by dsimp [w, w']; simp only [Nat.cast_add, same]
  have wClass : (w : ZMod b) = (i : ZMod b) + t := by dsimp [w]; simp
  have zPrivate : OffGrid c R (z : ZMod b) := by
    right
    intro eq
    apply off
    rw [← Nat.cast_add, z_end, Nat.cast_add] at eq
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have wPrivate : OffGrid c R (w : ZMod b) := Or.inl (by rw [wClass]; exact out)
  have large := large_of_shortItems h.left h.span_left short
  have reloc := pairReloc_of_heads h.left h.span_left headF headRF bQ dvd cb room
  have high := natural_compared_growth h S headF headRF bQ dvd room large growth dvd_rfl R Rc
  have firstEq := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) high.1
    (z := z) (z' := z') (by dsimp [z]; omega) (by dsimp [z']; omega) zwSame zPrivate
  have secondEq := compared_any (dvd_refl b) reloc large Rc (OffGrid c R) high.1
    (z := w) (z' := w') (by dsimp [w]; omega) (by dsimp [w']; omega) wwSame wPrivate
  have zInt : ((i : ℤ) + H - u) = (z : ℤ) := by dsimp [z]; omega
  have z'Int : ((j : ℤ) + H - u) = (z' : ℤ) := by dsimp [z']; omega
  have wEnd : ((i + c : ℕ) : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u =
      ((w + R : ℕ) : ℤ) := by dsimp [w, R]; omega
  have w'End : ((j + c : ℕ) : ℤ) + (c + t : ℕ) - (H + c : ℕ) + u =
      ((w' + R : ℕ) : ℤ) := by dsimp [w', R]; omega
  dsimp only
  change D.ent ((i : ℤ) + H - u) (i + c : ℕ) =
      D.ent ((j : ℤ) + H - u) (j + c : ℕ) ∧
    D.ent (w : ℕ) ((i + c : ℕ) + (c + t : ℕ) - (H + c : ℕ) + u : ℤ) =
      D.ent (w' : ℕ) ((j + c : ℕ) + (c + t : ℕ) - (H + c : ℕ) + u : ℤ)
  constructor
  · rw [zInt, z'Int, ← z_end, ← z'_end]
    exact (coincident_board_entryAt (z := z) (T := R) S).trans
      (firstEq.trans (coincident_board_entryAt (z := z') (T := R) S).symm)
  · rw [wEnd, w'End]
    exact (coincident_board_entryAt (z := w) (T := R) S).trans
      (secondEq.trans (coincident_board_entryAt (z := w') (T := R) S).symm)

/-- Every mid-high arm difference cancels on the real pair. The K arm is
common to the two tests and need not be sampled separately. -/
theorem actual_pair_mid_high_arm_zero {F B : Diagram} {N H Q b c d i j t u : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (bi : b ≤ i) (bj : b ≤ j) (fit : i + t + c < N) (fit' : j + t + c < N)
    (endI : i + b ≤ N + H) (endJ : j + b ≤ N + H)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (out : (i : ZMod b) + t ≠ 0) (Hu : H < u) (ub : u < b) :
    actualPairArmDifference S i j t u = 0 := by
  let D := h.turn.board (H + c) S.reach
  have weights := actual_pair_mid_high_weights S headF headRF bQ dvd room short growth
    bi bj fit fit' same off out Hu ub
  have C : ((i + t : ℕ) : ZMod b) = ((j + t : ℕ) : ZMod b) := by
    simp only [Nat.cast_add, same]
  have B : ((N - (i + c) : ℕ) : ZMod b) = ((N - (j + c) : ℕ) : ZMod b) := by
    rw [Nat.cast_sub (by omega : i + c ≤ N), Nat.cast_sub (by omega : j + c ≤ N)]
    simp only [Nat.cast_add, same]
  have A := coincident_fitted_physical_arm S ub (i := i + t) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have A' := coincident_fitted_physical_arm S ub (i := j + t) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have R := coincident_fitted_physical_arm S ub (i := N - (i + c)) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  have R' := coincident_fitted_physical_arm S ub (i := N - (j + c)) (by omega)
    (by omega) (by omega) (by omega) (fun eq => by omega)
  rw [C] at A
  rw [B] at R
  have eqA := A.trans A'.symm
  have eqR := R.trans R'.symm
  unfold actualPairArmDifference Board.armsZ
  dsimp only
  simp only [show (h.turn.board (H + c) S.reach).l = N from rfl,
    show (h.turn.board (H + c) S.reach).e = H + c from rfl]
  rw [eqA, eqR]
  simp only [Nat.cast_add] at weights ⊢
  rw [weights.1, weights.2]
  ring

/-- The initial private-window margins already imply the physical fit of
every shifted test with `H+t<b`, even at the last private window. -/
theorem actual_pair_initial_windows_fit {N H b c i j t : ℕ}
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (tfit : H + t < b) :
    i + t + c < N ∧ j + t + c < N := by
  have hi := wi.2
  have hj := wj.2
  omega

/-- In the width-dominated branch the real high-arm sum is paid on the
chosen pair. Only the initial roots must be private windows: shifted roots
need the ordered physical fit, not the extra b-sized window margin. -/
theorem actual_pair_high_sum_zero {F B : Diagram} {N H Q b c d L i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (out : (i : ZMod b) + t ≠ 0)
    (Hc : H ≤ c) (tfit : H + t < b) :
    ∑ u ∈ Ico (H + 1) (N + (H + c) + 1), actualPairArmDifference S i j t u = 0 := by
  obtain ⟨fit, fit'⟩ := actual_pair_initial_windows_fit wi wj tfit
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  let a : ZMod b := i
  let τ : ZMod b := t
  have tv : τ.val = t := ZMod.val_natCast_of_lt (by omega)
  have classI : (i : ZMod b) = a := rfl
  have classJ : (j : ZMod b) = a := same.symm
  have phaseOut : a + τ ≠ 0 := out
  have a0 : a ≠ 0 := off
  have ha' : a ∈ Slab.H b L := ha
  have endI : i + b ≤ N + H := by have := wi.2; omega
  have endJ : j + b ≤ N + H := by have := wj.2; omega
  apply Finset.sum_eq_zero
  intro u hu
  have bounds := Finset.mem_Ico.mp hu
  by_cases low : u < b
  · exact actual_pair_mid_high_arm_zero S headF headRF bQ dvd room short growth
      wi.1 wj.1 fit fit' endI endJ same off out (by omega) low
  · have ub : b ≤ u := by omega
    have fitI : i + τ.val + c < N := by rw [tv]; exact fit
    have fitJ : j + τ.val + c < N := by rw [tv]; exact fit'
    have tauFit : H + τ.val < b := by rw [tv]; exact tfit
    have first := off_subgroup_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a τ a0 ha' phaseOut (by omega) tauFit fitI classI ub
    have second := off_subgroup_high_tail_single_zero S headF headRF bQ dvd room short growth
      HL Lb a τ a0 ha' phaseOut (by omega) tauFit fitJ classJ ub
    rw [tv] at first second
    change (h.turn.board (H + c) S.reach).armsZ ((i : ℤ) + H) ((c : ℤ) - H)
      (c + t) (i + t) (i + c) u -
        (h.turn.board (H + c) S.reach).armsZ ((j : ℤ) + H) ((c : ℤ) - H)
          (c + t) (j + t) (j + c) u = 0
    rw [first, second, sub_self]

/-- The actual ordered equation after payment of all higher arms. The lower
and quadratic terms remain as the physical residuals of this same pair. -/
theorem actual_pair_ordered_after_high {F B : Diagram} {N H Q b c d L i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (out : (i : ZMod b) + t ≠ 0)
    (Hc : H ≤ c) (t0 : 0 < t) (tfit : H + t < b) :
    actualPairArrival h c i j 0 * (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H i + Fu H t) * actualPairArrival h c i j t +
      (∑ u ∈ range H, actualPairArmDifference S i j t u) +
      actualPairQuadraticDifference S i j t = 0 := by
  obtain ⟨fit, fit'⟩ := actual_pair_initial_windows_fit wi wj tfit
  have high := actual_pair_high_sum_zero S headF headRF bQ dvd room short growth
    HL Lb wi wj same off ha out Hc tfit
  have row := actual_pair_ordered_balance S H0 (by have := wi.1; omega) (by have := wj.1; omega)
    (by omega) (by omega) same off out t0 tfit
  rw [high, add_zero] at row
  exact row

/-- At the same original private windows the previously proved quadratic
payment also fits; only the actual lower-arm sum remains in the row. -/
theorem actual_pair_ordered_only_lower {F B : Diagram} {N H Q b c d L i j t : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    (HL : H < L) (Lb : L ∣ b)
    (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (ha : (i : ZMod b) ∈ Slab.H b L) (out : (i : ZMod b) + t ≠ 0)
    (Hc : H ≤ c) (t0 : 0 < t) (tfit : H + t < b) :
    actualPairArrival h c i j 0 * (Fu H ((i : ZMod b) + t) - Fu H t) +
      (Fu H i + Fu H t) * actualPairArrival h c i j t +
      (∑ u ∈ range H, actualPairArmDifference S i j t u) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have step := S.step
  have twoH : 2 * H < b := by omega
  have fitI : i + c + t + H < N := by have := wi.2; omega
  have fitJ : j + c + t + H < N := by have := wj.2; omega
  have quad := actual_pair_quadratic_zero S twoH wi.1 wj.1 fitI fitJ same off out
  have row := actual_pair_ordered_after_high S H0 headF headRF bQ dvd room short growth
    HL Lb wi wj same off ha out Hc t0 tfit
  rw [quad, add_zero] at row
  exact row

end SkewExistenceAyb.Offsets
