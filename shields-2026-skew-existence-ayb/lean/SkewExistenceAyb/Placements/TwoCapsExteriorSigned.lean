/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorSecondSeed

/-! # Signed opposite-heading comparison

The opposite seed is the true rotated and reversed arrow. Its difference and
arms have sign `-`; individual kernels are kept on their actual words.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorSigned

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Matrix
open SkewExistenceAyb.Induction.CapRead

/-- The opposite other-reading matrix is the negative of the original one. -/
theorem opposite_matrix {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f) :
    (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.xM = -S.cap.pair.turn.xM := by
  change S.cap.pair.rot.swap.turn.xM = -S.cap.pair.turn.xM
  rw [TwoCapsExteriorStops.swapped_turn_matrix S.cap.pair.rot,
    show S.cap.pair.rot.turn = S.cap.pair.turn.rot from Subsingleton.elim _ _,
    S.cap.pair.turn.xM_rot]

/-- Every actual opposite arm, including clipped arms, has the genuine sign. -/
theorem opposite_arm {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0) (u i : ℕ) :
    ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).arm u i =
      -(S.cap.pair.turn.board (c-a) r).arm u i := by
  change armF (ent (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.xM) N (c-a) u i =
    -armF (ent S.cap.pair.turn.xM) N (c-a) u i
  unfold armF
  split_ifs
  · rw [opposite_matrix S]
    unfold ent
    split_ifs <;> simp
  · rw [neg_zero]

/-- The two actual inverse paired-input matrices agree through the full
finite board, by coequality and rotation. -/
theorem opposite_hankel_inverse {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f) :
    hankelInv N (wS (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.left) =
      hankelInv N (wS S.cap.pair.turn.left) := by
  change hankelInv N (wS (isConnectedSkew_rotate S.cap.pair.right)) =
    hankelInv N (wS S.cap.pair.left)
  rw [wS_rotate S.cap.pair.right]
  exact S.cap.pair.hankelInv_eq

/-- The ordered derivative on the opposite actual heading changes sign,
using its true inverse paired-input matrix. -/
theorem opposite_derivative {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (i j k : ℕ) :
    ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).deriv i j k =
      -(S.cap.pair.turn.board (c-a) r).deriv i j k := by
  change (∑ n ∈ Finset.Ico 1 N,
      ent (hankelInv N (wS (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.left)) n k *
      dh n.toPNat' (ent (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.xM i j)) =
    -(∑ n ∈ Finset.Ico 1 N,
      ent (hankelInv N (wS S.cap.pair.turn.left)) n k *
      dh n.toPNat' (ent S.cap.pair.turn.xM i j))
  rw [opposite_hankel_inverse S, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [opposite_matrix S]
  have e : ent (-S.cap.pair.turn.xM) i j = -ent S.cap.pair.turn.xM i j := by
    unfold ent
    split_ifs
    · simp
    · simp
  rw [e, dh_neg, mul_neg]

/-- The opposite individual kernel is the actual kernel of the rotated `G`
word, not the original left kernel. -/
theorem opposite_individual_kernel
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (i j : ℤ) :
    ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).ent i j =
    cint (ent (cM (isConnectedSkew_rotate S.cap.pair.right) S.cap.pair.span_rightT))
      i ((N : ℤ)-j) := by
  rfl

/-- The paired quadratic part is even under the genuine change of sign,
including all zero and clipped entries. -/
theorem opposite_quadratic {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (i j k : ℕ) :
    quadPart ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).X i j k =
    quadPart (S.cap.pair.turn.board (c-a) r).X i j k := by
  have negX : ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).X = -(ent S.cap.pair.turn.xM) := by
    funext i j
    change ent (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.xM i j = _
    rw [opposite_matrix S]
    simp only [Pi.neg_apply]
    unfold ent
    split_ifs <;> simp
  change quadPart ((TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)).X i j k = _
  rw [negX]
  unfold quadPart
  simp only [Pi.neg_apply, neg_mul_neg]
  rfl

/-- At one fitted coordinate, all four actual linear arms carry the opposite
profile sign. Their kernels remain on their own physical headings. -/
theorem opposite_linear_arms
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (x : ℤ) (T q I J u : ℕ) :
    let B := S.cap.pair.turn.board (c-a) r
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    C.arms x T q I J u =
      -((B.arm u I+B.arm u (N-q))*C.ent (x-u) J
       - (B.arm u (N-J)+B.arm u (N-q))*C.ent I
          ((J : ℤ)+q-(((c-a : ℕ) : ℤ))+u)
       + B.arm u (N-J)*C.ent ((q : ℤ)-T-u) q
       - B.arm u I*C.ent ((N : ℤ)-q) ((N : ℤ)-q+T+u)) := by
  let B := S.cap.pair.turn.board (c-a) r
  let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
    (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
  change C.arms x T q I J u = _
  unfold Board.arms
  have nI := opposite_arm S r u I
  have nQ := opposite_arm S r u (N-q)
  have nJ := opposite_arm S r u (N-J)
  change C.arm u I = -B.arm u I at nI
  change C.arm u (N-q) = -B.arm u (N-q) at nQ
  change C.arm u (N-J) = -B.arm u (N-J) at nJ
  change (C.arm u I + C.arm u (N-q))*C.ent (x-u) J -
      (C.arm u (N-J)+C.arm u (N-q))*C.ent I ((J : ℤ)+q-(((c-a : ℕ) : ℤ))+u) +
      C.arm u (N-J)*C.ent ((q : ℤ)-T-u) q -
      C.arm u I*C.ent ((N : ℤ)-q) ((N : ℤ)-q+T+u) = _
  rw [nI, nQ, nJ]
  ring

/-- At a fitted common coordinate the two actual ordered equations imply
`linear_original + linear_opposite = -2 quadratic`: linear signs are odd,
the paired quadratic is even. No cut or individual-kernel equality is used. -/
theorem signed_ordered_balance
    {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    {x : ℤ} {T q I J U : ℕ}
    (row : (I : ℤ) = x+q-(c-a : ℕ)) (col : (J : ℤ) = x+T)
    (Ifit : I ≤ N) (Jfit : J ≤ N) (qpos : 0 < q) (qfit : q ≤ N)
    (Ufit : N+(c-a) < U) :
    let B := S.cap.pair.turn.board (c-a) r
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    (∑ u ∈ Finset.range U, B.arms x T q I J u) +
      (∑ u ∈ Finset.range U, C.arms x T q I J u) =
        -2 * quadPart B.X I (N-J) (N-q) := by
  let B := S.cap.pair.turn.board (c-a) r
  let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
    (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
  change (∑ u ∈ Finset.range U, B.arms x T q I J u) +
      (∑ u ∈ Finset.range U, C.arms x T q I J u) =
        -2 * quadPart B.X I (N-J) (N-q)
  have e₁ := B.ordered_arms (x := x) (T := T) (t := q) (I := I) (J := J) (U := U)
    row col (by change I ≤ N; exact Ifit) (by change J ≤ N; exact Jfit) qpos
    (by change q ≤ N; exact qfit) (by change (c-a)+N < U; omega)
  have e₂ := C.ordered_arms (x := x) (T := T) (t := q) (I := I) (J := J) (U := U)
    (by change (I : ℤ) = x+q-(c-a : ℕ); exact row) col
    (by change I ≤ N; exact Ifit) (by change J ≤ N; exact Jfit) qpos
    (by change q ≤ N; exact qfit) (by change (c-a)+N < U; omega)
  change B.deriv I (N-J) (N-q) =
    (∑ u ∈ Finset.range U, B.arms x T q I J u) + quadPart B.X I (N-J) (N-q) at e₁
  change C.deriv I (N-J) (N-q) =
    (∑ u ∈ Finset.range U, C.arms x T q I J u) + quadPart C.X I (N-J) (N-q) at e₂
  have sign := opposite_derivative S r I (N-J) (N-q)
  have even := opposite_quadratic S r I (N-J) (N-q)
  change C.deriv I (N-J) (N-q) = -B.deriv I (N-J) (N-q) at sign
  change quadPart C.X I (N-J) (N-q) = quadPart B.X I (N-J) (N-q) at even
  linear_combination -e₁ - e₂ + sign - even

/-- In the genuine no-early, negative-grade branch the two physical boards
have zero derivatives and quadratic blocks and their whole linear sums vanish.
Only the opposite board's two strict moving entries are asserted zero; no
original cut or kernel is inferred from the turned cut. -/
theorem signed_no_early_high
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (head : NaturalHead (rotate G) N t c b)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (none : ∀ A Z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) A Z →
      A < b → False)
    {x i J s T v : ℕ} (xpos : 0 < x) (firstpos : v < x)
    (earlyFirst : x < b) (earlySecond : x+s < b)
    (row : i = x+s) (input : J = x+T)
    (strictFirst : x-v < J) (strictSecond : i < J+s+v)
    (fitFirst : J < N) (fitSecond : J+s+v < N)
    (dirpos : 0 < (c-a)+s) (dir : (c-a)+s ≤ b) (negative : (c-a)+s < T) :
    let B := S.cap.pair.turn.board (c-a) r
    let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
      (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
    ∃ L, TwoCapsContinuationFit.StopAt (rotate G) N t c b L ∧
      IsCut (rotate G) (t+c) ∧ IsCut (rotate G) (t+(L-1)) ∧
      C.ent (((x : ℤ)-v)) J = 0 ∧ C.ent i ((J : ℤ)+s+v) = 0 ∧
      C.deriv i (N-J) (N-((c-a)+s)) = 0 ∧
      B.deriv i (N-J) (N-((c-a)+s)) = 0 ∧
      quadPart C.X i (N-J) (N-((c-a)+s)) = 0 ∧
      quadPart B.X i (N-J) (N-((c-a)+s)) = 0 ∧
      (∀ u, C.arm u i = -B.arm u i ∧ C.arm u (N-J) = -B.arm u (N-J) ∧
        C.arm u (N-((c-a)+s)) = -B.arm u (N-((c-a)+s))) ∧
      (∀ u,
        C.arms x T ((c-a)+s) i J u =
          -((B.arm u i+B.arm u (N-((c-a)+s)))*C.ent ((x : ℤ)-u) J
            - (B.arm u (N-J)+B.arm u (N-((c-a)+s)))*C.ent i
              ((J : ℤ)+(((c-a)+s : ℕ) : ℤ)-(((c-a) : ℕ) : ℤ)+u)
            + B.arm u (N-J)*C.ent (((((c-a)+s : ℕ) : ℤ))-T-u) (((c-a)+s : ℕ) : ℤ)
            - B.arm u i*C.ent ((N : ℤ)-(((c-a)+s : ℕ) : ℤ))
              ((N : ℤ)-(((c-a)+s : ℕ) : ℤ)+T+u))) ∧
      (∑ u ∈ Finset.range (N+(c-a)+1), C.arms x T ((c-a)+s) i J u) = 0 ∧
      (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) = 0 := by
  obtain ⟨L, stop, cutAfter, cutStop, one, two, derivC, quadC, _, sumC⟩ :=
    TwoCapsExteriorSecondSeed.opposite_no_early_high_test S head r ambientRoom none
      xpos firstpos earlyFirst earlySecond row input strictFirst strictSecond
      fitFirst fitSecond dirpos dir negative
  let B := S.cap.pair.turn.board (c-a) r
  let C := (TwoCapsExteriorSecondSeed.opposite_seed S).cap.pair.turn.board (c-a)
    (TwoCapsExteriorSecondSeed.opposite_seed_reach S r)
  have sign := opposite_derivative S r i (N-J) (N-((c-a)+s))
  have even := opposite_quadratic S r i (N-J) (N-((c-a)+s))
  have derivB : B.deriv i (N-J) (N-((c-a)+s)) = 0 := by
    change C.deriv i (N-J) (N-((c-a)+s)) = -B.deriv i (N-J) (N-((c-a)+s)) at sign
    rw [derivC, eq_comm, neg_eq_zero] at sign
    exact sign
  have quadB : quadPart B.X i (N-J) (N-((c-a)+s)) = 0 := by
    change quadPart C.X i (N-J) (N-((c-a)+s)) =
      quadPart B.X i (N-J) (N-((c-a)+s)) at even
    exact even.symm.trans quadC
  have balance := signed_ordered_balance S r (x := x) (T := T) (q := (c-a)+s)
    (I := i) (J := J) (U := N+(c-a)+1)
    (by push_cast; omega)
    (by omega) (by omega) (by omega) dirpos (by have := S.lists.room; omega) (by omega)
  have sumB : (∑ u ∈ Finset.range (N+(c-a)+1), B.arms x T ((c-a)+s) i J u) = 0 := by
    dsimp only at balance
    rw [sumC, add_zero, quadB, mul_zero] at balance
    exact balance
  refine ⟨L, stop, cutAfter, cutStop, one, two, derivC, derivB, quadC, quadB, ?_, ?_, sumC, sumB⟩
  · intro u
    exact ⟨opposite_arm S r u i, opposite_arm S r u (N-J),
      opposite_arm S r u (N-((c-a)+s))⟩
  · intro u
    exact opposite_linear_arms S r x T ((c-a)+s) i J u

end SkewExistenceAyb.Placements.TwoCapsExteriorSigned
