/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: the double-turn contrast identity follows the turnback proof
-- in Offsets.NoDropReducedWideItems.reduced_wide_child_shorter_lists.
import SkewExistenceAyb.Offsets.NoDropReducedTwoBlockOverlap

/-! The width-one overlap on the actual two-block child. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix

/-- Both one-site end pieces are neutral; the two-site middle head has
nonnegative first charge, nonpositive second charge and total charge zero. -/
theorem reduced_width_one_head_bits {E : Diagram} {b : ℕ}
    (hE : IsConnectedSkew E) (sp : span E = 2 * b + 1) (b2 : 2 ≤ b)
    (front : IsCut E 1) (pre : IsCut E (b - 1))
    (post : IsCut E (b + 1)) (back : IsCut E (2 * b - 1)) :
    wordX E 1 = wordY E 1 ∧ wordX E (2 * b) = wordY E (2 * b) ∧
    wordX E b ≤ wordY E b ∧ wordY E (b + 1) ≤ wordX E (b + 1) ∧
    wordY E b - wordX E b + (wordY E (b + 1) - wordX E (b + 1)) = 0 := by
  have cw := closedWord_wordX_wordY hE
  have h0 : heightB E 0 = 1 := by
    change wordHeight (wordX E) (wordY E) 0 = 1
    rw [wordHeight_zero, wordY_zero, wordX_zero]
    norm_num
  have he : heightB E (2 * b) = 1 := by
    have e := cw.height_pred
    change heightB E (span E - 1) = 1 at e
    simpa only [sp, show 2 * b + 1 - 1 = 2 * b by omega] using e
  have s0 := wordHeight_succ (wordX E) (wordY E) 0
  change heightB E 1 = heightB E 0 + (wordY E 1 - wordX E 1) at s0
  have sb := wordHeight_succ (wordX E) (wordY E) (b - 1)
  rw [show b - 1 + 1 = b by omega] at sb
  change heightB E b = heightB E (b - 1) + (wordY E b - wordX E b) at sb
  have sb1 := wordHeight_succ (wordX E) (wordY E) b
  change heightB E (b + 1) = heightB E b + (wordY E (b + 1) - wordX E (b + 1)) at sb1
  have se := wordHeight_succ (wordX E) (wordY E) (2 * b - 1)
  rw [show 2 * b - 1 + 1 = 2 * b by omega] at se
  change heightB E (2 * b) = heightB E (2 * b - 1) +
    (wordY E (2 * b) - wordX E (2 * b)) at se
  have pos := cw.height_pos b (by rw [sp]; omega)
  change 0 < heightB E b at pos
  rw [front.2, h0] at s0
  rw [pre.2] at sb
  rw [post.2] at sb1
  rw [he, back.2] at se
  omega

/-- The two-letter middle head is either two neutral sites or a genuine
positive opening followed by its closing site. -/
theorem reduced_width_one_middle_cases {E : Diagram} {b : ℕ}
    (hE : IsConnectedSkew E) (sp : span E = 2 * b + 1) (b2 : 2 ≤ b)
    (front : IsCut E 1) (pre : IsCut E (b - 1))
    (post : IsCut E (b + 1)) (back : IsCut E (2 * b - 1)) :
    (wordX E b = wordY E b ∧ wordX E (b + 1) = wordY E (b + 1)) ∨
    (wordX E b = 0 ∧ wordY E b = 1 ∧
      wordX E (b + 1) = 1 ∧ wordY E (b + 1) = 0) := by
  have bits := reduced_width_one_head_bits hE sp b2 front pre post back
  have left := (closedWord_wordX_wordY hE).binary_le (k := b) (by rw [sp]; omega)
  have right := (closedWord_wordX_wordY hE).binary_le (k := b + 1) (by rw [sp]; omega)
  rcases left.1 with h1 | h1 <;> rcases left.2 with h2 | h2 <;>
    rcases right.1 with h3 | h3 <;> rcases right.2 with h4 | h4 <;> omega

/-- The real measured diagonal differences of both matched children agree.
This does not assert that either individual diagonal difference is zero. -/
theorem reduced_width_one_opposite_diagonal {F B E E' : Diagram}
    {N H b a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + 1))
    (S : ShorterLists M.coequal.turn H b 1 b Fu) :
    ent (cM M.coequal.left M.coequal.span_left) 1 (2 * b) -
        ent (cM M.coequal.left M.coequal.span_left) (b + 1) b =
      ent (cM M.coequal.right M.coequal.span_right) 1 (2 * b) -
        ent (cM M.coequal.right M.coequal.span_right) (b + 1) b := by
  have raw := reduced_two_block_overlap_raw_pair M.coequal.turn S (r := 1) (by omega) le_rfl
  have turnback : M.coequal.turn.turn.xM = M.coequal.xM := by
    have s := cM_rotate M.coequal.right M.coequal.span_right M.coequal.span_rightT
    have t := cM_rotate M.coequal.turn.right M.coequal.turn.span_right
      M.coequal.turn.span_rightT
    unfold Coequal.xM
    rw [t, s, Matrix.transpose_transpose]
  rw [turnback] at raw
  have e1 : 2 * b + 1 - 1 = 2 * b := by omega
  have e2 : b + 1 - 1 = b := by omega
  rw [e1, e2, M.coequal.ent_xM, M.coequal.ent_xM] at raw
  linear_combination -raw

/-- The concrete first missing opposite scalar is exactly what is needed to
turn the paid contrast equation into the sought individual equality. -/
theorem reduced_width_one_individual_of_opposite {F B E E' : Diagram}
    {N H b a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + 1))
    (S : ShorterLists M.coequal.turn H b 1 b Fu)
    (opposite : ent (cM M.coequal.right M.coequal.span_right) 1 (2 * b) =
      ent (cM M.coequal.right M.coequal.span_right) (b + 1) b) :
    ent (cM M.coequal.left M.coequal.span_left) 1 (2 * b) =
      ent (cM M.coequal.left M.coequal.span_left) (b + 1) b := by
  have e := reduced_width_one_opposite_diagonal (h := h) M S
  rw [opposite, sub_self] at e
  exact sub_eq_zero.mp e

/-- If the middle second site is neutral but has the opposite letter from
the first neutral site, both labeled phase-one slots vary. A third labeled
slot necessarily varies at phase zero, by the actual caps and terminal cut. -/
theorem reduced_width_one_three_varying {E : Diagram} {b : ℕ}
    (hE : IsConnectedSkew E) (sp : span E = 2 * b + 1) (b2 : 2 ≤ b)
    (front : IsCut E 1) (pre : IsCut E (b - 1))
    (post : IsCut E (b + 1)) (back : IsCut E (2 * b - 1))
    (middleNeutral : wordX E (b + 1) = wordY E (b + 1))
    (disagree : wordX E (b + 1) ≠ wordX E 1) :
    (.X, 1) ∈ diagramVariesSet E b ∧
    (.Y, 1) ∈ diagramVariesSet E b ∧
    ∃ ℓ : Label, (ℓ, 0) ∈ diagramVariesSet E b := by
  have bits := reduced_width_one_head_bits hE sp b2 front pre post back
  have dy : wordY E (b + 1) ≠ wordY E 1 := by
    rw [← middleNeutral, ← bits.1]
    exact disagree
  have modone : (b + 1) % b = 1 := by
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)]
  have modtwo : (2 * b) % b = 0 := by simp
  have memX : (.X, 1) ∈ diagramVariesSet E b := by
    refine mem_variesSet.mpr ⟨by omega, b + 1, mem_range.mpr (by rw [sp]; omega),
      1, mem_range.mpr (by rw [sp]; omega), modone, Nat.mod_eq_of_lt (by omega), ?_⟩
    simpa only [word] using disagree
  have memY : (.Y, 1) ∈ diagramVariesSet E b := by
    refine mem_variesSet.mpr ⟨by omega, b + 1, mem_range.mpr (by rw [sp]; omega),
      1, mem_range.mpr (by rw [sp]; omega), modone, Nat.mod_eq_of_lt (by omega), ?_⟩
    simpa only [word] using dy
  have binary := (closedWord_wordX_wordY hE).binary_le (k := 2 * b) (by rw [sp]; omega)
  refine ⟨memX, memY, ?_⟩
  rcases binary.1 with ex | ex
  · refine ⟨.Y, mem_variesSet.mpr ⟨by omega, 0, mem_range.mpr (by omega),
      2 * b, mem_range.mpr (by rw [sp]; omega), by simp, modtwo, ?_⟩⟩
    have ey : wordY E (2 * b) = 0 := by omega
    simp only [word, wordY_zero, ey]
    norm_num
  · refine ⟨.X, mem_variesSet.mpr ⟨by omega, 0, mem_range.mpr (by omega),
      2 * b, mem_range.mpr (by rw [sp]; omega), by simp, modtwo, ?_⟩⟩
    simp only [word, wordX_zero, ex]
    norm_num

/-- This concrete three-slot pattern is incompatible with the two-position
bound; the middle phase-one neutral bit is therefore a real missing mask
comparison, not an abstract cardinality restatement. -/
theorem reduced_width_one_neutral_gap_blocks_two_slots {E : Diagram} {b : ℕ}
    (hE : IsConnectedSkew E) (sp : span E = 2 * b + 1) (b2 : 2 ≤ b)
    (front : IsCut E 1) (pre : IsCut E (b - 1))
    (post : IsCut E (b + 1)) (back : IsCut E (2 * b - 1))
    (middleNeutral : wordX E (b + 1) = wordY E (b + 1))
    (disagree : wordX E (b + 1) ≠ wordX E 1) :
    ¬ (diagramVariesSet E b).card ≤ 2 := by
  obtain ⟨x, y, ℓ, z⟩ :=
    reduced_width_one_three_varying hE sp b2 front pre post back middleNeutral disagree
  have bound := (two_positions hE b2 (M := 2) (by omega) (by omega) sp)
  intro card
  have ordered := (bound card).1.2.1
  have xd := (ordered (.X, 1) x).2.1
  have yd := (ordered (.Y, 1) y).2.1
  have eqs := reduced_width_one_head_bits hE sp b2 front pre post back
  simp only [support] at xd yd
  omega

/-- Two truly isolated one-letter windows in the same word have identical
letters when their individual diagonal kernel scalars agree. -/
theorem reduced_width_one_singleton_inverse {E : Diagram} {L p q : ℕ}
    (hE : IsConnectedSkew E) (sp : span E = L)
    (p0 : 0 < p) (q0 : 0 < q) (pL : p < L) (qL : q < L)
    (pb : IsCut E (p - 1)) (pa : IsCut E p)
    (qb : IsCut E (q - 1)) (qa : IsCut E q)
    (scalar : ent (cM hE sp) p (L - p) = ent (cM hE sp) q (L - q)) :
    wordX E p = wordX E q ∧ wordY E p = wordY E q := by
  let w : Slab.Window hE sp (p - 1) 1 :=
    ⟨by omega, Slab.sep_of_isCut hE sp pb, by
      simpa only [show p - 1 + 1 = p by omega] using Slab.sep_of_isCut hE sp pa⟩
  let v : Slab.Window hE sp (q - 1) 1 :=
    ⟨by omega, Slab.sep_of_isCut hE sp qb, by
      simpa only [show q - 1 + 1 = q by omega] using Slab.sep_of_isCut hE sp qa⟩
  have same : Slab.wK w = Slab.wK v := by
    ext i j
    fin_cases i
    fin_cases j
    simpa only [Slab.wK, Matrix.of_apply, Fin.val_zero, Nat.add_zero,
      show p - 1 + 1 + 0 = p by omega, show q - 1 + 1 + 0 = q by omega] using scalar
  have units : Slab.CommonUnits hE hE 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have flags := Slab.masks_eq_of_wK_eq w v units same
  have yin : p ∈ boundaryY E ↔ q ∈ boundaryY E := by
    have e := Finset.ext_iff.mp flags.1 (0 : Fin 1)
    simp [Slab.wS, Slab.pos_val, show p - 1 + 1 = p by omega,
      show q - 1 + 1 = q by omega] at e
    split_ifs at e <;> simp_all
  have xin : p ∈ boundaryX E ↔ q ∈ boundaryX E := by
    have e := Finset.ext_iff.mp flags.2 (0 : Fin 1)
    simp [Slab.wP, Slab.pos_val, show p - 1 + 1 = p by omega,
      show q - 1 + 1 = q by omega, show p ≠ L by omega, show q ≠ L by omega] at e
    split_ifs at e <;> simp_all
  have binaryP := (closedWord_wordX_wordY hE).binary_le (k := p) (by rw [sp]; omega)
  have binaryQ := (closedWord_wordX_wordY hE).binary_le (k := q) (by rw [sp]; omega)
  have xiff : wordX E p = 1 ↔ wordX E q = 1 := by
    simpa [boundaryX, sp, show p < L + 1 by omega, show q < L + 1 by omega] using xin
  have yiff : wordY E p = 1 ↔ wordY E q = 1 := by
    simpa [boundaryY, sp, show p < L + 1 by omega, show q < L + 1 by omega] using yin
  constructor <;> omega

/-- In the neutral-middle branch, equality of the opposite child's two
actual scalar entries forces the target phase-one mask comparison. -/
theorem reduced_width_one_neutral_of_opposite {F B E E' : Diagram}
    {N H b a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + 1))
    (S : ShorterLists M.coequal.turn H b 1 b Fu)
    (front : IsCut E 1) (post : IsCut E (b + 1))
    (neutral : wordX E (b + 1) = wordY E (b + 1))
    (opposite : ent (cM M.coequal.right M.coequal.span_right) 1 (2 * b) =
      ent (cM M.coequal.right M.coequal.span_right) (b + 1) b) :
    wordX E (b + 1) = wordX E 1 ∧ wordY E (b + 1) = wordY E 1 := by
  have step := S.step
  have hE := M.coequal.left
  have sp := M.coequal.span_left
  have cut0 : IsCut E 0 := ⟨by rw [sp]; omega, by
    change wordHeight (wordX E) (wordY E) 0 = 1
    rw [wordHeight_zero, wordY_zero, wordX_zero]
    norm_num⟩
  have cutb : IsCut E b := ⟨by rw [sp]; omega, by
    have hs := wordHeight_succ (wordX E) (wordY E) b
    change heightB E (b + 1) = heightB E b + (wordY E (b + 1) - wordX E (b + 1)) at hs
    rw [post.2, neutral] at hs
    omega⟩
  have scalar := reduced_width_one_individual_of_opposite (h := h) M S opposite
  have read := reduced_width_one_singleton_inverse hE sp (p := 1) (q := b + 1)
    (by omega) (by omega) (by omega) (by omega)
    (by simpa using cut0) front (by simpa using cutb) post (by
      convert scalar using 1 <;> congr 1 <;> omega)
  exact ⟨read.1.symm, read.2.symm⟩

/-- For the actual matched child, the first neutral phase-one disagreement
produces three genuine varying slots and forces the specific opposite-child
diagonal difference to be nonzero. -/
theorem reduced_width_one_matched_neutral_obstruction {F B E E' : Diagram}
    {N H b a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + 1))
    (S : ShorterLists M.coequal.turn H b 1 b Fu)
    (front : IsCut E 1) (back : IsCut E (2 * b - 1))
    (privateWords : ∀ k, 1 < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k)
    (neutral : wordX E (b + 1) = wordY E (b + 1))
    (gap : wordX E (b + 1) ≠ wordX E 1) :
    (.X, 1) ∈ diagramVariesSet E b ∧
    (.Y, 1) ∈ diagramVariesSet E b ∧
    (∃ ℓ : Label, (ℓ, 0) ∈ diagramVariesSet E b) ∧
    (ent (cM M.coequal.right M.coequal.span_right) 1 (2 * b) ≠
      ent (cM M.coequal.right M.coequal.span_right) (b + 1) b) := by
  have step := S.step
  have cuts := reduced_two_block_middle_cuts_of_private M.left.connected M.left.span_eq
    (by omega) front back privateWords
  obtain ⟨x, y, z⟩ := reduced_width_one_three_varying M.left.connected M.left.span_eq
    (by omega) front cuts.1 cuts.2 back neutral gap
  refine ⟨x, y, z, ?_⟩
  intro opposite
  exact gap (reduced_width_one_neutral_of_opposite (h := h) M S front cuts.2 neutral opposite).1

end SkewExistenceAyb.Offsets
