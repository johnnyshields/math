/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsBoardTurn
import SkewRestorationBash.Exit.CellsCarriedWords
import SkewRestorationBash.Exit.CellsZeroWords
import SkewRestorationBash.Exit.StraightHeadReflection

/-!
# The native port-erased words of the half-turn

The row and column words of the half-turned mark at ports `0` are the column and row words of the
mark at the reflected position, with the phases `(w - t, w - s)`.  Together with
`physical_board_turn_of_flags` this identifies the zero table of the half-turned read as the turn
of the zero table of the read, when the flags are the native words.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

private theorem bit_eq {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (h : a = 1 ↔ b = 1) :
    a = b := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp_all

/-- The words of the lower copy of the half-turned mark are the reflected opposite words. -/
theorem rotate_W_words {η : MarkedInner} (hη : η.IsLegalNonempty) {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x ≤ η.widthZ) :
    Xw η.rotate.W x = Yw η.W (η.widthZ - x) ∧ Yw η.rotate.W x = Xw η.W (η.widthZ - x) := by
  have hWc : IsConnectedSkew η.W := hη.nonemptyMark.2.1
  have hU : IsConnectedSkew η.upper := isConnectedSkew_translate _ hWc
  have hsU : (span η.upper : ℤ) = η.widthZ := by
    unfold MarkedInner.upper; rw [span_translate]; rfl
  have hsW : (span η.W : ℤ) = η.widthZ := rfl
  have hx1 : x ≤ (span η.upper : ℤ) := by rw [hsU]; exact h1
  have hw0 : 0 ≤ η.widthZ - x := by omega
  have hy1 : η.widthZ - x ≤ (span η.W : ℤ) := by rw [hsW]; omega
  have eX := Xw_rotate_eq_one_iff hU h0 hx1
  have eY := Yw_rotate_eq_one_iff hU h0 hx1
  rw [hsU] at eX eY
  have tr := words_translate_all hWc η.v hw0 hy1
  have uX : Xw η.upper (η.widthZ - x) = Xw η.W (η.widthZ - x) := tr.1
  have uY : Yw η.upper (η.widthZ - x) = Yw η.W (η.widthZ - x) := tr.2
  have rotW : η.rotate.W = SkewGluing.rotate η.upper := rfl
  rw [rotW]
  have hrx : x ≤ (span (SkewGluing.rotate η.upper) : ℤ) := by rw [span_rotate]; exact hx1
  refine ⟨bit_eq (Xw_bit (isConnectedSkew_rotate hU) h0 hrx) (Yw_bit hWc hw0 hy1) ?_,
    bit_eq (Yw_bit (isConnectedSkew_rotate hU) h0 hrx) (Xw_bit hWc hw0 hy1) ?_⟩
  · rw [eX, uY]
  · rw [eY, uX]

/-- The port-erased native words of the half-turned mark, at the phases `(w - t, w - s)`, are the
opposite native words of the mark at the reflected position.  In the two mixed cases the phases
are distinct, which is part of legality. -/
theorem rotate_native_words {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hst : (η.case = .c ∨ η.case = .d) → s ≠ t) (c : ℤ) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ η.widthZ) :
    nativeGridRowWord η.rotate (η.widthZ - t) (η.widthZ - s) x c c =
        nativeGridColWord η s t (η.widthZ - x) c c ∧
      nativeGridColWord η.rotate (η.widthZ - t) (η.widthZ - s) x c c =
        nativeGridRowWord η s t (η.widthZ - x) c c := by
  obtain ⟨e1, e2⟩ := rotate_W_words hη h0 h1
  unfold nativeGridRowWord nativeGridColWord
  rw [MarkedInner.rotate_case, e1, e2]
  have hc := hst
  cases hcase : η.case <;> simp only [hcase, AttachCase.rotate] at hc ⊢ <;>
    refine ⟨?_, ?_⟩ <;>
    first | trivial | (split_ifs <;> first | rfl | (exfalso; omega) |
      (exfalso; exact hc (by simp) (by omega)))


/-- The zero tables of the two directions have reversed opposite flags. -/
theorem zero_flags_rev_of_native {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hst : (η.case = .c ∨ η.case = .d) → s ≠ t) {w : ℕ} (hw : η.width = w) (N R : H8NativeRead w)
    (hN : NativeZeroTable η s t N)
    (hR : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) R) :
    (∀ i : Fin (w + 1), i ∈ R.zero.rows ↔ i.rev ∈ N.zero.cols) ∧
    (∀ i : Fin (w + 1), i ∈ R.zero.cols ↔ i.rev ∈ N.zero.rows) := by
  subst hw
  have key (i : Fin (η.width + 1)) :
      nativeGridRowWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 0 0 =
        nativeGridColWord η s t ((i.rev : Fin (η.width + 1)) : ℤ) 0 0 ∧
      nativeGridColWord η.rotate (η.widthZ - t) (η.widthZ - s) i.val 0 0 =
        nativeGridRowWord η s t ((i.rev : Fin (η.width + 1)) : ℤ) 0 0 := by
    have e := rotate_native_words hη hst 0 (x := i.val) (Int.natCast_nonneg _)
      (by
        have := Nat.le_of_lt_succ i.isLt
        change (i.val : ℤ) ≤ (η.width : ℤ)
        exact_mod_cast this)
    have hv : ((i.rev : Fin (η.width + 1)) : ℤ) = η.widthZ - i.val := by
      simp only [Fin.val_rev, MarkedInner.widthZ]; push_cast; omega
    rw [hv]; exact e
  exact ⟨fun i => by rw [(hR i).1, (hN i.rev).2, (key i).1],
    fun i => by rw [(hR i).2, (hN i.rev).1, (key i).2]⟩

/-- The one table of a native read is the native table of `ω` at ports `1`. -/
def NativeOneTable (ω : MarkedInner) (s t : ℤ) {w : ℕ} (N : H8NativeRead w) : Prop :=
  ∀ i : Fin (w + 1),
    (i ∈ N.one.rows ↔ nativeGridRowWord ω s t i.val 1 1 = 1) ∧
    (i ∈ N.one.cols ↔ nativeGridColWord ω s t i.val 1 1 = 1)

/-- The zero boards of the two directions are half-turns of each other when each is the native
zero table of its mark. -/
theorem zero_boards_turn_of_native {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hst : (η.case = .c ∨ η.case = .d) → s ≠ t) {w : ℕ} (hw : η.width = w) (N R : H8NativeRead w)
    (hN : NativeZeroTable η s t N)
    (hR : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) R) :
    ordinaryCapTurn R.zero.physicalInverse = N.zero.physicalInverse := by
  subst hw
  apply physical_board_turn_of_flags
  · intro i
    have e := rotate_native_words hη hst 0 (x := i.val) (Int.natCast_nonneg _)
      (by
        have := Nat.le_of_lt_succ i.isLt
        change (i.val : ℤ) ≤ (η.width : ℤ)
        exact_mod_cast this)
    have hv : ((i.rev : Fin (η.width + 1)) : ℤ) = η.widthZ - i.val := by
      simp only [Fin.val_rev, MarkedInner.widthZ]; push_cast; omega
    rw [(hR i).1, (hN i.rev).2, hv, e.1]
  · intro i
    have e := rotate_native_words hη hst 0 (x := i.val) (Int.natCast_nonneg _)
      (by
        have := Nat.le_of_lt_succ i.isLt
        change (i.val : ℤ) ≤ (η.width : ℤ)
        exact_mod_cast this)
    have hv : ((i.rev : Fin (η.width + 1)) : ℤ) = η.widthZ - i.val := by
      simp only [Fin.val_rev, MarkedInner.widthZ]; push_cast; omega
    rw [(hR i).2, (hN i.rev).1, hv, e.2]

/-- The one boards of the two directions are half-turns of each other when each is the native one
table of its mark. -/
theorem one_boards_turn_of_native {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hst : (η.case = .c ∨ η.case = .d) → s ≠ t) {w : ℕ} (hw : η.width = w) (N R : H8NativeRead w)
    (hN : NativeOneTable η s t N)
    (hR : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) R) :
    ordinaryCapTurn R.one.physicalInverse = N.one.physicalInverse := by
  subst hw
  apply physical_board_turn_of_flags
  · intro i
    have e := rotate_native_words hη hst 1 (x := i.val) (Int.natCast_nonneg _)
      (by
        have := Nat.le_of_lt_succ i.isLt
        change (i.val : ℤ) ≤ (η.width : ℤ)
        exact_mod_cast this)
    have hv : ((i.rev : Fin (η.width + 1)) : ℤ) = η.widthZ - i.val := by
      simp only [Fin.val_rev, MarkedInner.widthZ]; push_cast; omega
    rw [(hR i).1, (hN i.rev).2, hv, e.1]
  · intro i
    have e := rotate_native_words hη hst 1 (x := i.val) (Int.natCast_nonneg _)
      (by
        have := Nat.le_of_lt_succ i.isLt
        change (i.val : ℤ) ≤ (η.width : ℤ)
        exact_mod_cast this)
    have hv : ((i.rev : Fin (η.width + 1)) : ℤ) = η.widthZ - i.val := by
      simp only [Fin.val_rev, MarkedInner.widthZ]; push_cast; omega
    rw [(hR i).2, (hN i.rev).1, hv, e.2]

/-- The phases of a mixed mark are distinct (`t < s`), so the hypothesis of the turn theorems holds
for every legal nonempty mark. -/
theorem phases_ne_of_mixed {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) : (η.case = .c ∨ η.case = .d) → s ≠ t :=
  fun h => (hη.phases_lt h hph).ne'

end SkewRestorationBash
