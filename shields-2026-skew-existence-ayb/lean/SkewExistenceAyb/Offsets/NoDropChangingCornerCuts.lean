/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropTwoBoardChangingCorner
import SkewExistenceAyb.Slab.Cuts

/-! Real free-slab endpoint cuts for changing corners. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Top
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal SkewExistenceAyb.OneShort
  SkewGluing SkewRestorationClock.Words Matrix

/-- The four boundaries of two real slabs are not crossed by a width-`b+c` item. -/
def FreeTwoSlabBoundaries (A : Diagram) (N b c s s' : ℕ) : Prop :=
  ∀ k, k = s ∨ k = s + (b - c - 1) ∨ k = s' ∨ k = s' + (b - c - 1) →
    ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬IsPositiveItem (wordX A) (wordY A) a (a + (b + c))

/-- The genuinely opposed turned-and-swapped board has the negated physical lists.
The table identity is checked pointwise, not inferred from completed classes. -/
theorem shorter_lists_rotated_swapped {F B : Diagram} {N H b c d : ℕ}
    (h : Coequal F B N) {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) :
    ShorterLists h.rot.swap H b c d (fun u r => -Fu u r) := by
  have Srot := shorter_lists_rot h S
  have same : ∀ i j, ent h.rot.swap.turn.xM i j = ent h.rot.turn.xM i j := by
    intro i j
    have signs := four_actual_reading_signs h i j
    exact signs.2.2.2.1.trans signs.2.2.2.2.2.symm
  exact { Srot with
    reach := fun i j lt => by rw [same]; exact Srot.reach i j lt
    lists := fun u ub i i0 ui iN off le => by rw [same]; exact Srot.lists u ub i i0 ui iN off le }

/-- Same-profile real coincident-grade samples equate the changes on the two
physical headings; they do not equate their individual corner values. -/
theorem coincident_fitted_corner_change_eq {F B : Diagram} {N H b c d : ℕ} [NeZero b]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j) :
    ent (cM h.left h.span_left) i (N - (i + c)) -
        ent (cM h.left h.span_left) j (N - (j + c)) =
      ent (cM h.turn.right h.turn.span_right) i (N - (i + c)) -
        ent (cM h.turn.right h.turn.span_right) j (N - (j + c)) := by
  have reads := coincident_two_board_real_reads S H0 i0 j0 ifit jfit ioff joff same
  have diff := reads.1.trans reads.2.1.symm
  rw [h.turn.ent_xM, h.turn.ent_xM] at diff
  have eqF : h.left = h.turn.left := Subsingleton.elim _ _
  have eqFS : h.span_left = h.turn.span_left := Subsingleton.elim _ _
  rw [eqF, eqFS]
  linear_combination -diff

/-- A changed corner between two genuine free slabs forces both endpoint cuts on
both placements of that physical heading. -/
theorem natural_free_changed_corner_cuts {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {s s' : ℕ} (ph : (s : ZMod b) = c) (ph' : (s' : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N) (fit' : s' + (b - c - 1) + c < N)
    (free : FreeTwoSlabBoundaries F N b c s s')
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (changed : entryAt h.left h.span_left c (s + 1 + x.val) ≠
      entryAt h.left h.span_left c (s' + 1 + x.val)) :
    d ∣ c + 1 + x.val ∧
      IsCut F (s + x.val) ∧ IsCut F (s + 1 + x.val + c) ∧
      IsCut F (s' + x.val) ∧ IsCut F (s' + 1 + x.val + c) := by
  have step := S.step
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have db := Nat.le_of_dvd b0 S.dvd
  have cd : c < d := by omega
  obtain ⟨w, w', vis⟩ := natural_free_slab_corners h S head headRot bQ dvd room short growth
    ph ph' fit fit' free
  have cuts := natural_free_slab_cuts h S head headRot bQ dvd room short growth ph fit
    (fun k e => free k (e.imp id Or.inl))
  have cuts' := natural_free_slab_cuts h S head headRot bQ dvd room short growth ph' fit'
    (fun k e => free k (Or.inr (Or.inr e)))
  let y : Fin (b - c - 1) := ⟨x.val + c, xc⟩
  have xy : y.val = x.val + c := rfl
  have xyOrd : x ≤ y := by change x.val ≤ y.val; omega
  have ne : Slab.wK w x y ≠ Slab.wK w' x y := by
    intro equal
    apply changed
    rw [entryAt_eq h.left h.span_left (by have := fit; omega),
      entryAt_eq h.left h.span_left (by have := fit'; omega)]
    simpa only [Slab.wK, Matrix.of_apply, xy, Nat.add_assoc] using equal
  have nonzero : (Slab.wK w - Slab.wK w') x y ≠ 0 := by
    rw [Matrix.sub_apply, sub_ne_zero]
    exact ne
  have grid := (vis x y xyOrd nonzero).2
  have rev : Slab.CornersOnly w' w c d (c + 1) := by
    intro i j ij nz
    apply vis i j ij
    rw [Matrix.sub_apply, sub_ne_zero] at nz ⊢
    exact nz.symm
  have self : Slab.CornersOnly w w c d (c + 1) := by
    intro i j ij nz
    exact (nz (by simp)).elim
  have self' : Slab.CornersOnly w' w' c d (c + 1) := by
    intro i j ij nz
    exact (nz (by simp)).elim
  let U : Slab.CommonUnits h.left h.left (b - c - 1) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have first := Slab.corner_cuts w w' U cd vis cuts.1 cuts.2 cuts'.1 cuts'.2 xy grid ne
    w self rev cuts.1 cuts.2
  have second := Slab.corner_cuts w w' U cd vis cuts.1 cuts.2 cuts'.1 cuts'.2 xy grid ne
    w' vis self' cuts'.1 cuts'.2
  exact ⟨grid, by simpa using first.1, by simpa [xy, Nat.add_assoc] using first.2,
    by simpa using second.1, by simpa [xy, Nat.add_assoc] using second.2⟩

/-- Two genuinely free pairs, one on each actual heading, supply all eight physical
endpoint cuts. The grade-H profile transfers a nonzero *difference*, not equality
of the individual corner entries. -/
theorem two_free_headings_changing_corner {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    {s s' : ℕ} (ph : (s : ZMod b) = c) (ph' : (s' : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N) (fit' : s' + (b - c - 1) + c < N)
    (freeF : FreeTwoSlabBoundaries F N b c s s')
    (freeRB : FreeTwoSlabBoundaries (rotate B) N b c s s')
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (wi : InWindow N b c (s + 1 + x.val))
    (wj : InWindow N b c (s' + 1 + x.val))
    (changed : entryAt h.left h.span_left c (s + 1 + x.val) ≠
      entryAt h.left h.span_left c (s' + 1 + x.val)) :
    let i := s + 1 + x.val
    let j := s' + 1 + x.val
    ActualTwoBoardCornerCuts F B c i j ∧
      d ∣ c + 1 + x.val ∧ Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  dsimp only
  let i := s + 1 + x.val
  let j := s' + 1 + x.val
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have db := Nat.le_of_dvd b0 S.dvd
  have cx : 0 < c + 1 + x.val ∧ c + 1 + x.val < b := by have := x.isLt; omega
  have same : (i : ZMod b) = j := by
    dsimp [i, j]
    simp only [Nat.cast_add, Nat.cast_one, ph, ph']
  have off : (i : ZMod b) ≠ 0 := by
    have nonzero : ((c + 1 + x.val : ℕ) : ZMod b) ≠ 0 := by
      intro eq
      have div := (ZMod.natCast_eq_zero_iff _ _).1 eq
      have := Nat.le_of_dvd cx.1 div
      omega
    intro eq
    apply nonzero
    simpa only [i, Nat.cast_add, Nat.cast_one, ph] using eq
  have opi : ¬b ∣ i := fun dv => off ((ZMod.natCast_eq_zero_iff _ _).2 dv)
  have opj : ¬b ∣ j := fun dv => off (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have diff := coincident_fitted_corner_change_eq S H0 (i := i) (j := j)
    (by have := wi.1; omega) (by have := wj.1; omega)
    (by have := wi.2; omega) (by have := wj.2; omega) opi opj same
  have changedB : entryAt h.rot.swap.left h.rot.swap.span_left c i ≠
      entryAt h.rot.swap.left h.rot.swap.span_left c j := by
    intro eq
    rw [entryAt_eq h.rot.swap.left h.rot.swap.span_left (by have := wi.2; omega),
      entryAt_eq h.rot.swap.left h.rot.swap.span_left (by have := wj.2; omega)] at eq
    have eqL : h.rot.swap.left = h.turn.right := Subsingleton.elim _ _
    have eqS : h.rot.swap.span_left = h.turn.span_right := Subsingleton.elim _ _
    rw [eqL, eqS] at eq
    apply changed
    rw [entryAt_eq h.left h.span_left (by have := wi.2; omega),
      entryAt_eq h.left h.span_left (by have := wj.2; omega)]
    linear_combination diff + eq
  have CF := natural_free_changed_corner_cuts S headF headRF bQ dvd room shortF growth
    ph ph' fit fit' freeF x xc changed
  have headRRB : NaturalHead (rotate (rotate B)) N Q c b := by simpa only [rotate_rotate] using headB
  have CR := natural_free_changed_corner_cuts (h := h.rot.swap) (shorter_lists_rotated_swapped h S)
    headRB headRRB bQ dvd room shortRB (offsetGrowth_neg growth) ph ph' fit fit' freeRB x xc changedB
  have allCuts : ActualTwoBoardCornerCuts F B c i j := by
    dsimp [ActualTwoBoardCornerCuts, i, j]
    refine ⟨?_, CF.2.2.1, ?_, CF.2.2.2.2, ?_, CR.2.2.1, ?_, CR.2.2.2.2⟩
    · simpa only [show s + 1 + x.val - 1 = s + x.val by omega] using CF.2.1
    · simpa only [show s' + 1 + x.val - 1 = s' + x.val by omega] using CF.2.2.2.1
    · simpa only [show s + 1 + x.val - 1 = s + x.val by omega] using CR.2.1
    · simpa only [show s' + 1 + x.val - 1 = s' + x.val by omega] using CR.2.2.2.1
  obtain ⟨iFL, iFR, jFL, jFR, iBL, iBR, jBL, jBR⟩ := allCuts
  have changeRaw : ent (cM h.left h.span_left) i (N - (i + c)) ≠
      ent (cM h.left h.span_left) j (N - (j + c)) := by
    rw [entryAt_eq h.left h.span_left (by have := wi.2; omega),
      entryAt_eq h.left h.span_left (by have := wj.2; omega)] at changed
    exact changed
  have zeros := coincident_changed_corner_forces_raw_zero S H0
    (by have := wi.1; omega) (by have := wj.1; omega)
    (by have := wi.2; omega) (by have := wj.2; omega) opi opj same
    iFL iFR jFL jFR iBL iBR jBL jBR changeRaw
  exact ⟨⟨iFL, iFR, jFL, jFR, iBL, iBR, jBL, jBR⟩, CF.1, zeros.1, zeros.2.1, zeros.2.2.2.1⟩

/-- The adjacent b-translate case uses the literal two fitted slabs on each word,
not an auxiliary cropped comparison. -/
theorem adjacent_free_headings_changing_corner {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (headF : NaturalHead F N Q c b) (headRF : NaturalHead (rotate F) N Q c b)
    (headB : NaturalHead B N Q c b) (headRB : NaturalHead (rotate B) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (shortF : ShortItems F (b + c)) (shortRB : ShortItems (rotate B) (b + c))
    (growth : OffsetGrowth Fu H d b)
    {s : ℕ} (ph : (s : ZMod b) = c)
    (fit : s + (b - c - 1) + c < N)
    (fit' : (s + b) + (b - c - 1) + c < N)
    (freeF : FreeTwoSlabBoundaries F N b c s (s + b))
    (freeRB : FreeTwoSlabBoundaries (rotate B) N b c s (s + b))
    (x : Fin (b - c - 1)) (xc : x.val + c < b - c - 1)
    (wi : InWindow N b c (s + 1 + x.val))
    (wj : InWindow N b c (s + b + 1 + x.val))
    (changed : entryAt h.left h.span_left c (s + 1 + x.val) ≠
      entryAt h.left h.span_left c (s + b + 1 + x.val)) :
    let i := s + 1 + x.val
    let j := s + b + 1 + x.val
    ActualTwoBoardCornerCuts F B c i j ∧
      d ∣ c + 1 + x.val ∧ Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  have ph' : ((s + b : ℕ) : ZMod b) = c := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ph]
  exact two_free_headings_changing_corner S H0 headF headRF headB headRB bQ dvd room shortF shortRB
    growth ph ph' fit fit' freeF freeRB x xc wi wj changed

/-- The actual selected reduced-pitch data consume any genuinely fitted adjacent
pair of free slabs on both headings; no global shortness or freeness is asserted. -/
theorem selected_reduced_adjacent_free_changing_zero {F B : Diagram} {m c n Q t q₀ : ℕ}
    {h : Coequal F B (m + c)}
    (FM : FirstMarkBelow (m + c)) (OB : OrientedBelow (m + c))
    (pair : IsNonrotationPair F B) (c0 : 0 < c) (nm : n < m) (lose : TwoReadingsLose F B)
    (data : Entry h m n Q t Q q₀)
    (interior : ∃ a, Q < a ∧ a < m - Q ∧ diagList (ent h.xM) m a ≠ 0)
    (gcd : AddSubgroup.closure (Function.support (intList (diagList (ent h.xM) m))) =
      AddSubgroup.zmultiples (Q : ℤ)) :
    ∃ (X' Y' : ℕ → ℕ → HField) (φ : PowerSeries HField) (d : ℕ) (G : ℤ → HField)
      (b : ℕ) (Fu : ℕ → ZMod b → HField),
      Changed (ent h.xM) (ent h.turn.xM) X' Y' ∧
      TopLists (m : ℤ) Q d ((m - n : ℕ) : ℤ) Q G
        (boxX X' m φ) (boxY Y' m φ (m - n)) ∧ b ∣ Q ∧
      (b < Q → ShorterLists h (m - n) b c d Fu ∧ OffsetGrowth Fu (m - n) d b ∧
        ∀ (s : ℕ), (s : ZMod b) = c →
          s + (b - c - 1) + c < m + c → s + b + (b - c - 1) + c < m + c →
          ShortItems F (b + c) → ShortItems (rotate B) (b + c) →
          FreeTwoSlabBoundaries F (m + c) b c s (s + b) →
          FreeTwoSlabBoundaries (rotate B) (m + c) b c s (s + b) →
          ∀ (x : Fin (b - c - 1)), x.val + c < b - c - 1 →
            InWindow (m + c) b c (s + 1 + x.val) →
            InWindow (m + c) b c (s + b + 1 + x.val) →
            entryAt h.left h.span_left c (s + 1 + x.val) ≠
              entryAt h.left h.span_left c (s + b + 1 + x.val) →
            ActualTwoBoardCornerCuts F B c (s + 1 + x.val) (s + b + 1 + x.val) ∧
              d ∣ c + 1 + x.val ∧ Fu (m - n) (s + 1 + x.val) = 0 ∧
              ent h.turn.xM (s + 1 + x.val) (m + c - (s + 1 + x.val + c)) = 0) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 (by omega) lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  refine ⟨S, growth, ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have d0 : 0 < d := by have := S.step; omega
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  let : NeZero d := ⟨Nat.ne_of_gt d0⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  have room : 2 * Q + 3 * b + c ≤ m + c := by omega
  intro s ph fit fit' shortF shortRB freeF freeRB x xc wi wj changed
  have result := adjacent_free_headings_changing_corner S (by omega) headF headRF headB headRB
    ble bQ room shortF shortRB growth ph fit fit' freeF freeRB x xc wi wj changed
  refine ⟨result.1, result.2.1, ?_, result.2.2.2.1⟩
  simpa only [Nat.cast_add, Nat.cast_one] using result.2.2.1

end SkewExistenceAyb.Offsets
