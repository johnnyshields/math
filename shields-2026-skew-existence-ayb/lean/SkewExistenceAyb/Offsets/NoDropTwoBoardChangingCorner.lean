/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropReducedClosing
import SkewExistenceAyb.OneShort.NoDropFourHeadingInput
import SkewExistenceAyb.Offsets.RetainedSlabs
import SkewExistenceAyb.Offsets.NaturalLeafGauges
import SkewExistenceAyb.Slab.SlabCornerLemma

/-! Actual coincident-grade corner reads on the two opposed physical boards. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words

/-- A physical width-c cut-to-cut corner is zero or a negative reciprocal whose
c-derivative denominator is monic of slope one. -/
def NegativeMonicCorner (ℓ : ℕ+) (R : HField) : Prop :=
  R = 0 ∨ ∃ M : HField, dh ℓ M = 1 ∧ R = -M⁻¹

/-- Actual cut-to-cut corner classification; no private-corner uniqueness is assumed. -/
theorem negative_monic_of_actual_cuts {A : Diagram} {N i c : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = N)
    (i0 : 0 < i) (c0 : 0 < c) (fit : i + c < N)
    (before : IsCut A (i - 1)) (after : IsCut A (i + c)) :
    NegativeMonicCorner ⟨c, c0⟩ (ent (cM hA spanA) i (N - (i + c))) := by
  have cw : ClosedWord N (wordX A) (wordY A) := by
    simpa only [spanA] using closedWord_wordX_wordY hA
  rcases exists_item_of_cut cw i0 (by omega) before.2 with neutral | ⟨z, zN, item⟩
  · left
    exact cM_eq_zero_of_cut hA spanA ⟨by rw [spanA]; omega, neutral.2.2⟩
      le_rfl (by omega) (by omega)
  have iz := item.lt
  have zle : z ≤ i + c := by
    by_contra bad
    have above := item.above (i + c) (by omega) (by omega)
    have last := after.2
    change wordHeight (wordX A) (wordY A) (i + c) = 1 at last
    omega
  rcases eq_or_lt_of_le zle with eq | lt
  · right
    rw [eq] at item zN
    obtain ⟨D, I⟩ := exists_itemOf hA item (by rw [spanA]; exact zN)
    have I' : ItemOf A i c D := by simpa only [Nat.add_sub_cancel_left] using I
    refine ⟨chi I'.connected, ?_, I'.extreme hA spanA⟩
    have slope := dh_chi I'.connected (a := ⟨c, c0⟩) (by rw [I'.span_eq]; exact le_rfl)
    rw [I'.span_eq] at slope
    change dh (⟨c, c0⟩ : ℕ+) (chi I'.connected) = (if c = c then 1 else 0) at slope
    simpa only [ite_true] using slope
  · left
    have cut : IsCut A z := ⟨by rw [spanA]; exact zN, item.ret⟩
    exact cM_eq_zero_of_cut hA spanA cut (by omega) (by omega) (by omega)

/-- Every zero or negative monic reciprocal solves the same Riccati identity. -/
theorem negative_monic_corner_derivative (ℓ : ℕ+) {R : HField}
    (h : NegativeMonicCorner ℓ R) : dh ℓ R = R ^ 2 := by
  rcases h with rfl | ⟨M, slope, rfl⟩
  · rw [dh_zero]; ring
  have M0 : M ≠ 0 := by
    intro eq
    rw [eq, dh_zero] at slope
    exact zero_ne_one slope
  rw [dh_neg, ← one_div M, dh_quot ℓ M0, dh_one, slope]
  field_simp
  ring

/-- Nonzero differences of two negative reciprocal monics determine both signed
corner values. This is residue uniqueness, with no assumption on equal denominators. -/
theorem negative_monic_corner_difference_unique (ℓ : ℕ+) {a b c d : HField}
    (ha : NegativeMonicCorner ℓ a) (hb : NegativeMonicCorner ℓ b)
    (hc : NegativeMonicCorner ℓ c) (hd : NegativeMonicCorner ℓ d)
    (same : a - b = c - d) (changed : a - b ≠ 0) : a = c ∧ b = d := by
  have der := congrArg (dh ℓ) same
  simp only [dh_sub, negative_monic_corner_derivative ℓ ha,
    negative_monic_corner_derivative ℓ hb, negative_monic_corner_derivative ℓ hc,
    negative_monic_corner_derivative ℓ hd] at der
  have sums : a + b = c + d := by
    apply (mul_left_cancel₀ changed)
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = c ^ 2 - d ^ 2 := der
      _ = (c - d) * (c + d) := by ring
      _ = (a - b) * (c + d) := by rw [same]
  constructor
  · linear_combination (1 / 2 : HField) * (same + sums)
  · linear_combination (1 / 2 : HField) * (sums - same)

/-- Two actual negative monic corner values cannot cancel unless both are zero. -/
theorem negative_monic_corner_sum_zero (ℓ : ℕ+) {a b : HField}
    (ha : NegativeMonicCorner ℓ a) (hb : NegativeMonicCorner ℓ b)
    (sum : a + b = 0) : a = 0 ∧ b = 0 := by
  have db : b = -a := by linear_combination sum
  have deriv := congrArg (dh ℓ) db
  rw [negative_monic_corner_derivative ℓ hb, dh_neg,
    negative_monic_corner_derivative ℓ ha] at deriv
  rw [db] at deriv
  have sq : a ^ 2 = 0 := by linear_combination (1 / 2 : HField) * deriv
  have az : a = 0 := (mul_eq_zero.mp (by simpa only [pow_two] using sq)).elim id id
  exact ⟨az, by rw [db, az, neg_zero]⟩

/-- Opposite reads of real same-profile fitted samples have the actual signs;
the omitted grid class is never assigned a completed value. -/
theorem coincident_two_board_real_reads {F B : Diagram} {N H b c d : ℕ} [NeZero b]
    {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j) :
    ent h.turn.xM i (N - (i + c)) = Fu H i ∧
      ent h.turn.xM j (N - (j + c)) = Fu H i ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = -Fu H i ∧
      ent h.rot.swap.turn.xM j (N - (j + c)) = -Fu H i := by
  have d0 : 0 < d := by have := S.step; omega
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have db : d ≤ b := Nat.le_of_dvd b0 S.dvd
  have Hb : H < b := by have := S.step; omega
  have readi := S.lists H Hb i i0 (by omega) (by omega) (fun _ => ioff) (by omega)
  have readj := S.lists H Hb j j0 (by omega) (by omega) (fun _ => joff) (by omega)
  rw [show N + H - (H + c) - i = N - (i + c) by omega] at readi
  rw [show N + H - (H + c) - j = N - (j + c) by omega, ← same] at readj
  have signi := (four_actual_reading_signs h i (N - (i + c))).2.2.2.1
  have signj := (four_actual_reading_signs h j (N - (j + c))).2.2.2.1
  exact ⟨readi, readj, by rw [signi, readi], by rw [signj, readj]⟩

/-- Under the actual slab-corner placement contract, a changed physical corner yields
the actual owner item and all four endpoint cuts. The placement hypotheses are explicit. -/
theorem changed_physical_corner_of_slab_contract {F B : Diagram} {N c d k : ℕ}
    {h : Coequal F B N} (C : CornerPair F (rotate B) N c d)
    (units : Slab.CommonUnits C.left C.right k)
    (wideF : ∀ z a e, IsPositiveItem (wordX F) (wordY F) a e →
      a ≤ z → z + c ≤ e → c < e - a → e - a < k)
    (wideB : ∀ z a e, IsPositiveItem (wordX (rotate B)) (wordY (rotate B)) a e →
      a ≤ z → z + c ≤ e → c < e - a → e - a < k)
    {i : ℕ} (fit : i + c ≤ N)
    (changed : ent h.turn.xM i (N - (i + c)) ≠ 0) :
    d ∣ i ∧ ((∃ E, ItemOf F i c E) ∨ ∃ E, ItemOf (rotate B) i c E) ∧
      IsCut F (i - 1) ∧ IsCut F (i + c) ∧
      IsCut (rotate B) (i - 1) ∧ IsCut (rotate B) (i + c) := by
  have starts : ∀ z, z + c ≤ N →
      ent (cM C.left C.span_left) z (N - (z + c)) ≠
        ent (cM C.right C.span_right) z (N - (z + c)) → d ∣ z := by
    intro z fitz ne
    by_contra nd
    apply ne
    exact C.upper z (z + c) (by omega) fitz (by simp [nd])
  have different : ent (cM C.left C.span_left) i (N - (i + c)) ≠
      ent (cM C.right C.span_right) i (N - (i + c)) := by
    intro eq
    apply changed
    rw [h.turn.ent_xM]
    have l : C.left = h.turn.left := Subsingleton.elim _ _
    have r : C.right = h.turn.right := Subsingleton.elim _ _
    have sl : C.span_left = h.turn.span_left := Subsingleton.elim _ _
    have sr : C.span_right = h.turn.span_right := Subsingleton.elim _ _
    rw [l, r, sl, sr] at eq
    exact sub_eq_zero.mpr eq.symm
  exact (Slab.slab_corner_lemma C dvd_rfl starts units wideF wideB).1 i fit different

/-- At two genuinely cut private corners in one residue class, a nonzero common
grade-H read identifies both actual physical corner values separately. -/
theorem coincident_real_corner_residue_unique {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jFL : IsCut F (j - 1)) (jFR : IsCut F (j + c))
    (iBL : IsCut (rotate B) (i - 1)) (iBR : IsCut (rotate B) (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (changed : ent h.turn.xM i (N - (i + c)) ≠ 0) :
    ent (cM h.turn.right h.turn.span_right) i (N - (i + c)) =
      ent (cM h.turn.right h.turn.span_right) j (N - (j + c)) ∧
    ent (cM h.turn.left h.turn.span_left) i (N - (i + c)) =
      ent (cM h.turn.left h.turn.span_left) j (N - (j + c)) := by
  have reads := coincident_two_board_real_reads S H0 i0 j0 ifit jfit ioff joff same
  have eq : ent h.turn.xM i (N - (i + c)) =
      ent h.turn.xM j (N - (j + c)) := reads.1.trans reads.2.1.symm
  have iB := negative_monic_of_actual_cuts h.turn.right h.turn.span_right i0 S.width ifit iBL iBR
  have iF := negative_monic_of_actual_cuts h.turn.left h.turn.span_left i0 S.width ifit iFL iFR
  have jB := negative_monic_of_actual_cuts h.turn.right h.turn.span_right j0 S.width jfit jBL jBR
  have jF := negative_monic_of_actual_cuts h.turn.left h.turn.span_left j0 S.width jfit jFL jFR
  rw [h.turn.ent_xM, h.turn.ent_xM] at eq
  rw [h.turn.ent_xM] at changed
  exact negative_monic_corner_difference_unique ⟨c, S.width⟩ iB iF jB jF eq changed

/-- **The real changing-corner zero.** Two genuine cut-to-cut placements have
the same off-grid grade-H profile. If the F-corner really changes, the common raw
grade-H read and its opposed-board read both vanish. -/
theorem coincident_changed_corner_forces_raw_zero {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jFL : IsCut F (j - 1)) (jFR : IsCut F (j + c))
    (iBL : IsCut (rotate B) (i - 1)) (iBR : IsCut (rotate B) (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (changing : ent (cM h.left h.span_left) i (N - (i + c)) ≠
      ent (cM h.left h.span_left) j (N - (j + c))) :
    Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.turn.xM j (N - (j + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM j (N - (j + c)) = 0 := by
  have reads := coincident_two_board_real_reads S H0 i0 j0 ifit jfit ioff joff same
  have rawZero : ent h.turn.xM i (N - (i + c)) = 0 := by
    by_contra changed
    have unique := coincident_real_corner_residue_unique S H0 i0 j0 ifit jfit ioff joff
      same iFL iFR jFL jFR iBL iBR jBL jBR changed
    exact changing unique.2
  have profileZero : Fu H i = 0 := reads.1.symm.trans rawZero
  exact ⟨profileZero, rawZero, reads.2.1.trans profileZero,
    by rw [reads.2.2.1, profileZero, neg_zero],
    by rw [reads.2.2.2, profileZero, neg_zero]⟩

/-- A genuinely changed private placement under the existing natural-slab theorem
has the raw zero, provided both physical words have the actual corner endpoint cuts.
The `ShortItems` and endpoint-cut placement obligations remain explicit. -/
theorem natural_private_changed_corner_raw_zero {F B : Diagram} {N H Q b c d : ℕ}
    [NeZero b] [NeZero d] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H)
    (head : NaturalHead F N Q c b) (headRot : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) (growth : OffsetGrowth Fu H d b)
    {i j : ℕ} (wi : InWindow N b c i) (wj : InWindow N b c j)
    (same : (i : ZMod b) = j) (off : (i : ZMod b) ≠ 0)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jFL : IsCut F (j - 1)) (jFR : IsCut F (j + c))
    (iBL : IsCut (rotate B) (i - 1)) (iBR : IsCut (rotate B) (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (changing : entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j) :
    d ∣ i ∧ Fu H i = 0 ∧
      ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have opi : ¬b ∣ i := fun dv => off ((ZMod.natCast_eq_zero_iff _ _).2 dv)
  have opj : ¬b ∣ j := fun dv => off (same.trans ((ZMod.natCast_eq_zero_iff _ _).2 dv))
  have cl : (i : ZMod b) + c ≠ c := by
    intro eq
    apply off
    exact add_right_cancel (by simpa only [zero_add] using eq)
  have corner := natural_private_slab_corner h S head headRot bQ dvd room short growth S.width
    wi wj same off cl changing
  have changing' : ent (cM h.left h.span_left) i (N - (i + c)) ≠
      ent (cM h.left h.span_left) j (N - (j + c)) := by
    rw [entryAt_eq h.left h.span_left (T := c) (z := i) (by have := wi.2; omega),
      entryAt_eq h.left h.span_left (T := c) (z := j) (by have := wj.2; omega)] at changing
    exact changing
  have zero := coincident_changed_corner_forces_raw_zero S H0 (by have := wi.1; omega)
    (by have := wj.1; omega) (by have := wi.2; omega) (by have := wj.2; omega)
    opi opj same iFL iFR jFL jFR iBL iBR jBL jBR changing'
  exact ⟨corner.2, zero.1, zero.2.1, zero.2.2.2.1⟩

/-- The eight actual endpoint cuts needed to compare the same two physical
placements on F and on the genuinely turned mate. -/
def ActualTwoBoardCornerCuts (F B : Diagram) (c i j : ℕ) : Prop :=
  IsCut F (i - 1) ∧ IsCut F (i + c) ∧ IsCut F (j - 1) ∧ IsCut F (j + c) ∧
    IsCut (rotate B) (i - 1) ∧ IsCut (rotate B) (i + c) ∧
    IsCut (rotate B) (j - 1) ∧ IsCut (rotate B) (j + c)

/-- The selected reduced-pitch witness consumes a changed private corner to its
physical zero under the still-separate short-item and actual paired-cut inputs. -/
theorem selected_reduced_private_changing_zero {F B : Diagram} {m c n Q t q₀ : ℕ}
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
        NaturalHead F (m + c) Q c b ∧ NaturalHead B (m + c) Q c b ∧
        NaturalHead (rotate F) (m + c) Q c b ∧ NaturalHead (rotate B) (m + c) Q c b ∧
        (ShortItems F (b + c) → ∀ i j, InWindow (m + c) b c i → InWindow (m + c) b c j →
          (i : ZMod b) = j → (i : ZMod b) ≠ 0 → ActualTwoBoardCornerCuts F B c i j →
          entryAt h.left h.span_left c i ≠ entryAt h.left h.span_left c j →
          d ∣ i ∧ Fu (m - n) i = 0 ∧
            ent h.turn.xM i (m + c - (i + c)) = 0 ∧
            ent h.rot.swap.turn.xM i (m + c - (i + c)) = 0)) := by
  obtain ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, projected, selected⟩ :=
    selected_reduced_four_natural_heads FM OB pair c0 (by omega) lose data interior gcd
  refine ⟨X', Y', φ, d, G, b, Fu, ch, TL, bQ, ?_⟩
  intro small
  obtain ⟨S, growth, half, headF, headB, headRF, headRB⟩ := selected small
  refine ⟨S, growth, headF, headB, headRF, headRB, ?_⟩
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos bQ data.lag_pos
  have d0 : 0 < d := by have := S.step; omega
  let : NeZero b := ⟨Nat.ne_of_gt b0⟩
  let : NeZero d := ⟨Nat.ne_of_gt d0⟩
  have ble : b ≤ Q := Nat.le_of_dvd data.lag_pos bQ
  have five : 5 * Q ≤ m := by have f := TL.five; exact_mod_cast f
  have room : 2 * Q + 3 * b + c ≤ m + c := by omega
  intro short i j wi wj same off cuts changing
  obtain ⟨iFL, iFR, jFL, jFR, iBL, iBR, jBL, jBR⟩ := cuts
  exact natural_private_changed_corner_raw_zero S (by omega) headF headRF ble bQ room short growth
    wi wj same off iFL iFR jFL jFR iBL iBR jBL jBR changing

/-- The genuinely changed corner can be on the opposed physical word as well. -/
theorem coincident_changed_opposite_corner_forces_raw_zero {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jFL : IsCut F (j - 1)) (jFR : IsCut F (j + c))
    (iBL : IsCut (rotate B) (i - 1)) (iBR : IsCut (rotate B) (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (changing : ent (cM h.turn.right h.turn.span_right) i (N - (i + c)) ≠
      ent (cM h.turn.right h.turn.span_right) j (N - (j + c))) :
    Fu H i = 0 ∧ ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  have reads := coincident_two_board_real_reads S H0 i0 j0 ifit jfit ioff joff same
  have rawZero : ent h.turn.xM i (N - (i + c)) = 0 := by
    by_contra changed
    have unique := coincident_real_corner_residue_unique S H0 i0 j0 ifit jfit ioff joff
      same iFL iFR jFL jFR iBL iBR jBL jBR changed
    exact changing unique.1
  have profileZero : Fu H i = 0 := reads.1.symm.trans rawZero
  exact ⟨profileZero, rawZero, by rw [reads.2.2.1, profileZero, neg_zero]⟩

/-- A real two-board corner whose two fitted residue-mates have opposite strict
interior cuts forces the **raw** coincident-grade value to zero. -/
theorem coincident_opposite_cut_zero {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j r s : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (rB : IsCut (rotate B) r) (ir : i ≤ r) (ri : r < i + c)
    (sF : IsCut F s) (js : j ≤ s) (sj : s < j + c) :
    Fu H i = 0 ∧ ent h.turn.xM i (N - (i + c)) = 0 ∧
      ent h.rot.swap.turn.xM i (N - (i + c)) = 0 := by
  have reads := coincident_two_board_real_reads S H0 i0 j0 ifit jfit ioff joff same
  have izero : ent (cM h.turn.right h.turn.span_right) i (N - (i + c)) = 0 :=
    cM_eq_zero_of_cut h.turn.right h.turn.span_right rB ir ri (by omega)
  have jzero : ent (cM h.turn.left h.turn.span_left) j (N - (j + c)) = 0 :=
    cM_eq_zero_of_cut h.turn.left h.turn.span_left sF js sj (by omega)
  have iF := negative_monic_of_actual_cuts h.turn.left h.turn.span_left i0 S.width ifit iFL iFR
  have jB := negative_monic_of_actual_cuts h.turn.right h.turn.span_right j0 S.width jfit jBL jBR
  have equation : ent (cM h.turn.left h.turn.span_left) i (N - (i + c)) +
      ent (cM h.turn.right h.turn.span_right) j (N - (j + c)) = 0 := by
    have eq := reads.1.trans reads.2.1.symm
    rw [h.turn.ent_xM, h.turn.ent_xM, izero, jzero] at eq
    linear_combination -eq
  have zero := negative_monic_corner_sum_zero ⟨c, S.width⟩ iF jB equation
  have raw : ent h.turn.xM i (N - (i + c)) = 0 := by
    rw [h.turn.ent_xM, izero, zero.1, sub_zero]
  exact ⟨reads.1.symm.trans raw, raw, by rw [reads.2.2.1, reads.1.symm.trans raw, neg_zero]⟩

/-- Therefore a genuinely changed physical corner cannot have this opposed-cut
placement: its missing ingredient is the placement itself, not a padded zero. -/
theorem coincident_changed_excludes_opposite_cuts {F B : Diagram} {N H b c d : ℕ}
    [NeZero b] {h : Coequal F B N} {Fu : ℕ → ZMod b → HField}
    (S : ShorterLists h H b c d Fu) (H0 : 0 < H) {i j r s : ℕ}
    (i0 : 0 < i) (j0 : 0 < j) (ifit : i + c < N) (jfit : j + c < N)
    (ioff : ¬b ∣ i) (joff : ¬b ∣ j) (same : (i : ZMod b) = j)
    (iFL : IsCut F (i - 1)) (iFR : IsCut F (i + c))
    (jBL : IsCut (rotate B) (j - 1)) (jBR : IsCut (rotate B) (j + c))
    (rB : IsCut (rotate B) r) (ir : i ≤ r) (ri : r < i + c)
    (sF : IsCut F s) (js : j ≤ s) (sj : s < j + c)
    (changed : ent h.turn.xM i (N - (i + c)) ≠ 0) : False :=
  changed (coincident_opposite_cut_zero S H0 i0 j0 ifit jfit ioff joff same
    iFL iFR jBL jBR rB ir ri sF js sj).2.1

end SkewExistenceAyb.Offsets
