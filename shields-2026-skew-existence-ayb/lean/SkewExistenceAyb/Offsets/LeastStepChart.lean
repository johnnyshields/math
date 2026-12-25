/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NaturalLeafSlabs
import SkewExistenceAyb.Offsets.RetainedHeads
import SkewRestorationClock.Words.Score

/-!
# The natural-head chart at the least step, with leaves

At `d=b` each slab is either a genuine free window or the sole intrinsic slab of an aligned
leaf. An interior head is either free and bounded by the head flags, or is an actual end-mask
of one such leaf. This is the leaf-inclusive least-step case of `lem:two-offsets`.
-/

namespace SkewExistenceAyb.Offsets

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.Placements

variable {F G E : Diagram} {N b c H Q a : ℕ} [NeZero b] {Fu : ℕ → ZMod b → HField}

omit [NeZero b] in
/-- In a private slab the only aligned leaf straddling a position is the leaf starting at
that slab's own opening. -/
private theorem leaf_position {i k a : ℕ} (ab : b ∣ a)
    (lo : i * b + c ≤ k) (hi : k < i * b + b) (ak : a ≤ k) (kz : k < a + (b + c)) :
    a = i * b := by
  obtain ⟨j, rfl⟩ := ab
  rw [Nat.mul_comm b j] at ak kz ⊢
  congr 1
  by_contra different
  rcases lt_or_gt_of_ne different with ji | ij
  · have le := Nat.mul_le_mul_right b ji
    rw [Nat.succ_mul] at le
    omega
  · have le := Nat.mul_le_mul_right b ij
    rw [Nat.succ_mul] at le
    omega

private theorem masks_of_words (h : Coequal F G N) {p q : ℕ}
    (pn : p + c ≤ N) (qn : q + c ≤ N)
    (e : ∀ i ≤ c, wordX F (p + i) = wordX F (q + i) ∧ wordY F (p + i) = wordY F (q + i)) :
    Caps.labels F p c = Caps.labels F q c := by
  apply Caps.labels_eq_iff.mpr
  intro i ic
  have f := e i ic
  have pe : p + i < N + 1 := by omega
  have qe : q + i < N + 1 := by omega
  simp only [boundaryY, boundaryX, mem_filter, mem_range, h.span_left, pe, qe, true_and, f.1, f.2,
    and_self]

/-- A leaf beginning at a head gives that head the initial mask; the head at its far end has
exactly the terminal mask. -/
private theorem natural_leaf_end_masks (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (I : ItemOf F a (b + c) E) (pos : IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) :
    Caps.labels F a c = Caps.labels F 0 c ∧ Caps.labels F (a + b) c = Caps.labels F (N - c) c := by
  have inside := h.span_left ▸ I.lt_span
  have root := h.span_left
  have root' := h.span_leftT
  have spE := I.span_eq
  obtain ⟨ini, last, -, -⟩ := leaf_calibrated_heads h S I pos
    ⟨by rw [root]; omega, head.initial_cut⟩ ⟨by rw [root']; omega, head'.initial_cut⟩
  refine ⟨masks_of_words h (by omega) (by omega) ?_, masks_of_words h (by omega) (by omega) ?_⟩
  · intro i ic
    obtain ⟨hx, hy⟩ := ini i ic
    rw [I.wordX_eq i (by omega)] at hx
    rw [I.wordY_eq i (by omega)] at hy
    simpa only [zero_add] using And.intro hx hy
  · intro i ic
    obtain ⟨hy, hx⟩ := last (c - i) (by omega)
    have xE : c - i ≤ span E := by omega
    have xF : c - i ≤ span F := by omega
    rw [wordX_rotate I.connected xE, wordX_rotate h.left xF] at hy
    rw [wordY_rotate I.connected xE, wordY_rotate h.left xF] at hx
    rw [spE, root, show b + c - (c - i) = b + i by omega,
      show N - (c - i) = N - c + i by omega] at hx hy
    rw [I.wordY_eq _ (by omega)] at hy
    rw [I.wordX_eq _ (by omega)] at hx
    simpa only [Nat.add_assoc] using And.intro hx hy

/-- A boundary phase outside spanning leaves is a true cut. Select a physical reference
on the appropriate end, with room for a whole crossing. -/
private theorem cut_of_no_crossing_leaf (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) {k : ℕ} (fit : k + c < N)
    (phase : (k : ZMod b) = c ∨ ((k + 1 : ℕ) : ZMod b) = 0)
    (free : ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))) : IsCut F k := by
  have q0 := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  rcases phase with after | before
  · exact natural_cut_of_free_boundary h S head head' bQ dvd room short OffsetGrowth.base fit
      (R := Q + c) ⟨by rw [h.span_left]; omega, head.cut_after⟩
      (by omega) (by omega) (by omega) (by rw [Nat.cast_add, q0, zero_add, after])
      (Or.inl after) free
  · let R := N - 1 - (Q + c)
    have sp := h.span_left
    have Sp := h.span_leftT
    have cut : IsCut F R := by
      refine ⟨by rw [sp]; dsimp [R]; omega, ?_⟩
      have h' := head'.cut_after
      rwa [Induction.heightB_rotate h.left (by rw [sp]; omega), sp] at h'
    have rp : ((R + 1 : ℕ) : ZMod b) = 0 := by
      rw [show R + 1 = N - c - Q by dsimp [R]; omega,
        ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_sub S.span.2 dvd
    rw [Nat.cast_add, Nat.cast_one] at before rp
    have same : (k : ZMod b) = R := add_right_cancel (before.trans rp.symm)
    exact natural_cut_of_free_boundary h S head head' bQ dvd room short OffsetGrowth.base fit cut
      (by dsimp [R]; omega) (by dsimp [R]; omega) (by dsimp [R]; omega) same
      (Or.inr (by rwa [Nat.cast_add, Nat.cast_one])) free

private theorem ordered_bits (h : Coequal F G N) {p q i : ℕ} (pn : p + i ≤ N) (qn : q + i ≤ N)
    (ic : i ≤ c) (inc : Caps.labels F p c ⊆ Caps.labels F q c) :
    wordY F (p + i) ≤ wordY F (q + i) ∧ wordX F (q + i) ≤ wordX F (p + i) := by
  have hp : p + i < span F + 1 := by rw [h.span_left]; omega
  have hq : q + i < span F + 1 := by rw [h.span_left]; omega
  have yimp : wordY F (p + i) = 1 → wordY F (q + i) = 1 := by
    intro y
    have z := (Caps.mem_labels_true.mp (inc (Caps.mem_labels_true.mpr
      ⟨ic, mem_filter.mpr ⟨mem_range.mpr hp, y⟩⟩))).2
    exact (mem_filter.mp z).2
  have ximp : wordX F (q + i) = 1 → wordX F (p + i) = 1 := by
    intro x
    by_contra nx
    have z := (Caps.mem_labels_false.mp (inc (Caps.mem_labels_false.mpr
      ⟨ic, fun z => nx (mem_filter.mp z).2⟩))).2
    exact z (mem_filter.mpr ⟨mem_range.mpr hq, x⟩)
  obtain ⟨px, py⟩ := (closedWord_wordX_wordY h.left).binary_le (h.span_left ▸ pn)
  obtain ⟨qx, qy⟩ := (closedWord_wordX_wordY h.left).binary_le (h.span_left ▸ qn)
  constructor
  · rcases py with py | py
    · rcases qy with qy | qy <;> omega
    · rw [py, yimp py]
  · rcases qx with qx | qx
    · rcases px with px | px <;> omega
    · rw [qx, ximp qx]

/-- **The least-step natural-head wing of `lem:two-offsets`** in short-item scope, including
width-`(b+c)` leaves. The period and width are read from the chart of the actual word. -/
theorem natural_chart_least_step (h : Coequal F G N) (S : ShorterLists h H b c b Fu)
    (head : NaturalHead F N Q c b) (head' : NaturalHead (rotate F) N Q c b)
    (bQ : b ≤ Q) (dvd : b ∣ Q) (room : 2 * Q + 3 * b + c ≤ N)
    (short : ShortItems F (b + c)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = b ∧ χ.ω.width = c := by
  classical
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have step := S.step
  have cb : c < b := by omega
  have hb : 2 ≤ b := by omega
  have sp := h.span_left
  have sp' := h.span_leftT
  obtain ⟨m, hm⟩ := S.span.2
  have eN : N = m * b + c := by rw [Nat.mul_comm]; omega
  have m2 : 2 ≤ m := by
    by_contra! bad
    have le := Nat.mul_le_mul_right b (show m ≤ 1 by omega)
    rw [one_mul] at le
    omega
  have advance : ∀ i < m, i * b + b ≤ m * b := by
    intro i im
    have le := Nat.mul_le_mul_right b im
    rwa [Nat.succ_mul] at le
  have c₁ : IsCut F c := ⟨by rw [sp]; omega, head.initial_cut⟩
  have c₂ : IsCut (rotate F) c := ⟨by rw [sp']; omega, head'.initial_cut⟩
  have last : heightB F (m * b - 1) = 1 := by
    have z := head'.initial_cut
    rw [Induction.heightB_rotate h.left (by rw [sp]; omega), sp,
      show N - 1 - c = m * b - 1 by omega] at z
    exact z
  have bpos : 0 < Q := by omega
  have boundQ : Caps.labels F (N - c) c ⊆ Caps.labels F 0 c := by
    have bef : IsCut F (Q - 1) := ⟨by rw [sp]; omega, head.cut_before⟩
    have aft : IsCut F (Q + c) := ⟨by rw [sp]; omega, head.cut_after⟩
    exact (natural_head_lower_bound h S head head' bQ dvd room short OffsetGrowth.base bQ dvd
      (by omega) bef aft).trans (natural_head_upper_bound h S head head' bQ dvd room short
      OffsetGrowth.base bQ dvd (by omega) bef aft)
  let Leaf := fun a => a + (b + c) < N ∧ IsPositiveItem (wordX F) (wordY F) a (a + (b + c))
  let Cross := fun k => ∃ a, Leaf a ∧ a ≤ k ∧ k < a + (b + c)
  have item : ∀ a, Leaf a → ∃ E : Diagram, ItemOf F a (b + c) E := by
    intro a ha
    obtain ⟨E, I⟩ := exists_itemOf h.left ha.2 (by rw [sp]; exact ha.1)
    rw [Nat.add_sub_cancel_left] at I
    exact ⟨E, I⟩
  have at_slab : ∀ i k, i * b + c ≤ k → k < i * b + b → Cross k → Leaf (i * b) := by
    rintro i k low high ⟨a, ha, ak, kfit⟩
    obtain ⟨E, I⟩ := item a ha
    have ae := leaf_position (leaf_calibration h S I ha.2).1 low high ak kfit
    exact ae ▸ ha
  have free : ∀ k, ¬Cross k → ∀ a, a + (b + c) < N → a ≤ k → k < a + (b + c) →
      ¬ IsPositiveItem (wordX F) (wordY F) a (a + (b + c)) :=
    fun k no a al ak ka ip => no ⟨a, ⟨al, ip⟩, ak, ka⟩
  have basephase : ∀ i, ((i * b + c : ℕ) : ZMod b) = c := fun i => by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have endphase : ∀ i, 0 < i → ((i * b - 1 + 1 : ℕ) : ZMod b) = 0 := fun i hi => by
    have ib := Nat.le_mul_of_pos_left b hi
    rw [Nat.sub_add_cancel (by omega), Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have head_bounds : ∀ i, 0 < i → i < m → Caps.labels F (N - c) c ⊆ Caps.labels F (i * b) c ∧
      Caps.labels F (i * b) c ⊆ Caps.labels F 0 c := by
    intro i i0 im
    have ib := Nat.le_mul_of_pos_left b i0
    have ineq := advance i im
    have pi : b ∣ i * b := dvd_mul_left b i
    by_cases within : Cross (i * b + c)
    · have leaf := at_slab i (i * b + c) (by omega) (by omega) within
      obtain ⟨E, I⟩ := item _ leaf
      have e := (natural_leaf_end_masks h S head head' I leaf.2).1
      rw [e]
      exact ⟨boundQ, Subset.rfl⟩
    by_cases within' : Cross (i * b - 1)
    · have e : (i - 1) * b + b = i * b := by rw [Nat.sub_mul, one_mul]; omega
      have leaf := at_slab (i - 1) (i * b - 1) (by omega) (by omega) within'
      obtain ⟨E, I⟩ := item _ leaf
      have eq := (natural_leaf_end_masks h S head head' I leaf.2).2
      rw [e] at eq
      rw [eq]
      exact ⟨Subset.rfl, boundQ⟩
    have left : IsCut F (i * b - 1) := cut_of_no_crossing_leaf h S head head' bQ dvd room short
      (by omega) (Or.inr (endphase i i0)) (free _ within')
    have right : IsCut F (i * b + c) := cut_of_no_crossing_leaf h S head head' bQ dvd room short
      (by omega) (Or.inl (basephase i)) (free _ within)
    exact ⟨natural_head_lower_bound h S head head' bQ dvd room short OffsetGrowth.base
        ib pi (by omega) left right,
      natural_head_upper_bound h S head head' bQ dvd room short OffsetGrowth.base
        ib pi (by omega) left right⟩
  have upper : ∀ i v, 0 < i → i < m → v ≤ c →
      wordY F (i * b + v) ≤ wordY F v ∧ wordX F v ≤ wordX F (i * b + v) := by
    intro i v i0 im vc
    have le := advance i im
    simpa only [zero_add] using ordered_bits h (by omega) (by omega) vc (head_bounds i i0 im).2
  have lower : ∀ i v, 0 < i → i < m → v ≤ c →
      wordY F (m * b + v) ≤ wordY F (i * b + v) ∧ wordX F (i * b + v) ≤ wordX F (m * b + v) := by
    intro i v i0 im vc
    have le := advance i im
    simpa only [show N - c = m * b by omega] using ordered_bits h (by omega) (by omega) vc
      (head_bounds i i0 im).1
  have init : ∀ k, k = c ∨ k = c + (b - c - 1) → ¬ Cross k := by
    intro k q cross
    have leaf := at_slab 0 k (by rcases q with rfl | rfl <;> omega)
      (by rcases q with rfl | rfl <;> omega) cross
    have := leaf.2.one_le
    omega
  have slabs : ∀ i v, i < m → c < v → v < b →
      wordY F (i * b + v) = wordY F v ∧ wordX F (i * b + v) = wordX F v := by
    intro i v im cv vb
    have le := advance i im
    by_cases left : Cross (i * b + c)
    · have leaf := at_slab i (i * b + c) (by omega) (by omega) left
      obtain ⟨E, I⟩ := item _ leaf
      exact natural_leaf_slab_letters h S head head' bQ dvd room short I leaf.2 cv vb
    by_cases right : Cross (i * b + c + (b - c - 1))
    · have leaf := at_slab i (i * b + c + (b - c - 1)) (by omega) (by omega) right
      obtain ⟨E, I⟩ := item _ leaf
      exact natural_leaf_slab_letters h S head head' bQ dvd room short I leaf.2 cv vb
    obtain ⟨w, w', mS, mP⟩ := least_step_free_slab_masks h S head head' bQ dvd room short
      OffsetGrowth.base (s := i * b + c) (s' := 0 * b + c) (basephase i) (basephase 0)
      (by omega) (by omega) (fun k wk => free k (by
        rcases wk with rfl | rfl | s
        · exact left
        · exact right
        · exact init k (by simpa only [zero_mul, zero_add] using s)))
    have letters := Slab.Three.letters_of_masks cb w w' mS mP (by omega) (by omega) v cv vb
    simpa only [Slab.Three.Letters, zero_mul, zero_add, and_comm] using letters
  obtain ⟨χ, legal, presentation, χb⟩ := CutDomains.chart_of_letters h.left h.span_left hb cb
    eN m2 head.initial_cut last upper lower slabs
  have width := (chart_numerics_of_isChartOf χb.symm legal presentation).2.1
  rw [sp, eN, Nat.mul_comm m b, Nat.mul_add_mod, Nat.mod_eq_of_lt cb] at width
  exact ⟨χ, legal, presentation, χb, width⟩

end SkewExistenceAyb.Offsets
