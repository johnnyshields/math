/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CenterCuts
import SkewExistenceAyb.Tests.Margins

/-!
# The items of the auxiliary word of `lem:center-reading`, and `prop:upper-chain` on it

In `ω ∘ (+ + a − a −)` and in its turn, the items at `f` and at `2 f` of width `2 f + ω.width` are
the composites of `ω` and of its turn with the column of two cells; their inputs are those of the
words below the pitch.  With them the margins of `prop:upper-chain` fit the auxiliary.

`upper_chain_aux` still asks the periodicity of the entries of **every** grade, which the data of
`lem:center-reading` (grades below `b`) do not give.
-/

namespace SkewExistenceAyb.Clocks.CenterItems

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon
  SkewExistenceAyb.CellsSec SkewExistenceAyb.Placements SkewExistenceAyb.Slab
  SkewExistenceAyb.Tests SkewExistenceAyb.Clocks.StripRows SkewExistenceAyb.Clocks.CenterAux
  SkewExistenceAyb.Clocks.CenterLists
open PowerSeries (coeff)

variable {ω : MarkedInner} {f : ℕ}

/-! ## Words of composites by their outer bits -/

/-- **A block of a composite is read from the block `0` and the outer bits**: two composites
through one mark carry the same words on blocks with the same outer bits, on the head, and on the
whole block when neither is the last. -/
theorem compose_block_words (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {A B : Diagram}
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (sA : 2 ≤ span A) (sB : 2 ≤ span B)
    {j j' r : ℕ} (hj : j ≤ span A) (hj' : j' ≤ span B) (hX : wordX A j = wordX B j')
    (hY : wordY A j = wordY B j') (rf : r < f)
    (ok : r ≤ ω.width ∨ j < span A ∧ j' < span B) :
    wordX (ω.compose A) (j * f + r) = wordX (ω.compose B) (j' * f + r) ∧
      wordY (ω.compose A) (j * f + r) = wordY (ω.compose B) (j' * f + r) := by
  have f0 : 0 < f := by omega
  have wf := width_lt_of_legal hω hp
  obtain ⟨s, t, hph⟩ := exists_phases hω
  have hCA := hω.isConnectedSkew_compose hA
  have hCB := hω.isConnectedSkew_compose hB
  have first := (composite_windows hω hp rfl wf hA hB sA sB).1
  -- the first window is common
  have zero : ∀ m < f, wordX (ω.compose A) m = wordX (ω.compose B) m ∧
      wordY (ω.compose A) m = wordY (ω.compose B) m := by
    intro m mf
    have x := first .X m mf
    have y := first .Y m mf
    simp only [support] at x y
    exact ⟨by omega, y⟩
  have le : ∀ {C : Diagram}, IsConnectedSkew C → ∀ i ≤ span C, ∀ q ≤ ω.width,
      i * f + q ≤ span (ω.compose C) := by
    intro C hC i hi q hq
    rw [span_compose_nat hω hp hC]
    have := Nat.mul_le_mul_right f hi
    omega
  rcases le_or_gt r ω.width with rw' | rw'
  · have heads : headLists (wordX (ω.compose A)) (wordY (ω.compose A)) f ω.width 0
        = headLists (wordX (ω.compose B)) (wordY (ω.compose B)) f ω.width 0 := by
      unfold headLists
      refine Prod.ext (filter_congr fun q hq => ?_) (filter_congr fun q hq => ?_)
      all_goals
        rw [mem_range] at hq
        obtain ⟨x, y⟩ := zero q (by omega)
        simp only [zero_mul, zero_add, x, y]
    have hh : headLists (wordX (ω.compose A)) (wordY (ω.compose A)) f ω.width j
        = headLists (wordX (ω.compose B)) (wordY (ω.compose B)) f ω.width j' := by
      rw [compose_head_eq hω hp hf hph hA hj, compose_head_eq hω hp hf hph hB hj', heads, hX, hY]
    simp only [headLists, Prod.mk.injEq] at hh
    have xm := Finset.ext_iff.1 hh.1 r
    have ym := Finset.ext_iff.1 hh.2 r
    have rr : r < ω.width + 1 := by omega
    simp only [mem_filter, mem_range, rr, true_and] at xm ym
    have b1 := compose_word_binary hω hA (k := j * f + r) (le hA j hj r rw')
    have b2 := compose_word_binary hω hB (k := j' * f + r) (le hB j' hj' r rw')
    exact ⟨by rcases b1.1 with h1 | h1 <;> rcases b2.1 with h2 | h2 <;> omega,
      by rcases b1.2 with h1 | h1 <;> rcases b2.2 with h2 | h2 <;> omega⟩
  obtain ⟨jA, jB⟩ := ok.resolve_left (by omega)
  -- a private phase is not a port
  have class' : ∀ {C : Diagram} (hC : IsConnectedSkew C) (i : ℕ), i < span C → 2 ≤ span C →
      wordX (ω.compose C) (i * f + r) = wordX (ω.compose C) r ∧
        wordY (ω.compose C) (i * f + r) = wordY (ω.compose C) r := by
    intro C hC i hi sC
    have sp := span_compose_nat hω hp hC
    have h1 : (i + 1) * f ≤ span C * f := Nat.mul_le_mul_right f hi
    rw [Nat.add_mul, one_mul] at h1
    have h2 : f ≤ span C * f := Nat.le_mul_of_pos_left f (by omega)
    have mod : (i * f + r) % f = r % f := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    have port : ∀ ℓ, (ℓ, (i * f + r) % f) ∉ portSlots ω.case s t := fun ℓ h => by
      rw [mod, Nat.mod_eq_of_lt rf] at h
      cases ℓ
      · rw [← mem_rowSlots_iff] at h
        have := rowSlots_le (phases_le hω hph).1 (phases_le hω hph).2.1 h
        omega
      · rw [← mem_colSlots_iff] at h
        have := colSlots_le (phases_le hω hph).1 (phases_le hω hph).2.1 h
        omega
    have x := support_compose_class hω hp hf hph hC (k := i * f + r) (k' := r) (by omega)
      (by omega) mod .X (port .X)
    have y := support_compose_class hω hp hf hph hC (k := i * f + r) (k' := r) (by omega)
      (by omega) mod .Y (port .Y)
    simp only [support] at x y
    exact ⟨by omega, y⟩
  obtain ⟨x1, y1⟩ := class' hA j jA sA
  obtain ⟨x2, y2⟩ := class' hB j' jB sB
  obtain ⟨x0, y0⟩ := zero r rf
  exact ⟨by rw [x1, x2, x0], by rw [y1, y2, y0]⟩

/-! ## The items -/

theorem col2_bits : (wordX col2 0 = 0 ∧ wordX col2 1 = 1 ∧ wordX col2 2 = 1) ∧
    (wordY col2 0 = 1 ∧ wordY col2 1 = 1 ∧ wordY col2 2 = 0) := by
  unfold col2; decide +kernel

/-- **A run of outer bits equal to those of the column of two cells gives an item** of the
composite, itself the composite with that column. -/
theorem item_of_bits (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {A : Diagram}
    (hA : IsConnectedSkew A) {a : ℕ} (a1 : 1 ≤ a) (aA : a + 2 < span A)
    (before : heightB A (a - 1) = 1) (after : heightB A (a + 2) = 1)
    (hX : ∀ m ≤ 2, wordX col2 m = wordX A (a + m))
    (hY : ∀ m ≤ 2, wordY col2 m = wordY A (a + m)) :
    ItemOf (ω.compose A) (a * f) (2 * f + ω.width) (ω.compose col2) := by
  have f0 : 0 < f := by omega
  have wf := width_lt_of_legal hω hp
  have s2 : span col2 = 2 := col2_facts.1
  have sC := span_compose_nat hω hp hA
  have sE := span_compose_nat hω hp col2_connected
  rw [s2] at sE
  have am : (a + 2 + 1) * f ≤ span A * f := Nat.mul_le_mul_right f aA
  have e3 : (a + 2 + 1) * f = a * f + 2 * f + f := by ring
  have end' : a * f + (2 * f + ω.width) = (a + 2) * f + ω.width := by ring
  have word : ∀ k ≤ 2 * f + ω.width,
      wordX (ω.compose col2) k = wordX (ω.compose A) (a * f + k) ∧
        wordY (ω.compose col2) k = wordY (ω.compose A) (a * f + k) := by
    intro k hk
    set m := k / f with hm
    set r := k % f with hr
    have e : k = m * f + r := (Nat.div_add_mod' k f).symm
    have rf : r < f := Nat.mod_lt _ f0
    have m2 : m ≤ 2 := by
      have : m < 3 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have ok : r ≤ ω.width ∨ m < span col2 ∧ a + m < span A := by
      rcases le_or_gt r ω.width with h | h
      · exact Or.inl h
      refine Or.inr ⟨?_, by omega⟩
      rw [s2]
      by_contra c
      rw [show m = 2 by omega] at e
      omega
    have w := compose_block_words hω hp hf col2_connected hA (j := m) (j' := a + m) (r := r)
      (by omega) (by omega) (by omega) (by omega) (hX m m2) (hY m m2) rf ok
    rw [show a * f + k = (a + m) * f + r by rw [e]; ring, e]
    exact w
  refine ⟨hω.isConnectedSkew_compose col2_connected, sE, Nat.mul_pos a1 f0, ⟨?_, ?_⟩,
    ⟨by omega, ?_⟩, fun k hk => (word k hk).1, fun k hk => (word k hk).2⟩
  · omega
  · have h := heightB_compose_private (j := a - 1) hω hp hf hA (by omega)
    rwa [Nat.sub_add_cancel a1, before] at h
  · rw [end', heightB_compose_head hω hp hf hA (by omega), after]

/-- The bits of `+ + a − a −` and of its turn which form the column of two cells. -/
theorem aux_runs :
    (∀ m ≤ 2, wordX col2 m = wordX auxOuter (1 + m)) ∧
      (∀ m ≤ 2, wordY col2 m = wordY auxOuter (1 + m)) ∧
      (∀ m ≤ 2, wordX col2 m = wordX (SkewGluing.rotate auxOuter) (2 + m)) ∧
      ∀ m ≤ 2, wordY col2 m = wordY (SkewGluing.rotate auxOuter) (2 + m) := by
  unfold col2 auxOuter; decide +kernel

/-- **The items of the auxiliary**: `ω ∘ col` at `f` in `ω ∘ (+ + a − a −)`, and `ω^* ∘ col` at
`2 f` in its turn, with the inputs of the words below the pitch, on both headings. -/
theorem aux_items (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) :
    ItemOf (ω.compose auxOuter) f (2 * f + ω.width) (ω.compose col2) ∧
      ItemOf (SkewGluing.rotate (ω.compose auxOuter)) (2 * f) (2 * f + ω.width)
        (ω.rotate.compose col2) := by
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  obtain ⟨x, y, x', y'⟩ := aux_runs
  have h : heightB auxOuter 0 = 1 ∧ heightB auxOuter 3 = 1 ∧
      heightB (SkewGluing.rotate auxOuter) 1 = 1 ∧
      heightB (SkewGluing.rotate auxOuter) 4 = 1 := by
    unfold auxOuter heightB wordHeight; decide +kernel
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  refine ⟨?_, ?_⟩
  · have := item_of_bits hω hp hf hA (a := 1) le_rfl (by rw [span_auxOuter]; norm_num)
      h.1 h.2.1 x y
    rwa [one_mul] at this
  · have := item_of_bits (MarkedInner.isLegal_rotate hω) hp' hf hAr (a := 2) (by norm_num)
      (by rw [span_rotate, span_auxOuter]; norm_num) h.2.2.1 h.2.2.2 x' y'
    rw [MarkedInner.width_rotate, MarkedInner.rotate_compose hA.2.1 ω] at this
    exact this

/-! ## `prop:upper-chain` on the auxiliary -/

variable {hω : ω.IsLegal} {S S' : Diagram} {N N₀ b c d : ℕ}

/-- **The nested intervals of `prop:upper-chain` on the auxiliary** (`η = 0`), **conditional** on
the leading list, the grid below `b`, the widths of the items of the two end strips, and the
periodicity of the entries of every grade.  The items, their inputs and all the size conditions
are those of the auxiliary. -/
theorem upper_chain_aux [NeZero d] [NeZero b] (D : Original hω f 0 auxOuter S S' N N₀)
    {hdb : d ∣ b} {B : ZMod d → HField} {F : ℕ → ZMod b → HField}
    (L : ListsZero hdb B F c) (db : d < b) (cd : c < d) (bf : b ∣ f) (bf2 : 2 * b ≤ f)
    (hc : c = ω.width % b)
    (hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent D.aux.turn.xM i j = 0)
    (periodic : ∀ u i, u < i → i < N →
      (D.aux.turn.board 0 hreach).arm u i = F u (i : ZMod b))
    (width : ∀ a e, IsPositiveItem (wordX (ω.compose col2)) (wordY (ω.compose col2)) a e →
      a < b → e < 2 * f + ω.width → e - a ≤ b + c)
    (width' : ∀ a e, IsPositiveItem (wordX (ω.rotate.compose col2))
      (wordY (ω.rotate.compose col2)) a e → a < b → e < 2 * f + ω.width → e - a ≤ b + c)
    (hD : Grid c d F b) (y T : ℕ) (hy : 0 < y) (hyl : y + b + T < N) (hT : c < T) (hTb : T < b)
    (hne : cI D.aux.turn y (y + T) ≠ cI D.aux.turn (y + b) (y + b + T)) :
    ∃ (D' : ℕ) (_ : D' ∣ b), Grid c d F D' ∧ T = c % D' ∧ (y : ZMod D') = 0 := by
  have hp := D.pitch
  have hf := D.two
  have f0 : 0 < f := by omega
  have b0 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have le : b ≤ f := Nat.le_of_dvd f0 bf
  have wf := width_lt_of_legal hω hp
  have eN : N = 5 * f + ω.width := by rw [D.spanN, span_auxOuter]
  have cb : c < b := cd.trans db
  have cw : c ≤ ω.width := hc ▸ Nat.mod_le _ _
  have span_mod : (N : ZMod b) = c := by
    have f_0 : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff f b).2 bf
    rw [eN, hc, ZMod.natCast_mod]
    push_cast
    rw [f_0, mul_zero, zero_add]
  have hω' : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hp' : ω.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  obtain ⟨I, I'⟩ := aux_items hω hp hf
  -- inputs below the pitch
  have turnU : ∀ (ν : MarkedInner) (hν : ν.IsLegal) (C : Diagram) (hC : IsConnectedSkew C)
      (hX : IsConnectedSkew (ν.compose C)) (k : ℕ),
      uA (isConnectedSkew_rotate hX) k
        = uA ((MarkedInner.isLegal_rotate hν).isConnectedSkew_compose
            (isConnectedSkew_rotate hC)) k := fun ν hν C hC hX k =>
    congrFun (Induction.uA_congr _ _ (MarkedInner.rotate_compose hC.2.1 ν).symm) k
  have U : ∀ k < b, uA I.connected k = uA D.aux.turn.left k := fun k hk =>
    uA_low hω hp hf col2_connected hA (by omega)
  have Ut : ∀ k < b, uA (isConnectedSkew_rotate I.connected) k
      = uA (isConnectedSkew_rotate D.aux.turn.left) k := fun k hk => by
    rw [turnU ω hω col2 col2_connected (hω.isConnectedSkew_compose col2_connected),
      turnU ω hω auxOuter hA (hω.isConnectedSkew_compose hA)]
    exact uA_low hω' hp' hf (isConnectedSkew_rotate col2_connected) hAr (by omega)
  have eR : ω.rotate.compose auxOuter
      = ω.rotate.compose (SkewGluing.rotate (SkewGluing.rotate auxOuter)) := by
    rw [SkewGluing.rotate_rotate]
  have left' : ∀ k < f, uA I'.connected k = uA D.aux.turn.rot.left k := by
    intro k hk
    have e1 : uA D.aux.turn.rot.left k
        = uA (hω'.isConnectedSkew_compose hAr) k :=
      congrFun (Induction.uA_congr _ _ (MarkedInner.rotate_compose hA.2.1 ω).symm) k
    rw [e1]
    exact uA_low hω' hp' hf col2_connected hAr hk
  have U' : ∀ k < b, uA I'.connected k = uA D.aux.turn.rot.left k := fun k hk =>
    left' k (by omega)
  have Ut' : ∀ k < b, uA (isConnectedSkew_rotate I'.connected) k
      = uA (isConnectedSkew_rotate D.aux.turn.rot.left) k := by
    intro k hk
    have hrr : ω.rotate.rotate.IsLegal := MarkedInner.isLegal_rotate hω'
    have pr : ω.rotate.rotate.period = f := by rw [MarkedInner.period_rotate]; exact hp'
    have e1 : uA (isConnectedSkew_rotate D.aux.turn.rot.left) k
        = uA (hrr.isConnectedSkew_compose (isConnectedSkew_rotate hAr)) k := by
      have h1 : SkewGluing.rotate (SkewGluing.rotate (ω.compose auxOuter))
          = ω.rotate.rotate.compose (SkewGluing.rotate (SkewGluing.rotate auxOuter)) := by
        rw [MarkedInner.rotate_compose hAr.2.1 ω.rotate, MarkedInner.rotate_compose hA.2.1 ω]
      exact congrFun (Induction.uA_congr _ _ h1) k
    rw [turnU ω.rotate hω' col2 col2_connected (hω'.isConnectedSkew_compose col2_connected), e1]
    exact uA_low hrr pr hf (isConnectedSkew_rotate col2_connected)
      (isConnectedSkew_rotate hAr) (by omega)
  exact Short.nested_intervals_of_margins (hdb := hdb) L db cd D.aux.turn hreach span_mod
    (by omega) periodic I (by omega) U Ut width I' (by omega) U' Ut' width' bf
    (bf.mul_left 2) le (by omega) (by omega) (by omega) (fun _ => by omega) hD y T hy hyl hT
    hTb hne

/-! ## An instance of the original data with lists -/

/-- **The data `Original` and `Lists` are jointly satisfiable**, at every `η < b` with `b ∣ 3`:
`markP3W1` is its own half-turn up to translation, so with all three outers `+ + a − a −` the
opposed comparison is between translates and the lists are zero.  This instance has a zero leading
list; no instance with a nonzero one is exhibited. -/
theorem lists_witness {η b : ℕ} (bf : b ∣ 3) (ηb : η < b) :
    ∃ N N₀, ∃ D : Original markP3W1_legal 3 η auxOuter auxOuter auxOuter N N₀,
      D.Lists (b := b) 0 := by
  have hω := markP3W1_legal
  have hp := markP3W1_period
  have hr := MarkedInner.isLegal_rotate hω
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  have η3 : η < 3 := lt_of_lt_of_le ηb (Nat.le_of_dvd (by norm_num) bf)
  have schur : cellSchur (markP3W1.compose auxOuter)
      = cellSchur (markP3W1.compose (SkewGluing.rotate auxOuter)) :=
    cellSchur_compose_eq hω hA hAr (cellSchur_rotate auxOuter).symm
  have h : Coequal (markP3W1.compose auxOuter)
      (markP3W1.compose (SkewGluing.rotate auxOuter)) (span (markP3W1.compose auxOuter)) :=
    ⟨hω.isConnectedSkew_compose hA, hω.isConnectedSkew_compose hAr, schur, rfl⟩
  -- the half-turn of the mark acts by a translation on this composite
  have tr : IsTranslate (markP3W1.compose auxOuter) (markP3W1.rotate.compose auxOuter) := by
    refine ⟨(-3, 0), ?_⟩
    unfold auxOuter
    decide +kernel
  have hL := hω.isConnectedSkew_compose hA
  have hR := hr.isConnectedSkew_compose hA
  have zero : ∀ i, logRow hL hR i = 0 := by
    intro i
    have sp : span (markP3W1.compose auxOuter) = span (markP3W1.rotate.compose auxOuter) := by
      obtain ⟨v, e⟩ := tr
      rw [e, SkewGluing.span_translate]
    have eu : uA hL = uA hR :=
      SkewExistenceAyb.uA_congr hL hR sp fun _ hk => words_of_isTranslate hL tr hk
    have : zlog hR = zlog hL := by
      have : uS hR = uS hL := by unfold uS; rw [eu]
      rw [zlog_eq_zl, zlog_eq_zl, this]
    rw [logRow, this, sub_self, zero_div]
  have rows : ∀ i (j : ℕ+), dh j (logRow hL hR i) = 0 := fun i j => by
    rw [zero, dh_zero]
  have D : Original hω 3 η auxOuter auxOuter auxOuter (span (markP3W1.compose auxOuter))
      (span (markP3W1.compose auxOuter)) :=
    ⟨hp, by omega, by decide +kernel, η3, hA, hA, hA, by rw [span_auxOuter]; omega,
      by rw [span_auxOuter]; omega, by rw [span_auxOuter]; omega, h, h,
      fun i _ _ j _ => rows i j, fun _ j _ => rows 3 j⟩
  refine ⟨_, _, D, bf, ηb, fun u _ i i0 _ _ _ _ => ?_, fun u _ z => by simp⟩
  set N := span (markP3W1.compose auxOuter) with hN
  change SkewExistenceAyb.ent D.orig.turn.xM i (N - (i + η - u)) = 0
  by_cases iN : i ≤ N
  swap
  · rw [SkewExistenceAyb.ent, dite_eq_right (by omega)]
  have pos : ∀ a, 0 < a → SkewExistenceAyb.ent D.orig.turn.dQ i a = 0 := fun a a0 => by
    exact (turn_dQ hω hA hA D.orig i0 iN ⟨a, a0⟩).trans (rows i ⟨a, a0⟩)
  have all : ∀ a, SkewExistenceAyb.ent D.orig.turn.dQ i a = 0 := fun a => by
    rcases Nat.eq_zero_or_pos a with rfl | a0
    · rw [dQ_zero D.orig.turn (M := 0) iN pos, range_zero, sum_empty, neg_zero]
    · exact pos a a0
  by_cases c : i + η - u ≤ N
  swap
  · rw [show N - (i + η - u) = 0 by omega]
    rw [SkewExistenceAyb.ent]
    split_ifs with h'
    · exact D.orig.turn.xM_zero_col _
    · rfl
  rw [entry_formula D.orig.turn (g := 0) iN c fun a _ => all a]
  exact sum_eq_zero fun t _ => by rw [all, zero_mul]

end SkewExistenceAyb.Clocks.CenterItems
