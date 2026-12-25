/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CenterLists
import SkewExistenceAyb.CutDomains.LeafSlabs

/-!
# The interval of the auxiliary word and the lower comparison, for `lem:center-reading`

* `eq:long-auxiliary`: in `ω ∘ (+ + a − a −)` the interval `[f, 3 f + ω.width]` is a maximal
  positive interval, with margins `f` and `2 f`.  It is the placement of the first case of
  `lem:two-offsets`.
* On the lower comparison (`η = 0`) the lists of the auxiliary are the data of `lem:two-cuts`,
  whose two cuts are the outer ones of `eq:long-auxiliary`.
* At equal displacement the measurements `eq:shorter-lists` pass from the original comparison to
  that of the auxiliary.

With these, `lem:center-reading` follows at `η = 0` from `lem:two-cuts` and at `w = η > 0`
from `TwoOffsetsLongStatement`.
-/

namespace SkewExistenceAyb.Clocks.CenterCuts

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.CellsSec SkewExistenceAyb.Placements SkewExistenceAyb.Boxes
  SkewExistenceAyb.Clocks.CenterAux SkewExistenceAyb.Clocks.CenterLists

variable {ω : MarkedInner} {f : ℕ}

/-! ## `eq:long-auxiliary` -/

theorem auxOuter_bits :
    (wordX auxOuter 0 = 0 ∧ wordX auxOuter 1 = 0 ∧ wordX auxOuter 2 = 1 ∧
      wordX auxOuter 3 = 1 ∧ wordX auxOuter 4 = 1 ∧ wordX auxOuter 5 = 1) ∧
    (wordY auxOuter 0 = 1 ∧ wordY auxOuter 1 = 1 ∧ wordY auxOuter 2 = 1 ∧
      wordY auxOuter 3 = 0 ∧ wordY auxOuter 4 = 1 ∧ wordY auxOuter 5 = 0) := by
  unfold auxOuter; decide

/-- The heights of `+ + a − a −`. -/
theorem auxOuter_heights : heightB auxOuter 0 = 1 ∧ heightB auxOuter 1 = 2 ∧
    heightB auxOuter 2 = 2 ∧ heightB auxOuter 3 = 1 ∧ heightB auxOuter 4 = 1 := by
  unfold auxOuter heightB wordHeight; decide

/-- Inside `[f, 3 f + ω.width)` the height of `ω ∘ (+ + a − a −)` is above one. -/
theorem aux_above (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) {k : ℕ} (k1 : f ≤ k)
    (k2 : k < 3 * f + ω.width) : 1 < heightB (ω.compose auxOuter) k := by
  have f0 : 0 < f := by omega
  have wf := width_lt_of_legal hω hp
  have hA := auxOuter_connected
  have s5 := span_auxOuter
  have hC := hω.isConnectedSkew_compose hA
  have sC : span (ω.compose auxOuter) = 5 * f + ω.width := by
    rw [span_compose_nat hω hp hA, s5]
  have pos : ∀ m < span (ω.compose auxOuter), 0 < heightB (ω.compose auxOuter) m :=
    fun m hm => (closedWord_wordX_wordY hC).height_pos m hm
  obtain ⟨h0, h1, h2, h3, h4⟩ := auxOuter_heights
  obtain ⟨⟨x0, x1, x2, x3, x4, x5⟩, y0, y1, y2, y3, y4, y5⟩ := auxOuter_bits
  obtain ⟨s, t, hph⟩ := exists_phases hω
  set j := k / f with hj
  set r := k % f with hr
  have e : k = j * f + r := (Nat.div_add_mod' k f).symm
  have rf : r < f := Nat.mod_lt _ f0
  have j1 : 1 ≤ j := (Nat.le_div_iff_mul_le f0).2 (by omega)
  have j3 : j ≤ 3 := by
    have : j < 4 := Nat.div_lt_of_lt_mul (by omega)
    omega
  -- a block of the head is the sum of the increments over its base
  have head : ∀ m, 1 ≤ m → m < 6 → ∀ q ≤ ω.width,
      heightB (ω.compose auxOuter) (m * f + q) = heightB auxOuter (m - 1)
        + ∑ i ∈ range (q + 1), (wordY (ω.compose auxOuter) (m * f + i)
          - wordX (ω.compose auxOuter) (m * f + i)) := by
    intro m m1 m6 q _
    have mf : 1 ≤ m * f := Nat.mul_pos m1 f0
    have base : heightB (ω.compose auxOuter) (m * f - 1) = heightB auxOuter (m - 1) := by
      have := heightB_compose_private (j := m - 1) hω hp hf hA (by omega)
      rwa [Nat.sub_add_cancel m1] at this
    rw [heightB_block_sum _ mf, base]
  have same : ∀ m m', m ≤ 5 → m' ≤ 5 → wordX auxOuter m = wordX auxOuter m' →
      wordY auxOuter m = wordY auxOuter m' → ∀ q ≤ ω.width,
      ∑ i ∈ range (q + 1), (wordY (ω.compose auxOuter) (m * f + i)
          - wordX (ω.compose auxOuter) (m * f + i))
        = ∑ i ∈ range (q + 1), (wordY (ω.compose auxOuter) (m' * f + i)
          - wordX (ω.compose auxOuter) (m' * f + i)) := by
    intro m m' hm hm' hX hY q hq
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨a, b⟩ := compose_head_words_eq hω hp hf hph hA (j := m) (j' := m') (by omega)
      (by omega) hX hY (r := i) (by omega)
    rw [a, b]
  rcases le_or_gt r ω.width with rw' | rw'
  swap
  · -- private phases of the first two blocks
    have j2 : j ≤ 2 := by
      by_contra h
      have : j = 3 := by omega
      rw [this] at e
      omega
    have h := heightB_compose_private_phase (j := j) hω hp hf hph hA (by omega) (r := r)
      (by omega) rf
    have hj2 : heightB auxOuter j = 2 := by
      rcases (show j = 1 ∨ j = 2 by omega) with c | c <;> rw [c] <;> assumption
    have := pos r (by omega)
    rw [← e, hj2] at h
    omega
  rw [e]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with c | c | c
  · have z : heightB (ω.compose auxOuter) r
        = ∑ i ∈ range (r + 1), (wordY (ω.compose auxOuter) (0 * f + i)
          - wordX (ω.compose auxOuter) (0 * f + i)) := by
      simp only [zero_mul, zero_add]
      rfl
    rw [c, head 1 le_rfl (by norm_num) r rw', Nat.sub_self, h0,
      same 1 0 (by norm_num) (by norm_num) (by rw [x1, x0]) (by rw [y1, y0]) r rw', ← z]
    have := pos r (by omega)
    omega
  · have a := head 2 (by norm_num) (by norm_num) r rw'
    have b := head 4 (by norm_num) (by norm_num) r rw'
    rw [same 4 2 (by norm_num) (by norm_num) (by rw [x4, x2]) (by rw [y4, y2]) r rw'] at b
    norm_num only at a b
    rw [h1] at a
    rw [h3] at b
    have := pos (4 * f + r) (by omega)
    rw [c]
    omega
  · have r3 : r < ω.width := by rw [c] at e; omega
    have a := head 3 (by norm_num) (by norm_num) r rw'
    have b := head 5 (by norm_num) (by norm_num) r rw'
    rw [same 5 3 (by norm_num) (by norm_num) (by rw [x5, x3]) (by rw [y5, y3]) r rw'] at b
    norm_num only at a b
    rw [h2] at a
    rw [h4] at b
    have := pos (5 * f + r) (by omega)
    rw [c]
    omega

/-- **`eq:long-auxiliary`**: `[f, 3 f + ω.width]` is a positive interval of the auxiliary. -/
theorem aux_item (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card) :
    IsPositiveItem (wordX (ω.compose auxOuter)) (wordY (ω.compose auxOuter)) f
      (3 * f + ω.width) := by
  obtain ⟨c1, c2⟩ := aux_cuts hω hp rfl hf (width_lt_of_legal hω hp) hE
  exact ⟨by omega, by omega, c1, c2, fun k k1 k2 => aux_above hω hp hf k1 k2⟩

/-- **The long interval of the auxiliary**: the placement of the first case of `lem:two-offsets`,
for every `b` with `2 b ≤ f` and every width `c ≤ ω.width`. -/
theorem longInterval_aux (hω : ω.IsLegal) (hp : ω.period = f) (hf : 2 ≤ f) (hE : 2 ≤ ω.E.card)
    {b c d : ℕ} (bf : 2 * b ≤ f) (hc : c ≤ ω.width) :
    LongInterval (ω.compose auxOuter) (5 * f + ω.width) b c d := by
  have wf := width_lt_of_legal hω hp
  have item := aux_item hω hp hf hE
  have e : f + (2 * f + ω.width) = 3 * f + ω.width := by omega
  refine ⟨f, 2 * f + ω.width, by rwa [e], by omega, fun a' l' h' _ al ar => ?_, bf, by omega,
    Or.inl (by omega)⟩
  rw [e] at ar
  have ea : a' = f := by
    by_contra ne
    have := h'.above (f - 1) (by have := h'.one_le; omega) (by omega)
    rw [show wordHeight (wordX (ω.compose auxOuter)) (wordY (ω.compose auxOuter)) (f - 1) = 1
      from (aux_cuts hω hp rfl hf wf hE).1] at this
    exact lt_irrefl _ this
  refine ⟨ea, ?_⟩
  have : a' + l' = 3 * f + ω.width := by
    refine le_antisymm (not_lt.1 fun gt => ?_) ar
    have := h'.above (3 * f + ω.width) (by omega) gt
    rw [show wordHeight (wordX (ω.compose auxOuter)) (wordY (ω.compose auxOuter))
      (3 * f + ω.width) = 1 from (aux_cuts hω hp rfl hf wf hE).2] at this
    exact lt_irrefl _ this
  omega

/-! ## The lower comparison and `lem:two-cuts` -/

variable {hω : ω.IsLegal} {S S' : Diagram} {N N₀ b : ℕ}

/-- **The lists of the lower comparison of the auxiliary are the data of `lem:two-cuts`**: reach
`0`, span `ω.width` modulo `b`, the proper diagonal `F 0` and the lists of grades `0 < v < b`. -/
theorem lowerFacts_aux {T : Diagram} (D : Original hω f 0 T S S' N N₀)
    {F : ℕ → ZMod b → HField} (L : D.Lists F) :
    ∃ hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent D.aux.turn.xM i j = 0,
      LowerFacts (D.aux.turn.board 0 hreach) b (ω.width % b) (F 0) := by
  have f0 : 0 < f := by have := D.two; omega
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos L.dvd f0
  have sT := D.spanT
  have sS := D.spanS
  have sS' := D.spanS'
  have hreach : ∀ i j, i + j + 0 < N → SkewExistenceAyb.ent D.aux.turn.xM i j = 0 :=
    fun i j h => auxiliary_entries hω D.pitch D.two D.card D.hT D.hS D.hS' (by omega)
      (by omega) (by omega) D.reach D.reachRow D.spanN D.aux i j h
  have wc : (ω.width : ZMod b) = (ω.width % b : ℕ) := (ZMod.natCast_mod _ _).symm
  have f_0 : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff f b).2 L.dvd
  have spanN : (N : ZMod b) = (ω.width % b : ℕ) := by
    rw [D.spanN]
    push_cast
    rw [f_0, mul_zero, zero_add, wc]
  have arm : ∀ v i, i ≤ N → v ≤ i → (D.aux.turn.board 0 hreach).arm v i
      = SkewExistenceAyb.ent D.aux.turn.xM i (N - (i + 0 - v)) := by
    intro v i iN vi
    change armF (SkewExistenceAyb.ent D.aux.turn.xM) N 0 v i = _
    rw [armF, ite_eq_left (by omega), show N + v - 0 - i = N - (i + 0 - v) by omega]
  have lists : ∀ u < b, ∀ i, 0 < i → u ≤ i → i ≤ N → i < N + u →
      ¬ (b ∣ i ∧ (u : ZMod b) = -(ω.width : ZMod b)) →
      (D.aux.turn.board 0 hreach).arm u i = F u i := by
    intro u ub i i0 ui iN lt om
    rw [arm u i iN ui]
    refine D.lists L ub i0 (by omega) iN (by omega) fun h => om ⟨h.1, ?_⟩
    rw [h.2, Nat.cast_zero, zero_sub]
  refine ⟨hreach, rfl, fun a a' d d' k h => D.aux.turn.board_deriv_congr hreach h, spanN,
    fun i => ?_, fun i i0 iN om => ?_, fun v v0 vb i vi fit om => ?_⟩
  · have r := L.reflect 0 b0 i
    have e : ((0 : ℕ) : ZMod b) + ω.width - ((0 : ℕ) : ZMod b) - i
        = (ω.width % b : ℕ) - i := by
      rw [Nat.cast_zero, zero_add, sub_zero, wc]
    rwa [e] at r
  · change i < N at iN
    refine lists 0 b0 i i0 (Nat.zero_le _) iN.le (by omega) fun h => om ?_ h.1
    have z : (ω.width : ZMod b) = 0 := by
      have := h.2
      rw [Nat.cast_zero] at this
      exact neg_eq_zero.1 this.symm
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 z)
  · change i + b ≤ N at fit
    have skip : ∀ m : ℕ, (m : ZMod b) = i → (b ∣ m → b ∣ i) →
        ¬ (b ∣ m ∧ (v : ZMod b) = -(ω.width : ZMod b)) := by
      rintro m - mi ⟨h1, h2⟩
      have z : ((v + ω.width % b : ℕ) : ZMod b) = 0 := by
        rw [Nat.cast_add, ← wc, h2, neg_add_cancel]
      have d := (ZMod.natCast_eq_zero_iff _ _).1 z
      have cb : ω.width % b < b := Nat.mod_lt _ b0
      have eq : v + ω.width % b = b := by
        obtain ⟨q, hq⟩ := d
        have q2 : q < 2 := by
          by_contra h
          have := Nat.mul_le_mul_left b (show 2 ≤ q by omega)
          omega
        have q0 : q ≠ 0 := fun c => by rw [c, mul_zero] at hq; omega
        rw [show q = 1 by omega, mul_one] at hq
        exact hq
      exact om (by omega) (by omega) (mi h1)
    have cast : ((i + b : ℕ) : ZMod b) = i := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [lists v vb (i + b) (by omega) (by omega) fit (by omega)
        (skip (i + b) cast fun h => (Nat.dvd_add_left dvd_rfl).1 h),
      lists v vb i (by omega) vi (by omega) (by omega) (skip i rfl id), cast]

/-- **`lem:center-reading` at `η = 0` from `lem:two-cuts`**: given the original words with their
lists at `η = 0` and a nonzero leading cycle of least period `b`, every realization of `ω`
with an outer of span at least two has a proper chart at `b`. -/
theorem center_reading_of_twoCuts (D : Original hω f 0 auxOuter S S' N N₀)
    {F : ℕ → ZMod b → HField} (L : D.Lists F)
    (bf : 2 * b ≤ f) (nz : F 0 ≠ 0) (least : ∀ p, Function.Periodic (F 0) p → p = 0)
    {A : Diagram} (hA : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose A) ∧ χ.period = b := by
  have hp := D.pitch
  have hf := D.two
  have f0 : 0 < f := by omega
  have b0 : 0 < b := Nat.pos_of_dvd_of_pos L.dvd f0
  have wf := width_lt_of_legal hω hp
  have eN : N = 5 * f + ω.width := by rw [D.spanN, span_auxOuter]
  obtain ⟨hreach, lf⟩ := lowerFacts_aux D L
  set c := ω.width % b with hc
  have cb : c < b := Nat.mod_lt _ b0
  have cw : c ≤ ω.width := Nat.mod_le _ _
  have NL : b ∣ N - c := by
    have e : N - c = 5 * f + b * (ω.width / b) := by
      have := Nat.mod_add_div ω.width b
      omega
    rw [e]
    exact dvd_add (L.dvd.mul_left 5) (dvd_mul_right _ _)
  obtain ⟨c1, c2⟩ := aux_cuts hω hp rfl hf wf D.card
  have c2' : b ∣ N - (3 * f + ω.width) := by
    rw [show N - (3 * f + ω.width) = 2 * f by omega]
    exact L.dvd.mul_left 2
  obtain ⟨χ, h1, h2, h3⟩ := CutDomains.two_cuts_proved _ _ N b c f (3 * f + ω.width) D.aux.turn
    hreach (F 0) cb
    (by omega) NL (by split_ifs <;> omega) nz least lf (by omega) (by omega) L.dvd (by omega)
    (by omega) c2' c1 c2
  obtain ⟨s, t, hph⟩ := exists_phases hω
  exact center_reading_of_aux_chart hω hp rfl wf hph L.dvd h1 h2 h3 hA hs

/-! ## `lem:two-offsets` at equal displacement -/

/-- **The measurements of `eq:shorter-lists` pass to the auxiliary** (`η = c > 0`, `H = 0`): if
the original opposed comparison has them with the lists `F`, so does that of the auxiliary. -/
theorem shorterLists_aux {T : Diagram} {c d : ℕ} (D : Original hω f c T S S' N N₀)
    {F : ℕ → ZMod b → HField} (L : ShorterLists D.orig 0 b c d F) (bf : b ∣ f)
    (cb : c < b) (hc : c = ω.width % b) : ShorterLists D.aux 0 b c d F := by
  have f0 : 0 < f := by have := D.two; omega
  have b0 : 0 < b := by omega
  have le : b ≤ f := Nat.le_of_dvd f0 bf
  obtain ⟨r1, r2⟩ := D.room
  have data : ∀ u < b, ∀ i, 0 < i → i < f + b → (¬ f ∣ i ∨ i = f ∧ c < ω.width) → u ≤ c + i →
      ¬ (b ∣ i ∧ (u : ZMod b) = (c : ZMod b) - ω.width) →
      SkewExistenceAyb.ent D.orig.turn.xM i (N₀ - (i + c - u)) = F u i := by
    intro u ub i i0 ib _ ui om
    have cf := D.bound
    have h := L.lists u ub i i0 (by omega) (by omega) (fun u0 bi => om ⟨bi, by
      rw [u0, Nat.cast_zero, hc, ZMod.natCast_mod, sub_self]⟩) (by omega)
    rwa [show N₀ + u - (0 + c) - i = N₀ - (i + c - u) by omega] at h
  have reflect : ∀ u < b, ∀ z : ZMod b, F u (u - (0 : ℕ) - z) = -F u z := L.reflect
  obtain ⟨reach, lists⟩ := shorterLists_entries D (b := b) (H := 0) (c := c) bf cb hc
    (zero_add c) data reflect
  have sp : c ≤ N ∧ b ∣ N - c := by
    have cw : c ≤ ω.width := hc ▸ Nat.mod_le _ _
    refine ⟨by have := width_lt_of_legal hω D.pitch; omega, ?_⟩
    have e : N - c = span T * f + b * (ω.width / b) := by
      have := Nat.mod_add_div ω.width b
      have := D.spanN
      omega
    rw [e]
    exact dvd_add (bf.mul_left _) (dvd_mul_right _ _)
  exact { L with span := sp, reach := reach, lists := lists }

/-- **`lem:center-reading` at `w = η > 0` from `lem:two-offsets`**: given the original words with
their measurements `eq:shorter-lists` at equal displacement, the restricted growth of the lists to
`b` and `TwoOffsetsLongStatement`, every realization of `ω` with an outer of span at least two has
a proper chart at `b`. -/
theorem center_reading_of_twoOffsets (two : TwoOffsetsLongStatement) {c d : ℕ}
    (D : Original hω f c auxOuter S S' N N₀) {F : ℕ → ZMod b → HField}
    (L : ShorterLists D.orig 0 b c d F) (grow : OffsetGrowth F 0 d b) (bf : b ∣ f)
    (bf2 : 2 * b ≤ f) (cb : c < b) (hc : c = ω.width % b) {A : Diagram}
    (hA : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose A) ∧ χ.period = b := by
  have hp := D.pitch
  have wf := width_lt_of_legal hω hp
  have eN : N = 5 * f + ω.width := by rw [D.spanN, span_auxOuter]
  have long := longInterval_aux hω hp D.two D.card (b := b) (c := c) (d := d) bf2
    (hc ▸ Nat.mod_le _ _)
  rw [← eN] at long
  obtain ⟨χ, h1, h2, h3, -⟩ := two _ _ N b c d D.aux F D.aux.left
    (shorterLists_aux D L bf cb hc) grow long
  obtain ⟨s, t, hph⟩ := exists_phases hω
  exact center_reading_of_aux_chart hω hp rfl wf hph bf h1 h2 h3 hA hs

end SkewExistenceAyb.Clocks.CenterCuts
