/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorHeatAxis

/-! # Real exterior stops and the second reading

The second seed below is obtained by swapping the actual two words; its
other-reading matrix is the same by skew transpose, not by equality of words.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorStops

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words Matrix
open SkewExistenceAyb.Induction.CapRead

/-- Swapping the original words preserves the actual other-reading matrix. -/
theorem swapped_turn_matrix {F G : Diagram} {N : ℕ} (h : Coequal F G N) :
    h.swap.turn.xM = h.turn.xM := by
  have transpose : h.swap.turn.xM = -(h.turn.xM)ᵀ := by
    have g : (cM (isConnectedSkew_rotate h.right) h.span_rightT)ᵀ =
        cM h.right h.span_right := by
      rw [cM_rotate h.right h.span_right h.span_rightT, Matrix.transpose_transpose]
    unfold Coequal.xM
    rw [Matrix.transpose_sub, g, ← cM_rotate h.left h.span_left h.span_leftT, neg_sub]
  rw [transpose, h.turn.xM_transpose, neg_neg]

/-- Swap the real cap data, retaining both original and turned cap pieces. -/
theorem swapped_cap {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) : Layers.CapData G F P Zs N t c where
  pair := E.pair.swap
  left := E.left
  right := E.right
  room := E.room
  lag := Ne.symm E.lag
  capF := E.capG
  capG := E.capF
  capFs := E.capGs
  capGs := E.capFs

/-- The swapped actual reading has the same physical profiles, omissions,
reflection and blanks, with no assertion that the original words agree. -/
theorem swapped_lists {F G : Diagram} {N t b c d a : ℕ} {h : Coequal F G N}
    {f : ℕ → ZMod b → HField} (C : CapLists h t b c d a f) :
    CapLists h.swap t b c d a f where
  pos := C.pos
  le := C.le
  lt := C.lt
  dvd := C.dvd
  room := C.room
  reach := by
    intro i T hi ht high fit
    rw [swapped_turn_matrix h]
    exact C.reach i T hi ht high fit
  lists := by
    intro v vb i hi ht low fit safe row
    rw [swapped_turn_matrix h]
    exact C.lists v vb i hi ht low fit safe row
  reflect := C.reflect
  lead_period := C.lead_period
  lead_least := C.lead_least
  lead_blank := C.lead_blank
  lower_blank := C.lower_blank

/-- A genuine second ambient seed: the same actual cap data with the two
words swapped. The opposite matrix vanishes on the same measured support,
while the other-reading profiles agree pointwise by `swapped_turn_matrix`. -/
theorem swapped_seed {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f) :
    CapSetting G F P Zs N t c b d a f where
  cap := swapped_cap S.cap
  cb := S.cb
  bt := S.bt
  dvd_t := S.dvd_t
  grades := by
    intro i j hi hj low high
    change ent S.cap.pair.swap.xM i j = 0
    rw [S.cap.pair.ent_swap, S.grades i j hi hj low high, neg_zero]
  below := by
    intro i j low
    change ent S.cap.pair.swap.xM i j = 0
    rw [S.cap.pair.ent_swap, S.below i j low, neg_zero]
  lists := by
    change CapLists S.cap.pair.swap t b c d a f
    exact swapped_lists S.lists

/-- The actual global reach transports to the swapped seed through the
matrix identity; no additional reach is postulated. -/
theorem swapped_seed_reach {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0) :
    ∀ i j, i+j+(c-a) < N → ent (swapped_seed S).cap.pair.turn.xM i j = 0 := by
  intro i j low
  change ent S.cap.pair.swap.turn.xM i j = 0
  rw [swapped_turn_matrix S.cap.pair]
  exact r i j low

/-- The two actual words supply separately fitted natural stops, and the
swapped word supplies a real second seed with exactly the same other-reading
matrix. No equality of the words themselves is asserted. -/
theorem actual_two_word_stops {F G P Zs : Diagram} {N t b c d a : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (headF : NaturalHead F N t c b) (headG : NaturalHead G N t c b) :
    ∃ LF LG, TwoCapsContinuationFit.StopAt F N t c b LF ∧
      TwoCapsContinuationFit.StopAt G N t c b LG ∧
      CapSetting G F P Zs N t c b d a f ∧
      S.cap.pair.swap.turn.xM = S.cap.pair.turn.xM := by
  obtain ⟨LF, stopF⟩ := TwoCapsContinuationFit.exists_actual_stop headF
  obtain ⟨LG, stopG⟩ := TwoCapsContinuationFit.exists_actual_stop headG
  exact ⟨LF, LG, stopF, stopG, swapped_seed S, swapped_turn_matrix S.cap.pair⟩

/-- Every genuine natural stop lies beyond the physical heat row `i<b`.
The two original stop cuts straddle that row on their own oriented words. -/
theorem actual_stops_straddle {F : Diagram} {N t c b i L R : ℕ}
    (forward : TwoCapsContinuationFit.StopAt F N t c b L)
    (turned : TwoCapsContinuationFit.StopAt (rotate F) N t c b R)
    (ib : i < b) :
    i < L ∧ i < R ∧ i ≤ L-1 ∧ i ≤ R-1 ∧
      IsCut F (L-1) ∧ IsCut (rotate F) (R-1) := by
  exact ⟨by have := forward.b_le; omega, by have := turned.b_le; omega,
    by have := forward.b_le; omega, by have := turned.b_le; omega,
    forward.original_stop, turned.original_stop⟩

/-- A stop may be shortened to a real earlier cut only when every early
item's true closing is already at or before that cut. -/
theorem shorten_to_actual_cut {F : Diagram} {N t c b L Z : ℕ}
    (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (cut : IsCut F Z) (short : Z+1 ≤ L) (head : c < Z+1) (wide : b ≤ Z+1)
    (allClosed : ∀ A E, IsPositiveItem (wordX F) (wordY F) A E → A < b → E ≤ Z) :
    TwoCapsContinuationFit.StopAt F N t c b (Z+1) where
  c_lt := head
  b_le := wide
  fit := by have := S.fit; omega
  original_stop := by simpa using cut
  words := by
    intro k ck kZ
    exact S.words k ck (by omega)
  closings := by
    intro A E item early
    have := allClosed A E item early
    omega

/-- A named outermost early item's true closing supplies the admissible
shorter stop; the maximal-closing condition is explicit. -/
theorem shorten_to_last_actual_item {F : Diagram} {N t c b L A Z : ℕ}
    (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (item : IsPositiveItem (wordX F) (wordY F) A Z) (early : A < b)
    (head : c < Z+1) (wide : b ≤ Z+1)
    (allClosed : ∀ A' E, IsPositiveItem (wordX F) (wordY F) A' E → A' < b → E ≤ Z) :
    TwoCapsContinuationFit.StopAt F N t c b (Z+1) := by
  have ZL := S.closings A Z item early
  have cut : IsCut F Z := ⟨by have := S.original_stop.1; omega, item.ret⟩
  exact shorten_to_actual_cut S cut (by omega) head wide allClosed

/-- If one actual early item reaches both the head width and pitch, the
finite set of early-item closings has a maximum. That actual maximum produces
a canonical shorter stop and retains every early item's true closing. -/
theorem exists_last_early_stop {F : Diagram} {N t c b L : ℕ}
    (S : TwoCapsContinuationFit.StopAt F N t c b L)
    (witness : ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧ A < b ∧
      c < Z+1 ∧ b ≤ Z+1) :
    ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧ A < b ∧ Z < L ∧
      TwoCapsContinuationFit.StopAt F N t c b (Z+1) ∧
      ∀ A' E, IsPositiveItem (wordX F) (wordY F) A' E → A' < b → E ≤ Z := by
  classical
  obtain ⟨A₀, Z₀, item₀, early₀, head₀, wide₀⟩ := witness
  let ends : Finset ℕ := (Finset.range L).filter fun Z =>
    ∃ A, A < b ∧ IsPositiveItem (wordX F) (wordY F) A Z
  have z₀L : Z₀ < L := S.closings A₀ Z₀ item₀ early₀
  have z₀mem : Z₀ ∈ ends := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z₀L, A₀, early₀, item₀⟩
  have nonempty : ends.Nonempty := ⟨Z₀, z₀mem⟩
  let Z := ends.max' nonempty
  have Zmem : Z ∈ ends := ends.max'_mem nonempty
  have ZL : Z < L := (Finset.mem_range.mp (Finset.mem_filter.mp Zmem).1)
  obtain ⟨A, early, item⟩ := (Finset.mem_filter.mp Zmem).2
  have maximal : ∀ A' E, IsPositiveItem (wordX F) (wordY F) A' E → A' < b → E ≤ Z := by
    intro A' E other early'
    have EL := S.closings A' E other early'
    have Emem : E ∈ ends := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr EL, A', early', other⟩
    exact ends.le_max' E Emem
  have zle : Z₀ ≤ Z := ends.le_max' Z₀ z₀mem
  refine ⟨A, Z, item, early, ZL, ?_, maximal⟩
  exact shorten_to_last_actual_item S item early (by omega) (by omega) maximal

/-- A common real closing of the last early items on a word and its turn
produces ordered stops of exactly the same width. Each maximality condition
concerns that word's actual items only. -/
theorem stops_at_common_actual_closing
    {D : Diagram} {N t c b L R A A' Z bound : ℕ}
    (forward : TwoCapsContinuationFit.StopAt D N t c b L)
    (turned : TwoCapsContinuationFit.StopAt (rotate D) N t c b R)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b)
    (turnedItem : IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) A' Z)
    (turnedEarly : A' < b)
    (head : c < Z+1) (wide : b ≤ Z+1) (short : Z+1 ≤ bound)
    (forwardLast : ∀ p z, IsPositiveItem (wordX D) (wordY D) p z → p < b → z ≤ Z)
    (turnedLast : ∀ p z, IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) p z →
      p < b → z ≤ Z) :
    TwoCapsContinuationFit.StopAt D N t c b (Z+1) ∧
    TwoCapsContinuationFit.StopAt (rotate D) N t c b (Z+1) ∧ Z+1 ≤ bound := by
  exact ⟨shorten_to_last_actual_item forward item early head wide forwardLast,
    shorten_to_last_actual_item turned turnedItem turnedEarly head wide turnedLast, short⟩

/-- Ordered, not necessarily coincident, real maximal closings also produce
the required pair of short stops. -/
theorem stops_at_ordered_actual_closings
    {D : Diagram} {N t c b L R A A' Z Z' bound : ℕ}
    (forward : TwoCapsContinuationFit.StopAt D N t c b L)
    (turned : TwoCapsContinuationFit.StopAt (rotate D) N t c b R)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b)
    (turnedItem : IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) A' Z')
    (turnedEarly : A' < b)
    (head : c < Z+1) (wide : b ≤ Z+1)
    (turnedHead : c < Z'+1) (turnedWide : b ≤ Z'+1)
    (ordered : Z ≤ Z') (short : Z'+1 ≤ bound)
    (forwardLast : ∀ p z, IsPositiveItem (wordX D) (wordY D) p z → p < b → z ≤ Z)
    (turnedLast : ∀ p z, IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) p z →
      p < b → z ≤ Z') :
    TwoCapsContinuationFit.StopAt D N t c b (Z+1) ∧
    TwoCapsContinuationFit.StopAt (rotate D) N t c b (Z'+1) ∧
      Z+1 ≤ Z'+1 ∧ Z'+1 ≤ bound := by
  exact ⟨shorten_to_last_actual_item forward item early head wide forwardLast,
    shorten_to_last_actual_item turned turnedItem turnedEarly turnedHead turnedWide turnedLast,
    by omega, short⟩

/-- The last-strip geometry converts the physical closing bound `Z+1≤b+c`
into precisely the heat-axis budget, without moving the closing. -/
theorem actual_closing_pays_last_strip {t b c a J s T Z : ℕ} {x : ℤ}
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (short : Z+1 ≤ b+c) :
    Z+1 ≤ b+(((c-a)+s)-T) :=
  TwoCapsExteriorHeatAxis.short_head_pays_heat_budget row col before short

/-- The actual early-item width bound produces a short natural stop, rather
than assuming that an arbitrary continuation stops early. -/
theorem exists_short_actual_stop {F : Diagram} {N t c b bound : ℕ}
    (H : NaturalHead F N t c b)
    (witness : ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧ A < b ∧
      c < Z+1 ∧ b ≤ Z+1)
    (allShort : ∀ A Z, IsPositiveItem (wordX F) (wordY F) A Z → A < b → Z+1 ≤ bound) :
    ∃ A Z, IsPositiveItem (wordX F) (wordY F) A Z ∧ A < b ∧
      TwoCapsContinuationFit.StopAt F N t c b (Z+1) ∧ Z+1 ≤ bound ∧
      ∀ A' E, IsPositiveItem (wordX F) (wordY F) A' E → A' < b → E ≤ Z := by
  obtain ⟨L, S⟩ := TwoCapsContinuationFit.exists_actual_stop H
  obtain ⟨A, Z, item, early, _, stopped, maximum⟩ := exists_last_early_stop S witness
  exact ⟨A, Z, item, early, stopped, allShort A Z item early, maximum⟩

/-- Two real touched items on a word and its turn supply the heat cuts when
their true closings straddle the tested row in the stated order. -/
def heatCutsFromActualItems {D : Diagram} {N t c b L R A Z A' Z' i bound : ℕ}
    (forward : TwoCapsContinuationFit.StopAt D N t c b L)
    (turned : TwoCapsContinuationFit.StopAt (rotate D) N t c b R)
    (item : IsPositiveItem (wordX D) (wordY D) A Z) (early : A < b)
    (turnedItem : IsPositiveItem (wordX (rotate D)) (wordY (rotate D)) A' Z')
    (turnedEarly : A' < b) (row : i ≤ Z) (aligned : Z ≤ Z') (short : Z' < bound) :
    TwoCapsExteriorHeatAxis.HeatCuts D i bound where
  forward := Z
  backward := Z'
  forwardCut := ⟨by have h := forward.closings A Z item early
                    have hspan := forward.original_stop.1
                    omega, item.ret⟩
  backwardCut := ⟨by have h := turned.closings A' Z' turnedItem turnedEarly
                     have hspan := turned.original_stop.1
                     omega, turnedItem.ret⟩
  rowFits := row
  unitFits := aligned
  beforeBound := short

/-- One genuine second ambient seed is the actual swapped comparison. Once
the four real stops satisfy the explicit short/order conditions, the full
cut-row ordered comparison follows with no separately assumed second profile
or matched-cap unit. -/
theorem actual_swapped_exterior_ordered
    {F G P Zs : Diagram} {N t b c d a LF RF LG RG : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (leftStop : TwoCapsContinuationFit.StopAt F N t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F) N t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G)) N t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J < t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+(((c-a)+s)-T))
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+(((c-a)+s)-T)) :
    let B₁ := S.cap.pair.turn.board (c-a) r
    let B₂ := (swapped_seed S).cap.pair.turn.board (c-a) (swapped_seed_reach S r)
    B₁.deriv (t+c) (N-J) (N-((c-a)+s)) =
      B₂.deriv (t+c) (N-J) (N-((c-a)+s)) ∧
    quadPart B₁.X (t+c) (N-J) (N-((c-a)+s)) =
      quadPart B₂.X (t+c) (N-J) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+N+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N+N+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u := by
  have self : Coequal P P (t+c) :=
    ⟨S.cap.left, S.cap.left, rfl, S.cap.capF.span_P⟩
  exact TwoCapsExteriorHeatAxis.paired_exterior_ordered_from_stops S (swapped_seed S)
    self r (swapped_seed_reach S r) ambientRoom ambientRoom
    leftStop leftTurnStop rightStop rightTurnStop dir edge fullDirection row col (by omega)
    leftAligned leftShort rightAligned rightShort

/-- A concrete matched-closing branch: the last early item on each of the
four actual headings has a true common closing with its turn. Those physical
closings produce the short ordered stops and the swapped ambient comparison. -/
theorem swapped_exterior_from_common_closings
    {F G P Zs : Diagram} {N t b c d a ZF ZG AF AF' AG AG' : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField} (S : CapSetting F G P Zs N t c b d a f)
    (r : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    (ambientRoom : 2*t+c ≤ N)
    (headF : NaturalHead F N t c b) (headFt : NaturalHead (rotate F) N t c b)
    (headGt : NaturalHead (rotate G) N t c b) (headGtt : NaturalHead (rotate (rotate G)) N t c b)
    (itemF : IsPositiveItem (wordX F) (wordY F) AF ZF) (earlyF : AF < b)
    (itemFt : IsPositiveItem (wordX (rotate F)) (wordY (rotate F)) AF' ZF) (earlyFt : AF' < b)
    (itemGt : IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) AG ZG) (earlyGt : AG < b)
    (itemGtt : IsPositiveItem (wordX (rotate (rotate G))) (wordY (rotate (rotate G))) AG' ZG)
    (earlyGtt : AG' < b)
    (headFfit : c < ZF+1) (wideF : b ≤ ZF+1)
    (headGfit : c < ZG+1) (wideG : b ≤ ZG+1)
    (lastF : ∀ p z, IsPositiveItem (wordX F) (wordY F) p z → p < b → z ≤ ZF)
    (lastFt : ∀ p z, IsPositiveItem (wordX (rotate F)) (wordY (rotate F)) p z → p < b → z ≤ ZF)
    (lastGt : ∀ p z, IsPositiveItem (wordX (rotate G)) (wordY (rotate G)) p z → p < b → z ≤ ZG)
    (lastGtt : ∀ p z, IsPositiveItem (wordX (rotate (rotate G))) (wordY (rotate (rotate G))) p z →
      p < b → z ≤ ZG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J < t)
    (shortF : ZF+1 ≤ b+(((c-a)+s)-T)) (shortG : ZG+1 ≤ b+(((c-a)+s)-T)) :
    let B₁ := S.cap.pair.turn.board (c-a) r
    let B₂ := (swapped_seed S).cap.pair.turn.board (c-a) (swapped_seed_reach S r)
    IsCut F ZF ∧ IsCut (rotate F) ZF ∧
    IsCut (rotate G) ZG ∧ IsCut (rotate (rotate G)) ZG ∧
    B₁.deriv (t+c) (N-J) (N-((c-a)+s)) =
      B₂.deriv (t+c) (N-J) (N-((c-a)+s)) ∧
    quadPart B₁.X (t+c) (N-J) (N-((c-a)+s)) =
      quadPart B₂.X (t+c) (N-J) (N-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N+N+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N+N+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u := by
  obtain ⟨LF, sF⟩ := TwoCapsContinuationFit.exists_actual_stop headF
  obtain ⟨RF, sFt⟩ := TwoCapsContinuationFit.exists_actual_stop headFt
  obtain ⟨LG, sGt⟩ := TwoCapsContinuationFit.exists_actual_stop headGt
  obtain ⟨RG, sGtt⟩ := TwoCapsContinuationFit.exists_actual_stop headGtt
  have stopsF := stops_at_common_actual_closing sF sFt itemF earlyF itemFt earlyFt
    headFfit wideF shortF lastF lastFt
  have stopsG := stops_at_common_actual_closing sGt sGtt itemGt earlyGt itemGtt earlyGtt
    headGfit wideG shortG lastGt lastGtt
  have ordered := actual_swapped_exterior_ordered S r ambientRoom stopsF.1 stopsF.2.1
    stopsG.1 stopsG.2.1 dir edge fullDirection row col before le_rfl stopsF.2.2 le_rfl stopsG.2.2
  have cutF : IsCut F ZF := by simpa using stopsF.1.original_stop
  have cutFt : IsCut (rotate F) ZF := by simpa using stopsF.2.1.original_stop
  have cutGt : IsCut (rotate G) ZG := by simpa using stopsG.1.original_stop
  have cutGtt : IsCut (rotate (rotate G)) ZG := by simpa using stopsG.2.1.original_stop
  exact ⟨cutF, cutFt, cutGt, cutGtt, ordered⟩

end SkewExistenceAyb.Placements.TwoCapsExteriorStops
