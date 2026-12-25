/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Placements.TwoCapsExteriorLowUnits
import SkewExistenceAyb.CutDomains.LeafSlabs

/-! # The real heat axis on the last exterior strip

The positive-row zero-input entry is controlled by actual cuts on the word and
its turn. The input zero is retained as a heat column, not replaced by a
completed profile or an artificial zero.
-/

namespace SkewExistenceAyb.Placements.TwoCapsExteriorHeatAxis

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words
open SkewExistenceAyb.Induction.CapRead SkewExistenceAyb.CutDomains
open SkewExistenceAyb.Boxes
open PowerSeries (coeff)

/-- Actual forward and turned cuts containing a heat row, both strictly below
the letter cutoff. -/
structure HeatCuts (D : Diagram) (i bound : ℕ) where
  forward : ℕ
  backward : ℕ
  forwardCut : IsCut D forward
  backwardCut : IsCut (rotate D) backward
  rowFits : i ≤ forward
  unitFits : forward ≤ backward
  beforeBound : backward < bound

/-- The real zero-input kernel entry uses only letters below `bound`, from the
actual forward cut and actual low unit on the turned cut. -/
theorem individual_heat_cutoff {D : Diagram} {N i bound : ℕ}
    (hD : IsConnectedSkew D) (hN : span D = N) (cuts : HeatCuts D i bound)
    {n : ℕ} (hn : bound ≤ n) :
    dh n.toPNat' (ent (cM hD hN) i N) = 0 := by
  have npos : 0 < n := by have := cuts.beforeBound; omega
  have nval : ((n.toPNat' : ℕ+) : ℕ) = n := by
    rw [Nat.toPNat'_coe, ite_eq_left npos]
  have H := kap_dh_zero hD hN (e := cuts.forward) (x := i) (j := 0)
    cuts.forwardCut n.toPNat' (by rw [nval]; have := cuts.beforeBound; have := cuts.unitFits; omega)
    cuts.rowFits (by omega) (fun k hk => ?_)
  · simpa only [kap, Nat.sub_zero] using H
  · apply prefix_dh_zero (isConnectedSkew_rotate hD) cuts.backwardCut n.toPNat'
      (by rw [nval]; have := cuts.beforeBound; omega)
    have := cuts.unitFits
    omega

/-- Genuine stopped continuations of a word and its turn supply the two real
cuts when the heat row is covered and the turned stop remains below the
letter bound. -/
def heatCutsOfStops {D : Diagram} {N t c b i bound L R : ℕ}
    (forwardStop : TwoCapsContinuationFit.StopAt D N t c b L)
    (backwardStop : TwoCapsContinuationFit.StopAt (rotate D) N t c b R)
    (row : i < L) (aligned : L ≤ R) (short : R ≤ bound) : HeatCuts D i bound where
  forward := L-1
  backward := R-1
  forwardCut := forwardStop.original_stop
  backwardCut := backwardStop.original_stop
  rowFits := by omega
  unitFits := by omega
  beforeBound := by have := backwardStop.c_lt; omega

/-- The oriented difference's actual zero-input entry obeys the cutoff when
both words have the indicated real forward and turned cuts. -/
theorem difference_heat_cutoff {F G : Diagram} {N i bound : ℕ}
    (h : Coequal F G N) (leftCuts : HeatCuts F i bound) (rightCuts : HeatCuts G i bound)
    {n : ℕ} (hn : bound ≤ n) :
    dh n.toPNat' (ent h.xM i N) = 0 := by
  rw [h.ent_xM, dh_sub,
    individual_heat_cutoff h.right h.span_right rightCuts hn,
    individual_heat_cutoff h.left h.span_left leftCuts hn, sub_self]

/-- One actual seed supplies the needed heat-axis cutoff once its four real
oriented stopped pieces cover the positive row and fit before the bound. -/
theorem seed_heat_cutoff_from_stops
    {F G P Zs : Diagram} {N t b c d a i bound LF RF LG RG : ℕ}
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (leftStop : TwoCapsContinuationFit.StopAt F N t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F) N t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G)) N t c b RG)
    (leftRow : i < LF) (leftAligned : LF ≤ RF) (leftShort : RF ≤ bound)
    (rightRow : i < LG) (rightAligned : LG ≤ RG) (rightShort : RG ≤ bound) :
    ∀ n : ℕ, bound ≤ n → dh n.toPNat' (ent S.cap.pair.turn.xM i N) = 0 := by
  have leftCuts := heatCutsOfStops leftStop leftTurnStop leftRow leftAligned leftShort
  have rightCuts := heatCutsOfStops rightStop rightTurnStop rightRow rightAligned rightShort
  intro n hn
  exact difference_heat_cutoff S.cap.pair.turn leftCuts rightCuts hn

/-- The actual last-strip zero-input row satisfies heat annihilation with
its real paired unit through exactly the fitted degree `w`. -/
theorem exterior_real_heat_balance
    {F G P Zs : Diagram} {N t b c d a : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (ambientHr : ∀ i j, i+j+(c-a) < N → ent S.cap.pair.turn.xM i j = 0)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t) :
    let i := t+c-J
    let w := ((c-a)+s)-T
    (∑ k ∈ Finset.range (w+1),
      S.cap.pair.turn.rx i k * coeff k (wS S.cap.pair.turn.left)) =
      -∑ k ∈ Finset.range w,
        (coeff i (qS S.cap.pair.turn.right (k+1).toPNat') -
          coeff i (qS S.cap.pair.turn.left (k+1).toPNat')) * hK (k+1) := by
  have spanRoom := S.cap.room
  have physical := TwoCapsExteriorLowUnits.cut_profile_actual_zero_input S dir fullDirection row col before
  have ib : t+c-J < b := physical.2.1
  have short := S.cb
  have room := S.lists.room
  have wEq : ((c-a)+s)-T = (t+c-J)+(c-a) := by omega
  have reach : S.cap.pair.turn.ReachLE (c-a) := by
    intro i j hi hj low
    exact ambientHr i j (by omega)
  have H := S.cap.pair.turn.heat_column reach (i := t+c-J)
    (n := (((c-a)+s)-T)+1) (by omega) (by omega)
  dsimp only
  simpa only [wEq] using H

/-- On the last strip the used derivative grade is at least `c`; hence a
genuine stop of width at most `b+c` automatically meets the heat cutoff. -/
theorem short_head_pays_heat_budget {t b c a J s T R : ℕ} {x : ℤ}
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T)
    (before : J ≤ t) (shortStop : R ≤ b+c) :
    R ≤ b+(((c-a)+s)-T) := by omega

/-- The paper's last-strip heat row has its cutoff from four actual short
stops. Its row fit is derived from `i<b` and each stop's `b≤L`; it is not an
additional assumed fit. -/
theorem exterior_heat_cutoff_from_short_stops
    {F G P Zs : Diagram} {N t b c d a LF RF LG RG : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (leftStop : TwoCapsContinuationFit.StopAt F N t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F) N t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G)) N t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+(((c-a)+s)-T))
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+(((c-a)+s)-T)) :
    ∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (ent S.cap.pair.turn.xM (t+c-J) N) = 0 := by
  have physical := TwoCapsExteriorLowUnits.cut_profile_actual_zero_input S dir fullDirection row col before
  have ib : t+c-J < b := physical.2.1
  exact seed_heat_cutoff_from_stops S leftStop leftTurnStop rightStop rightTurnStop
    (by have := leftStop.b_le; omega) leftAligned leftShort
    (by have := rightStop.b_le; omega) rightAligned rightShort

/-- The actual short stops pay the exact profile-letter cutoff, without
setting the positive-row zero-input entry to zero. -/
theorem exterior_profile_letters_from_short_stops
    {F G P Zs : Diagram} {N t b c d a LF RF LG RG : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (leftStop : TwoCapsContinuationFit.StopAt F N t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F) N t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G)) N t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+(((c-a)+s)-T))
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+(((c-a)+s)-T)) :
    ∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0 := by
  apply (TwoCapsExteriorLowUnits.cutoff_iff_actual_zero_input S dir fullDirection row col before).2
  exact exterior_heat_cutoff_from_short_stops S leftStop leftTurnStop rightStop rightTurnStop
    dir fullDirection row col before leftAligned leftShort rightAligned rightShort

/-- A concrete short-head version: both real turned stops have width at most
`b+c`, so the needed letter bound follows from the last-strip geometry. -/
theorem exterior_letters_from_short_heads
    {F G P Zs : Diagram} {N t b c d a LF RF LG RG : ℕ} [NeZero b]
    {f : ℕ → ZMod b → HField}
    (S : CapSetting F G P Zs N t c b d a f)
    (leftStop : TwoCapsContinuationFit.StopAt F N t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F) N t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G) N t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G)) N t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+c)
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+c) :
    ∀ n : ℕ, b+(((c-a)+s)-T) ≤ n →
      dh n.toPNat' (f (((c-a)+s)-T) (t+c : ℕ)) = 0 :=
  exterior_profile_letters_from_short_stops S leftStop leftTurnStop rightStop rightTurnStop
    dir fullDirection row col before leftAligned (short_head_pays_heat_budget row col before leftShort)
    rightAligned (short_head_pays_heat_budget row col before rightShort)

/-- The physical short-stop branch discharges both missing inputs of the
paired exterior ordered equation: the heat cutoff and the common low units. -/
theorem paired_exterior_ordered_from_stops
    {F₁ G₁ P₁ Z₁ F₂ G₂ P₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a LF RF LG RG : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P₁ Z₁ N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ P₂ Z₂ N₂ t c b d a f)
    (matchedCaps : Coequal P₁ P₂ (t+c))
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    (leftStop : TwoCapsContinuationFit.StopAt F₁ N₁ t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F₁) N₁ t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G₁) N₁ t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G₁)) N₁ t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+(((c-a)+s)-T))
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+(((c-a)+s)-T)) :
    let B₁ := S₁.cap.pair.turn.board (c-a) r₁
    let B₂ := S₂.cap.pair.turn.board (c-a) r₂
    B₁.deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      B₂.deriv (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    quadPart B₁.X (t+c) (N₁-J) (N₁-((c-a)+s)) =
      quadPart B₂.X (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u := by
  have letters := exterior_profile_letters_from_short_stops S₁ leftStop leftTurnStop rightStop
    rightTurnStop dir fullDirection row col before leftAligned leftShort rightAligned rightShort
  exact TwoCapsExteriorQuadratic.two_seed_cut_ordered S₁ S₂ r₁ r₂ room₁ room₂ dir edge fullDirection
    row col before (TwoCapsExteriorLowUnits.ambient_inverse_units_from_matched_caps S₁ S₂ matchedCaps)
    letters

/-- The same stopped comparison when the second seed uses the actual opposite
cap `Zs`: the matching of the two cap units is produced by `capPair`, not
assumed separately. -/
theorem opposite_seed_ordered_from_stops
    {F₁ G₁ P Zs F₂ G₂ Z₂ : Diagram}
    {N₁ N₂ t b c d a LF RF LG RG : ℕ} [NeZero b] {f : ℕ → ZMod b → HField}
    (S₁ : CapSetting F₁ G₁ P Zs N₁ t c b d a f)
    (S₂ : CapSetting F₂ G₂ Zs Z₂ N₂ t c b d a f)
    (r₁ : ∀ i j, i+j+(c-a) < N₁ → ent S₁.cap.pair.turn.xM i j = 0)
    (r₂ : ∀ i j, i+j+(c-a) < N₂ → ent S₂.cap.pair.turn.xM i j = 0)
    (room₁ : 2*t+c ≤ N₁) (room₂ : 2*t+c ≤ N₂)
    (leftStop : TwoCapsContinuationFit.StopAt F₁ N₁ t c b LF)
    (leftTurnStop : TwoCapsContinuationFit.StopAt (rotate F₁) N₁ t c b RF)
    (rightStop : TwoCapsContinuationFit.StopAt (rotate G₁) N₁ t c b LG)
    (rightTurnStop : TwoCapsContinuationFit.StopAt (rotate (rotate G₁)) N₁ t c b RG)
    {x : ℤ} {J s T : ℕ} (dir : (c-a)+s ≤ b) (edge : s = b → 0 < T)
    (fullDirection : (c-a)+s = b → 0 < T)
    (row : ((t+c : ℕ) : ℤ) = x+s) (col : (J : ℤ) = x+T) (before : J ≤ t)
    (leftAligned : LF ≤ RF) (leftShort : RF ≤ b+(((c-a)+s)-T))
    (rightAligned : LG ≤ RG) (rightShort : RG ≤ b+(((c-a)+s)-T)) :
    let B₁ := S₁.cap.pair.turn.board (c-a) r₁
    let B₂ := S₂.cap.pair.turn.board (c-a) r₂
    B₁.deriv (t+c) (N₁-J) (N₁-((c-a)+s)) =
      B₂.deriv (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    quadPart B₁.X (t+c) (N₁-J) (N₁-((c-a)+s)) =
      quadPart B₂.X (t+c) (N₂-J) (N₂-((c-a)+s)) ∧
    (∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₁.arms x T ((c-a)+s) (t+c) J u) =
      ∑ u ∈ Finset.range (N₁+N₂+(c-a)+1), B₂.arms x T ((c-a)+s) (t+c) J u :=
  paired_exterior_ordered_from_stops S₁ S₂ (capPair S₁.cap) r₁ r₂ room₁ room₂
    leftStop leftTurnStop rightStop rightTurnStop dir edge fullDirection row col before
    leftAligned leftShort rightAligned rightShort

/-- A real two-cap pair exists on the actual end fragments, in the orientation
used by the coequal low-unit argument. -/
theorem physical_opposite_pair {F G P Zs : Diagram} {N t c : ℕ}
    (E : Layers.CapData F G P Zs N t c) :
    Coequal P (rotate Zs) (t+c) ∧ Coequal P Zs (t+c) :=
  ⟨(Layers.cap_input E).1, capPair E⟩

end SkewExistenceAyb.Placements.TwoCapsExteriorHeatAxis
