/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Center
import SkewExistenceAyb.CellComp.EmptyPairs
import SkewExistenceAyb.CellsSec.Inner
import SkewExistenceAyb.Offsets.LongPlacement

/-!
# `lem:center-reading` in all cases, and its single-inner form

`sec:centers`.  The data of the lemma are read on the rows `0 < i < f + b` of a comparison of
`ω ∘ S` with `ω ∘ S'^*` (`CenterData`), which passes to the auxiliary `ω ∘ (+ + a − a −)`.  A
chart of the auxiliary at `b` then gives ordered bounds at `b` on every composite through `ω`
(`aux_bounds`).  The chart comes from

* `lem:two-cuts` at `ε = 0`, `g = b`;
* `lem:two-offsets` at `ρ = ε > 0` (`TwoOffsetsLongStatement`);
* the long-item alternative of `subsec:empty-colors` at `ρ = ε = 0`, `g < b`;
* `AuxPlacementStatement` in the two remaining regimes: `prop:upper-chain` with
  `lem:short-slab` (`ε = 0 < ρ`, `g < b`) and `subsec:displaced-placements` (`ε > 0`, `ρ ≠ ε`).

`center_bounds_total` is the two-word form, `single_bounds` the single-inner form used for the
literal case of `lem:narrow-reference`, and `narrow_reference_full` their assembly.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.CellsSec SkewExistenceAyb.LastColumn SkewExistenceAyb.Layers
  SkewExistenceAyb.Clocks.CenterLists SkewExistenceAyb.Placements SkewExistenceAyb.Boxes

variable {F G P Z S S' : Diagram} {M N f g b ρ ε : ℕ} {B : ZMod g → HField}
  {Φ : ℕ → ZMod b → HField}

/-- Inputs which agree give equal log rows. -/
private theorem logRow_congr {A A' T T' : Diagram} (hA : IsConnectedSkew A)
    (hA' : IsConnectedSkew A') (hT : IsConnectedSkew T) (hT' : IsConnectedSkew T')
    (a : uA hA = uA hA') (t : uA hT = uA hT') (i : ℕ) : logRow hA hT i = logRow hA' hT' i := by
  have u : uS hA = uS hA' := by unfold uS; rw [a]
  have v : uS hT = uS hT' := by unfold uS; rw [t]
  unfold logRow zlog
  rw [u, v]

/-- Translates have the same inputs. -/
private theorem uA_translate {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (t : IsTranslate A A') : uA hA' = uA hA := by
  have s : span A' = span A := by
    obtain ⟨v, hv⟩ := t
    rw [hv, SkewGluing.span_translate]
  exact SkewExistenceAyb.uA_congr hA' hA s fun k hk => by
    have w := words_of_isTranslate hA t (k := k) (by omega)
    exact ⟨w.1.symm, w.2.symm⟩

/-- Ordered bounds pass to a translate. -/
private theorem obeys_translate {A A' : Diagram} (hA : IsConnectedSkew A) (t : IsTranslate A A')
    {lo up : Label → ℕ → ℤ} (o : Obeys b lo up A) : Obeys b lo up A' := by
  have s : span A' = span A := by
    obtain ⟨v, hv⟩ := t
    rw [hv, SkewGluing.span_translate]
  intro ℓ i hi
  have w := words_of_isTranslate hA t (k := i) (by omega)
  have e : support (wordX A') (wordY A') ℓ i = support (wordX A) (wordY A) ℓ i := by
    cases ℓ
    · simp only [SkewRestorationClock.Words.support, w.1]
    · exact w.2
  rw [e]
  exact o ℓ i (by omega)

/-- The kernels of translates agree. -/
private theorem cM_translate {A A' : Diagram} (hA : IsConnectedSkew A) (hA' : IsConnectedSkew A')
    (t : IsTranslate A A') (hN : span A = M) (hN' : span A' = M) : cM hA' hN' = cM hA hN :=
  FullDiagonal.cM_congr hA' hA hN' hN fun k hk => by
    have w := words_of_isTranslate hA t (k := k) (by omega)
    exact w

/-- **The data of `lem:center-reading`** on the opposed reading of `F`, `G`, on the rows
`0 < i < f + b`: `Measured` restricted to those rows, with the two endpoint zeros of the grades
below `ε - ρ`. -/
structure CenterData (h : Coequal F G M) (f g b ρ ε : ℕ) (B : ZMod g → HField)
    (Φ : ℕ → ZMod b → HField) : Prop where
  one_lt : 1 < g
  dvd : g ∣ b
  width : ε < g
  rem_lt : ρ < b
  primitive : CellsSec.Primitive B
  odd : ∀ x, B ((((ρ : ℤ) - ε : ℤ) : ZMod g) - x) = -B x
  blank : ∀ i : ℕ, 1 ≤ i → i ≤ ε → B (-(i : ZMod g)) = 0
  zero : ∀ x : ZMod b, Φ 0 x = B (ZMod.castHom dvd (ZMod g) x)
  reach : ∀ i, 0 < i → i < f + b → ∀ j : ℕ+, i + ε < (j : ℕ) →
    dh j (logRow h.left (isConnectedSkew_rotate h.right) i) = 0
  lists : ∀ v < b, ∀ i, 0 < i → i < f + b → v ≤ i + ε → i + ε - v < M →
    ¬(b ∣ i ∧ (b : ℤ) ∣ (v : ℤ) - ε + ρ) →
    SkewExistenceAyb.ent h.turn.xM i (M - (i + ε - v)) = Φ v (i : ZMod b)
  reflect : ∀ v, 0 < v → v < b → ∀ x : ZMod b,
    Φ v ((((ρ : ℤ) - ε + v : ℤ) : ZMod b) - x) = -Φ v x
  lower : ∀ v, 0 < v → v < ε → ∀ z : ℤ,
    ((v : ℤ) - ε ≤ z ∧ z ≤ -1) ∨ ((ρ : ℤ) - ε + v < z ∧ z ≤ ρ) → Φ v z = 0
  ends : ∀ v < b, v + ρ < ε →
    Φ v 0 = 0 ∧ Φ v (((ρ : ℤ) - ε + v : ℤ) : ZMod b) = 0

/-- The measured data on all proper rows restrict to the data of the center. -/
theorem CenterData.of_measured {h : Coequal F G M} (D : Measured h g b ρ ε B Φ)
    (long : f + b ≤ M) (ends : ∀ v < b, v + ρ < ε →
      Φ v 0 = 0 ∧ Φ v (((ρ : ℤ) - ε + v : ℤ) : ZMod b) = 0) :
    CenterData h f g b ρ ε B Φ :=
  ⟨D.one_lt, D.dvd, D.width, D.rem_lt, D.primitive, D.odd, D.blank, D.zero,
    fun i i0 ib => D.reach i i0 (by omega),
    fun v vb i i0 ib => D.lists v vb i i0 (by omega), D.reflect, D.lower, ends⟩

/-- **The data on the whole auxiliary comparison** of span `N`. -/
structure AuxData (h : Coequal F G N) (g b ρ ε : ℕ) (B : ZMod g → HField)
    (Φ : ℕ → ZMod b → HField) : Prop where
  one_lt : 1 < g
  dvd : g ∣ b
  width : ε < g
  rem_lt : ρ < b
  span : b ≤ N ∧ b ∣ N - ρ
  primitive : CellsSec.Primitive B
  odd : ∀ x, B ((((ρ : ℤ) - ε : ℤ) : ZMod g) - x) = -B x
  blank : ∀ i : ℕ, 1 ≤ i → i ≤ ε → B (-(i : ZMod g)) = 0
  zero : ∀ x : ZMod b, Φ 0 x = B (ZMod.castHom dvd (ZMod g) x)
  reach : ∀ i j, i + j + ε < N → SkewExistenceAyb.ent h.turn.xM i j = 0
  lists : ∀ u < b, ∀ i : ℕ, 0 < i → u ≤ ε + i → i + ε < N + u → i ≤ N →
    ¬(b ∣ i ∧ (u : ZMod b) = (ε : ZMod b) - ρ) →
    SkewExistenceAyb.ent h.turn.xM i (N - (i + ε - u)) = Φ u i
  reflect : ∀ u < b, ∀ z : ZMod b, Φ u (u + ρ - ε - z) = -Φ u z
  lower : ∀ v, 0 < v → v < ε → ∀ z : ℤ,
    ((v : ℤ) - ε ≤ z ∧ z ≤ -1) ∨ ((ρ : ℤ) - ε + v < z ∧ z ≤ ρ) → Φ v z = 0
  ends : ∀ v < b, v + ρ < ε →
    Φ v 0 = 0 ∧ Φ v (((ρ : ℤ) - ε + v : ℤ) : ZMod b) = 0

/-- **The claim of the paper on the auxiliary**, in the regime `R b g ρ ε`: from the data on the
whole comparison of `ω ∘ (+ + a − a −)` and the restricted growth, a proper chart at `b`.  Not
proved here. -/
def AuxPlacementStatement (R : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (ω : MarkedInner) (f N g b ρ ε : ℕ) (B : ZMod g → HField) (Φ : ℕ → ZMod b → HField)
    (h : Coequal (ω.compose auxOuter) (ω.compose (SkewGluing.rotate auxOuter)) N),
    ω.IsLegal → ω.period = f → b ∣ f → 2 * b ≤ f → ρ = ω.width % b → R b g ρ ε →
      AuxData h g b ρ ε B Φ → Growth g b ρ ε Φ →
        ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose auxOuter) ∧ χ.period = b

/-- The long positive item in the auxiliary realizes the empty-width placement, without
introducing a scalar or post comparison. -/
theorem aux_empty_chart {ω : MarkedInner} (hω : ω.IsLegal) (per : ω.period = f)
    (card : 2 ≤ ω.E.card) (room : 2 * b ≤ f)
    (h : Coequal (ω.compose auxOuter) (ω.compose (SkewGluing.rotate auxOuter)) N)
    (data : AuxData h g b 0 0 B Φ) (grow : Growth g b 0 0 Φ) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (ω.compose auxOuter) ∧ χ.period = b := by
  have g1 := data.one_lt
  have b0 : 0 < b := by have := data.rem_lt; omega
  have db := Nat.le_of_dvd b0 data.dvd
  have b2 : 2 ≤ b := by omega
  have : NeZero b := ⟨b0.ne'⟩
  have : NeZero g := ⟨by omega⟩
  have bN : b ∣ N := by simpa using data.span.2
  have lists : FullDiagonal.Lists h.turn 0 b Φ := by
    refine ⟨fun i j ht => data.reach i j ht, ?_, fun u hu => (Nat.not_lt_zero u hu).elim⟩
    intro u ub i ui iN _ off
    have private_pair : ¬(b ∣ i ∧ (u : ZMod b) = (0 : ZMod b) - 0) := by
      rintro ⟨di, hu⟩
      have uz : u = 0 := Nat.eq_zero_of_dvd_of_lt
        ((ZMod.natCast_eq_zero_iff _ _).1 (by simpa using hu)) ub
      exact off.elim (fun e => e ((ZMod.natCast_eq_zero_iff _ _).2 di)) (fun e => e uz)
    have ip : 0 < i := by
      by_contra! iz
      have iz' : i = 0 := by omega
      have uz : u = 0 := by omega
      exact private_pair ⟨by simp [iz'], by simp [uz]⟩
    have fit : i + 0 < N + u := by
      by_contra! nfit
      have iz : i = N := by omega
      have uz : u = 0 := by omega
      exact private_pair ⟨iz.symm ▸ bN, by simp [uz]⟩
    have arg : N + u - 0 - i = N - (i + 0 - u) := by omega
    rw [arg]
    exact data.lists u ub i ip (by omega) fit iN (by simpa using private_pair)
  have odd : ∀ i, B (-(↑(0 : ℕ) : ZMod g) - i) = -B i := by
    intro i
    simpa using data.odd i
  have zero : B 0 = 0 := by
    have eq := odd 0
    exact CharZero.eq_neg_self_iff.1 (by simpa using eq)
  obtain ⟨n, δ, top, base, steps, keeps, least⟩ :=
    Offsets.offset_growth_zero (c := 0) (offsetGrowth_of_growth grow data.dvd b0)
  have chain : FullDiagonal.Chain 0 g b B Φ :=
    ⟨by omega, data.dvd, data.zero, odd, fun k hk => by
      have : k = 0 := Nat.eq_zero_of_le_zero hk
      simpa [this] using zero,
      data.primitive, ⟨n, δ, base, top, steps, keeps, least⟩⟩
  have N5 : N = 5 * f + ω.width := by
    rw [← h.span_left, SkewRestorationClock.Strip.span_compose_nat hω per auxOuter_connected,
      span_auxOuter]
  have pos := Clocks.CenterCuts.aux_item hω per (by omega) card
  rw [show 3 * f + ω.width = f + (2 * f + ω.width) by omega] at pos
  obtain ⟨χ, legal, chart, pitch, -⟩ := hasEmptyChart_of_long_item lists chain b2 bN
    (FullDiagonal.itemWord_spec h.left pos (by rw [h.span_left]; omega)) pos (by omega)
  exact ⟨χ, legal, chart, pitch⟩

/-- The regime of `prop:upper-chain` and `lem:short-slab`. -/
def ZeroReachRegime (b g ρ ε : ℕ) : Prop := 0 < ρ ∧ ε = 0 ∧ g < b

/-- The regime of `subsec:displaced-placements`. -/
def DisplacedRegime (_b _g ρ ε : ℕ) : Prop := 0 < ε ∧ ρ ≠ ε

/-- The statements used by the center reading. -/
structure CenterInputs : Prop where
  twoOffsets : TwoOffsetsLongStatement
  zeroReach : AuxPlacementStatement ZeroReachRegime
  displaced : AuxPlacementStatement DisplacedRegime

/-- **`lem:center-reading` on a marked inner.**  Data on the rows `0 < i < f + b` of a comparison
of `ω ∘ S` with the turn of `ω ∘ S'^*` give ordered bounds at `b`, the same on every composite
through `ω` with an outer of span at least two. -/
theorem aux_bounds (inputs : CenterInputs) {ω : MarkedInner} (hω : ω.IsLegal)
    (per : ω.period = f) (card : 2 ≤ ω.E.card) (bf : b ∣ f) (ltf : b < f)
    (hS : IsConnectedSkew S) (hS' : IsConnectedSkew S') (J : 3 ≤ span S) (J' : 3 ≤ span S')
    (orig : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate S')) M)
    (D : CenterData orig f g b ρ ε B Φ) (grow : Growth g b ρ ε Φ)
    (wρ : (ω.width : ZMod b) = ρ) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧
      ∀ A : Diagram, IsConnectedSkew A → 2 ≤ span A → Obeys b lo up (ω.compose A) := by
  have g1 := D.one_lt
  have εg := D.width
  have ρb := D.rem_lt
  have gb : g ≤ b := Nat.le_of_dvd (by omega) D.dvd
  have b2 : 2 ≤ b := by omega
  have b0 : 0 < b := by omega
  have f2 : 2 ≤ f := by omega
  have bf2 : 2 * b ≤ f := by
    obtain ⟨k, hk⟩ := bf
    have : 2 ≤ k := by
      by_contra c
      have : b * k ≤ b * 1 := Nat.mul_le_mul_left b (by omega)
      omega
    calc 2 * b = b * 2 := by ring
      _ ≤ b * k := Nat.mul_le_mul_left b this
      _ = f := hk.symm
  have εf : ε < f := by omega
  have wf := SkewRestorationClock.Strip.width_lt_of_legal hω per
  have hA := auxOuter_connected
  have hAr := isConnectedSkew_rotate hA
  have aux : Coequal (ω.compose auxOuter) (ω.compose (SkewGluing.rotate auxOuter))
      (span (ω.compose auxOuter)) :=
    ⟨hω.isConnectedSkew_compose hA, hω.isConnectedSkew_compose hAr,
      cellSchur_compose_eq hω hA hAr (cellSchur_rotate auxOuter).symm, rfl⟩
  have sM : M = span S * f + ω.width := by
    rw [← orig.span_left, SkewRestorationClock.Strip.span_compose_nat hω per hS]
  have three : 3 * f ≤ M := by
    have : 3 * f ≤ span S * f := Nat.mul_le_mul_right f J
    omega
  have rowsAt : ∀ (hX : IsConnectedSkew (ω.rotate.compose S')) (i : ℕ),
      logRow (hω.isConnectedSkew_compose hS) hX i
        = logRow orig.left (isConnectedSkew_rotate orig.right) i := by
    intro hX i
    refine logRow_congr _ _ _ _ rfl (uA_translate (isConnectedSkew_rotate orig.right) hX ?_) i
    refine ⟨0, ?_⟩
    rw [SkewGluing.translate_zero, ← MarkedInner.rotate_compose (isConnectedSkew_rotate hS').2.1 ω,
      SkewGluing.rotate_rotate]
  have orig0 : Original hω f ε auxOuter S S' (span (ω.compose auxOuter)) M := by
    refine ⟨per, f2, card, εf, hA, hS, hS', by rw [span_auxOuter]; omega, J, J', aux, orig,
      fun i i0 ifl j hj => ?_, fun _ j hj => ?_⟩
    · rw [rowsAt]
      exact D.reach i i0 (by omega) j hj
    · rw [rowsAt]
      exact D.reach f (by omega) (by omega) j hj
  have data : ∀ u < b, ∀ i, 0 < i → i < f + b → (¬ f ∣ i ∨ i = f ∧ ε < ω.width) → u ≤ ε + i →
      ¬(b ∣ i ∧ (u : ZMod b) = (ε : ZMod b) - ω.width) →
      SkewExistenceAyb.ent orig0.orig.turn.xM i (M - (i + ε - u)) = Φ u i := by
    intro u ub i i0 ib _ ui om
    refine D.lists u ub i i0 ib (by omega) (by omega) fun ⟨bi, d⟩ => om ⟨bi, ?_⟩
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d
    push_cast at this
    rw [wρ]
    linear_combination this
  have refl : ∀ u < b, ∀ z : ZMod b, Φ u (u + ρ - ε - z) = -Φ u z := by
    intro u ub z
    have e : (u : ZMod b) + ρ - ε - z = (((ρ : ℤ) - ε + u : ℤ) : ZMod b) - z := by
      push_cast
      ring
    rw [e]
    rcases Nat.eq_zero_or_pos u with rfl | u0
    swap
    · exact D.reflect u u0 ub z
    rw [D.zero, D.zero, map_sub, map_intCast]
    have := D.odd (ZMod.castHom D.dvd (ZMod g) z)
    rwa [show (ρ : ℤ) - ε + ((0 : ℕ) : ℤ) = (ρ : ℤ) - ε by simp]
  have L : orig0.Lists Φ := ⟨bf, by omega, data, fun u ub z => by rw [wρ]; exact refl u ub z⟩
  have hc : ρ = ω.width % b := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).1 wρ
    change ω.width % b = ρ % b at e
    rw [Nat.mod_eq_of_lt ρb] at e
    exact e.symm
  have N5 : span (ω.compose auxOuter) = 5 * f + ω.width := by
    rw [SkewRestorationClock.Strip.span_compose_nat hω per hA, span_auxOuter]
  have spanN : b ≤ span (ω.compose auxOuter) ∧ b ∣ span (ω.compose auxOuter) - ρ := by
    refine ⟨by omega, ?_⟩
    have e : span (ω.compose auxOuter) - ρ = 5 * f + b * (ω.width / b) := by
      have := Nat.mod_add_div ω.width b
      omega
    rw [e]
    exact dvd_add (bf.mul_left _) (dvd_mul_right _ _)
  have cast : ∀ x : ZMod b, ZMod.castHom D.dvd (ZMod g) x = 0 → g = b → x = 0 := by
    intro x hx gbe
    have : NeZero b := ⟨b0.ne'⟩
    have h1 : ((x.val : ℕ) : ZMod g) = 0 := by
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at hx
    have h2 := (ZMod.natCast_eq_zero_iff _ _).1 h1
    rw [gbe] at h2
    exact (ZMod.val_eq_zero x).1 (Nat.eq_zero_of_dvd_of_lt h2 (ZMod.val_lt x))
  have surj : Function.Surjective (ZMod.castHom D.dvd (ZMod g)) := ZMod.castHom_surjective D.dvd
  -- the data on the whole auxiliary, for the placements which are not proved
  have auxData : AuxData orig0.aux g b ρ ε B Φ := by
    refine ⟨g1, D.dvd, εg, ρb, spanN, D.primitive, D.odd, D.blank, D.zero, ?_, ?_, refl,
      D.lower, D.ends⟩
    · intro i k hik
      exact Clocks.CenterAux.auxiliary_entries hω per f2 card orig0.hT orig0.hS orig0.hS'
        (by rw [span_auxOuter]; omega) (by omega) (by omega) orig0.reach orig0.reachRow
        orig0.spanN orig0.aux i k hik
    · intro u ub i i0 ui iN uN om
      exact orig0.lists L ub i0 ui uN iN (by rwa [wρ])
  have chart : ∃ χ₀ : Chart, χ₀.IsProperLegal ∧ χ₀.IsChartOf (ω.compose auxOuter) ∧
      χ₀.period = b := by
    have general : ∀ R : ℕ → ℕ → ℕ → ℕ → Prop, AuxPlacementStatement R → R b g ρ ε →
        ∃ χ₀ : Chart, χ₀.IsProperLegal ∧ χ₀.IsChartOf (ω.compose auxOuter) ∧ χ₀.period = b :=
      fun R st r => st ω f _ g b ρ ε B Φ orig0.aux hω per bf bf2 hc r auxData grow
    rcases Nat.eq_zero_or_pos ε with e0 | e0
    · rcases gb.lt_or_eq with lt | gbe
      · rcases Nat.eq_zero_or_pos ρ with r0 | r0
        · exact aux_empty_chart hω per card bf2 orig0.aux (by simpa only [r0, e0] using auxData)
            (by simpa only [r0, e0] using grow)
        · exact general _ inputs.zeroReach ⟨r0, e0, lt⟩
      subst e0
      have nz : Φ 0 ≠ 0 := by
        intro c
        have : Fact (1 < g) := ⟨g1⟩
        have zero : ∀ y, B y = 0 := fun y => by
          obtain ⟨x, rfl⟩ := surj y
          rw [← D.zero, c]
          rfl
        exact one_ne_zero (D.primitive 1 fun y => by rw [zero, zero])
      have least : ∀ p, Function.Periodic (Φ 0) p → p = 0 := by
        intro p hp
        refine cast p (D.primitive _ fun y => ?_) gbe
        obtain ⟨x, rfl⟩ := surj y
        rw [← map_add, ← D.zero, ← D.zero]
        exact hp x
      exact Clocks.CenterCuts.center_reading_of_twoCuts orig0 L bf2 nz least hA
        (by rw [span_auxOuter]; norm_num)
    by_cases ρε : ρ = ε
    swap
    · exact general _ inputs.displaced ⟨e0, ρε⟩
    subst ρε
    have reflect' : ∀ u < b, ∀ z : ZMod b, Φ u (u - (0 : ℕ) - z) = -Φ u z := by
      intro u ub z
      have e : (u : ZMod b) - ((0 : ℕ) : ZMod b) - z = u + ρ - ρ - z := by
        rw [Nat.cast_zero]
        ring
      rw [e]
      exact refl u ub z
    obtain ⟨reach, lists⟩ := shorterLists_entries orig0 (b := b) (H := 0) (c := ρ) bf ρb hc
      (zero_add ρ) data reflect'
    have castB : ∀ x : ℤ, -(ρ : ℤ) ≤ x → x ≤ ρ → B x = 0 := by
      intro x x1 x2
      have odd : ∀ y, B (-y) = -B y := fun y => by
        have := D.odd y
        rwa [sub_self, Int.cast_zero, zero_sub] at this
      have half : ∀ y : HField, y = -y → y = 0 := fun y hy => by
        have : (2 : HField) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      rcases lt_trichotomy x 0 with neg | rfl | pos
      · have := D.blank x.natAbs (by omega) (by omega)
        rwa [show -((x.natAbs : ℕ) : ZMod g) = (x : ZMod g) by
          rw [← Int.cast_natCast (R := ZMod g), ← Int.cast_neg]
          congr 1
          omega] at this
      · have := odd 0
        rw [neg_zero] at this
        simpa using half _ this
      · have := D.blank x.natAbs (by omega) (by omega)
        rw [show -((x.natAbs : ℕ) : ZMod g) = -(x : ZMod g) by
          rw [← Int.cast_natCast (R := ZMod g)]
          congr 2
          omega, odd] at this
        exact neg_eq_zero.1 this
    have wide : ρ + ρ + 3 ≤ g := by
      refine CellsSec.blank_bound g1 D.primitive D.odd fun j j1 j2 => castB j j1 j2
    have SL : ShorterLists orig0.aux 0 b ρ g Φ := by
      refine
        { width := e0
          step := by omega
          dvd := D.dvd
          span := ⟨by omega, spanN.2⟩
          reach := reach
          lists := lists
          reflect := reflect'
          lead_period := fun x => ?_
          lead_least := fun p hp => ?_
          lead_blank := fun z z1 z2 => ?_
          lower_blank := fun u uc z cond nb => ?_ }
      · rw [D.zero, D.zero, map_add, map_natCast, ZMod.natCast_self, add_zero]
      · have : NeZero b := ⟨b0.ne'⟩
        have h1 : (p.val : ZMod g) = ZMod.castHom D.dvd (ZMod g) p := by
          rw [ZMod.castHom_apply, ZMod.cast_eq_val]
        refine (ZMod.natCast_eq_zero_iff _ _).1 (h1 ▸ D.primitive _ fun y => ?_)
        obtain ⟨x, rfl⟩ := surj y
        rw [← map_add, ← D.zero, ← D.zero]
        exact hp x
      · rw [D.zero, map_intCast]
        exact castB z (by omega) z2
      · rcases Nat.eq_zero_or_pos u with rfl | u0
        · rw [D.zero, map_intCast]
          refine castB z ?_ ?_ <;> omega
        · refine D.lower u u0 (by omega) z ?_
          rcases cond with c1 | c2 | c3
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
          · omega
    have longI := Clocks.CenterCuts.longInterval_aux hω per f2 card (b := b) (c := ρ) (d := g)
      bf2 (hc ▸ Nat.mod_le _ _)
    rw [← N5] at longI
    obtain ⟨χ₀, c1, c2, c3, -⟩ := inputs.twoOffsets _ _ _ b ρ g orig0.aux Φ orig0.aux.left SL
      (offsetGrowth_of_growth grow D.dvd b0) longI
    exact ⟨χ₀, c1, c2, c3⟩
  obtain ⟨χ₀, c1, c2, c3⟩ := chart
  obtain ⟨lo, up, free, ob⟩ := Clocks.CenterAux.obeys_of_chart c1 c2 c3
  obtain ⟨s, t, hph⟩ := Clocks.CenterAux.exists_phases hω
  exact ⟨lo, up, free, fun A hAc h2 => center_reading_obeys hω per rfl f2 wf hph bf hA hAc
    (by rw [span_auxOuter]; norm_num) h2 ob⟩

/-- **`lem:center-reading`, the two-word form**, on a coequal pair with a common template at `f`
and span at least `3 f`. -/
theorem center_bounds_total (inputs : CenterInputs) {h : Coequal P Z M} (long : 3 * f ≤ M)
    (bf : b ∣ f) (ltf : b < f) (template : CommonTemplate f P Z)
    (D : Measured h g b ρ ε B Φ) (grow : Growth g b ρ ε Φ)
    (ends : ∀ v < b, v + ρ < ε →
      Φ v 0 = 0 ∧ Φ v (((ρ : ℤ) - ε + v : ℤ) : ZMod b) = 0)
    (remb : (b : ℤ) ∣ (M : ℤ) - ρ) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P ∧ Obeys b lo up Z := by
  have ρb := D.rem_lt
  have εg := D.width
  have gb : g ≤ b := Nat.le_of_dvd (by omega) D.dvd
  have f2 : 2 ≤ f := by have := D.one_lt; omega
  have sP : span P = M := h.span_left
  obtain ⟨χ, E, hχ, hχ', chP, chZ, per, outerco, -⟩ :=
    Cited.portQuotientTemplate h.left h.right h.schur f2 (by omega) template
  obtain ⟨sM, -, -, wf⟩ := chart_numbers hχ chP per
  set ω := χ.ω with hωd
  have hω : ω.IsLegal := hχ.2.2.2
  set S := χ.D with hSd
  have hS : IsConnectedSkew S := hχ.1
  have hE : IsConnectedSkew E := hχ'.1
  have spanE : span E = span S := (coequal_invariants hS hE outerco).1.symm
  have J3 : 3 ≤ span S := by
    by_contra c
    have : span S * f ≤ 2 * f := Nat.mul_le_mul_right f (by omega)
    omega
  have tP : IsTranslate (ω.compose S) P := chP
  have tZ : IsTranslate (ω.compose E) Z := chZ
  have hCS := hω.isConnectedSkew_compose hS
  have hCE := hω.isConnectedSkew_compose hE
  have sCS : span (ω.compose S) = M := by
    obtain ⟨v, hv⟩ := tP
    rw [← sP, hv, SkewGluing.span_translate]
  have rr : SkewGluing.rotate (SkewGluing.rotate E) = E := SkewGluing.rotate_rotate
  have orig : Coequal (ω.compose S) (ω.compose (SkewGluing.rotate (SkewGluing.rotate E))) M := by
    rw [rr]
    exact ⟨hCS, hCE, cellSchur_compose_eq hω hS hE outerco, sCS⟩
  have rowsAt : ∀ i, logRow orig.left (isConnectedSkew_rotate orig.right) i
      = logRow h.left (isConnectedSkew_rotate h.right) i := by
    intro i
    refine logRow_congr _ _ _ _ (uA_translate h.left orig.left
      (Classification.IsTranslate.symm tP)) ?_ i
    refine uA_translate (isConnectedSkew_rotate h.right) (isConnectedSkew_rotate orig.right) ?_
    obtain ⟨v, hv⟩ := Classification.IsTranslate.symm tZ
    exact ⟨-v, by rw [rr, hv, SkewGluing.rotate_translate_eq]⟩
  have xM : orig.turn.xM = h.turn.xM := by
    have eZ : IsTranslate (SkewGluing.rotate (ω.compose E)) (SkewGluing.rotate Z) := by
      obtain ⟨v, hv⟩ := tZ
      exact ⟨-v, by rw [hv, SkewGluing.rotate_translate_eq]⟩
    have key : ∀ (hL : IsConnectedSkew (SkewGluing.rotate
          (ω.compose (SkewGluing.rotate (SkewGluing.rotate E)))))
        (hn : span (SkewGluing.rotate (ω.compose (SkewGluing.rotate (SkewGluing.rotate E)))) = M),
        cM hL hn = cM h.turn.right h.turn.span_right := by
      rw [rr]
      intro hL hn
      exact (cM_translate hL h.turn.right eZ hn h.turn.span_right).symm
    have first : cM orig.turn.left orig.turn.span_left = cM h.turn.left h.turn.span_left :=
      (cM_translate orig.turn.left h.turn.left tP orig.turn.span_left h.turn.span_left).symm
    unfold Coequal.xM
    rw [first, key orig.turn.right orig.turn.span_right]
  have wρ : (ω.width : ZMod b) = ρ := by
    have h1 : ((M : ℤ) : ZMod b) = ((ρ : ℤ) : ZMod b) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub, show (ρ : ℤ) - M = -((M : ℤ) - ρ) by ring]
      exact dvd_neg.2 remb
    have f0 : (f : ZMod b) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 bf
    have h2 : M = span S * f + ω.width := by rw [← sP]; exact sM
    rw [h2] at h1
    push_cast at h1
    rwa [f0, mul_zero, zero_add] at h1
  have D0 := CenterData.of_measured (f := f) D (by omega) ends
  have D' : CenterData orig f g b ρ ε B Φ := by
    refine ⟨D0.one_lt, D0.dvd, D0.width, D0.rem_lt, D0.primitive, D0.odd, D0.blank, D0.zero,
      fun i i0 ib j hj => ?_, fun v vb i i0 ib vi jM om => ?_, D0.reflect, D0.lower, D0.ends⟩
    · rw [rowsAt]
      exact D0.reach i i0 ib j hj
    · rw [xM]
      exact D0.lists v vb i i0 ib vi jM om
  obtain ⟨lo, up, free, all⟩ := aux_bounds inputs hω per hχ.2.2.1 bf ltf hS
    (isConnectedSkew_rotate hE) J3 (by rw [span_rotate, spanE]; exact J3) orig D' grow wρ
  exact ⟨lo, up, free, obeys_translate hCS tP (all S hS (by omega)),
    obeys_translate hCE tZ (all E hE (by omega))⟩

/-- **`lem:center-reading`, the single-inner form.**  `P` is the inner of a proper chart at `t`,
and `neutral` supplies the data on the neutral continuation `ω ∘ R` against its turn, `R` an
outer of span at least three. -/
theorem single_bounds (inputs : CenterInputs) {t c : ℕ} {χ : Chart} (hχ : χ.IsProperLegal)
    (per : χ.period = t) (sE : span χ.ω.E = t + c) (bt : b ∣ t) (ltt : b < t) (cb : c < b)
    (words : ∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k)
    (sP : span P = t + c) {R : Diagram} (hR : IsConnectedSkew R) (J : 3 ≤ span R)
    (orig : Coequal (χ.ω.compose R) (χ.ω.compose (SkewGluing.rotate (SkewGluing.rotate R))) M)
    (D : CenterData orig t g b c ε B Φ) (grow : Growth g b c ε Φ) :
    ∃ lo up : Label → ℕ → ℤ, TwoFree b lo up ∧ Obeys b lo up P := by
  have hω := hχ.2.2.2
  have pert : χ.ω.period = (t : ℕ) := per
  have wc : χ.ω.width = c := by
    have e := hω.1.span_eq
    rw [sE, pert] at e
    omega
  have wρ : (χ.ω.width : ZMod b) = c := by rw [wc]
  obtain ⟨lo, up, free, all⟩ := aux_bounds inputs hω pert hχ.2.2.1 bt ltt hR
    (isConnectedSkew_rotate hR) J (by rw [span_rotate]; exact J) orig D grow wρ
  refine ⟨lo, up, free, ?_⟩
  have t2 : 2 ≤ t := by omega
  have oE : Obeys b lo up χ.ω.E :=
    (obeys_inner_iff hω pert wc t2 (by omega) hχ.2.2.1 bt hR (by omega)).1
      (all R hR (by omega))
  intro ℓ i hi
  have w := words i (by omega)
  have e : support (wordX P) (wordY P) ℓ i = support (wordX χ.ω.E) (wordY χ.ω.E) ℓ i := by
    cases ℓ
    · simp only [SkewRestorationClock.Words.support, w.1]
    · exact w.2.symm
  rw [e]
  exact oE ℓ i (by omega)

/-- **The data of the single-inner form** on the neutral continuation of the marked inner `χ.ω`:
an outer `R` of span at least three with the data of the center on `χ.ω ∘ R` against its turn.
The paper reads them from the parent through the post copies of `lem:cap-input`. -/
def NeutralData (χ : Chart) (t g b c ε : ℕ) (B : ZMod g → HField) (Φ : ℕ → ZMod b → HField) :
    Prop :=
  ∃ (R : Diagram) (M : ℕ) (_ : IsConnectedSkew R) (_ : 3 ≤ span R)
    (orig : Coequal (χ.ω.compose R) (χ.ω.compose (SkewGluing.rotate (SkewGluing.rotate R))) M),
    CenterData orig t g b c ε B Φ

/-- **`lem:narrow-reference` with `lem:center-reading` in both forms**, conditional on
`CenterInputs` and, in the literal case, on `NeutralData`. -/
theorem narrow_reference_full (inputs : CenterInputs) {t c : ℕ}
    (E : Caps.EndData F G N t c) (b2 : 2 ≤ b) (cb : c < b) (bt : b ∣ t) (two : 2 * b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (response : ∀ i, 0 < i → i ≤ c → ent E.pair.xM (t + i) (N - (t + c)) = 0)
    (first : FirstMarkBelow N) (grow : Growth g b c ε Φ)
    (ends : ∀ v < b, v + c < ε →
      Φ v 0 = 0 ∧ Φ v (((c : ℤ) - ε + v : ℤ) : ZMod b) = 0)
    (measured : ∀ (P Zs : Diagram) (D : CapData F G P Zs N t c), ¬ IsTranslate P (rotate Zs) →
      Measured (cap_input D).1 g b c ε B Φ)
    (neutral : ∀ (P Zs : Diagram) (_ : CapData F G P Zs N t c), IsTranslate P (rotate Zs) →
      ∀ χ : Chart, χ.IsProperLegal → χ.period = t →
        (∀ k ≤ t + c, wordX χ.ω.E k = wordX P k ∧ wordY χ.ω.E k = wordY P k) →
          NeutralData χ t g b c ε B Φ) :
    (∃ P Zs : Diagram, ∃ _ : CapData F G P Zs N t c, CommonTemplate b P (rotate Zs)) ∧
      ∀ A, (A = F ∨ A = G ∨ A = rotate F ∨ A = rotate G) →
        ∀ (hA : IsConnectedSkew A) (hN : span A = N),
          PrivateUpperRows hA hN b c 2 ∧ StationaryTransition A b c 0 := by
  have ltt : b < t := by omega
  refine narrow_reference E b2 cb bt two transverse response first grow
    (fun P Zs D ne => ⟨measured P Zs D ne, fun f bf ltf three template => ?_⟩)
    (fun P Zs D lit ⟨_, χ, _, _, hχ, _, per, sE, words⟩ => ?_)
  · have sP : span P = t + c := D.capF.span_P
    refine center_bounds_total inputs (by omega) bf ltf template (measured P Zs D ne) grow ends ?_
    rw [Nat.cast_add, add_sub_cancel_right]
    exact Int.natCast_dvd_natCast.2 bt
  · obtain ⟨R, M, hR, J, orig, data⟩ := neutral P Zs D lit χ hχ per words
    exact single_bounds inputs hχ per sE bt ltt cb words D.capF.span_P hR J orig data grow

end SkewExistenceAyb.CellComp
