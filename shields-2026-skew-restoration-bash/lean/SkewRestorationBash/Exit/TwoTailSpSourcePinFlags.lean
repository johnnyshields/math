/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailPinFlags

/-!
# The flags of a source window at a pin, with both phases

The two-tail form of `forward_pin_flags` and `turned_pin_flags`: at a pin of the forward whole the
flags of the window are those of the live board of the reading at a live pin and those of the zero
board, with the row slot `s` and the column slot `t` deleted, at a zero pin.  The turned whole is
the same with the roles of the two slots exchanged by the half-turn.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The closed words of the turned window at an interior pin at either bit: the correction at the last phase is by the mirrored forward bit. -/
theorem tts_turned_pin_words_gen {χ : Chart} (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    {c : ℕ} (hc : c ≤ χ.ω.width) :
    Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Yw χ.ω.W ((χ.ω.width : ℤ) - c) -
          (if (χ.ω.width : ℤ) - c = t then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + c : ℕ) : ℤ) =
        Xw χ.ω.W ((χ.ω.width : ℤ) - c) -
          (if (χ.ω.width : ℤ) - c = s then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hspan : (span (χ.ω.compose χ.D) : ℤ) = (span χ.D : ℤ) * χ.period + χ.ω.widthZ :=
    span_compose_Z hω.1 hχ.1.1
  set j' := span χ.D - j with hj'
  have hj'0 : 0 < j' := by omega
  have hj'M : j' < span χ.D := by omega
  have hc' : (χ.ω.width : ℤ) - c ≤ χ.ω.widthZ := by
    change (χ.ω.width : ℤ) - c ≤ (χ.ω.width : ℤ); omega
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (j' : ℤ))
    (c := (χ.ω.width : ℤ) - c) (by exact_mod_cast hj'0) (by exact_mod_cast hj'M)
    (by omega) hc'
  have hjZ : ((span χ.D - j : ℕ) : ℤ) = (span χ.D : ℤ) - j := Nat.cast_sub hjM.le
  have hpp : (0 : ℤ) ≤ χ.period := by
    have := hω.1.period_pos
    change (0 : ℤ) ≤ χ.ω.period; omega
  have hwc : (0 : ℤ) ≤ (χ.ω.width : ℤ) - c := by omega
  have hxle : (0 : ℤ) ≤ (j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c) := by
    have := mul_nonneg (Int.natCast_nonneg j') hpp
    linarith
  have hxle' : (j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c) ≤ (span (χ.ω.compose χ.D) : ℤ) := by
    rw [hspan]
    have hj1 : (j' : ℤ) ≤ (span χ.D : ℤ) := by exact_mod_cast hj'M.le
    have := mul_le_mul_of_nonneg_right hj1 hpp
    have hw : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl
    rw [hw]
    linarith [Int.natCast_nonneg c]
  have tt := terminal_closed_words_rotate hF hxle hxle'
  have key : (span (χ.ω.compose χ.D) : ℤ) - ((j' : ℤ) * χ.period + ((χ.ω.width : ℤ) - c)) =
      ((j * χ.ω.period.toNat + c : ℕ) : ℤ) := by
    rw [hspan]
    push_cast
    rw [hp]
    have : (j' : ℤ) = (span χ.D : ℤ) - j := by rw [hj', Nat.cast_sub hjM.le]
    rw [this]
    change (span χ.D : ℤ) * χ.ω.period + (χ.ω.width : ℤ) - (((span χ.D : ℤ) - j) * χ.ω.period +
      ((χ.ω.width : ℤ) - c)) = j * χ.ω.period + c
    ring
  rw [key] at tt
  have hy := h.2
  have hx := h.1
  refine ⟨?_, ?_⟩
  · rw [tt.1, hy]
  · rw [tt.2, hx]

/-- **The flags of a forward source window at a pin, against the boards of the reading.**  The
live board has the flags of the mark at a live pin, and the zero board those of a zero pin. -/
theorem tts_forward_pin_flags {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D))
    (hTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (V Z : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))) (a : Fin (χ.ω.width + 1))
    (ha : (a.val : ℤ) = s) (b : Fin (χ.ω.width + 1)) (hb : (b.val : ℤ) = t)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX χ.ω.W) ∧
      (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY χ.ω.W))
    (hZr : Z.rows = V.rows.erase a) (hZc : Z.cols = V.cols.erase b) :
    (ordinarySourceLiveBit χ.D j = true →
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop))) ∧
    (ordinarySourceLiveBit χ.D j = false →
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop))) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp0 : 0 < χ.ω.period.toNat := by have := hχ.1.two_le_period; omega
  have hjp : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj hp0
  have hcont := ordinary_source_hh_live_contacts hω hD hHH
    (by rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period) hph
  have hXsW : Xw χ.ω.W s = 1 := hcont.1
  have hYtW : Yw χ.ω.W t = 1 := hcont.2
  have hbit := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
  have words : ∀ x : Fin (χ.ω.width + 1),
      Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Xw χ.ω.W (x.val : ℤ) - (if (x.val : ℤ) = s then 1 - Xw χ.D (j : ℤ) else 0) ∧
      Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Yw χ.ω.W (x.val : ℤ) - (if (x.val : ℤ) = t then 1 - Xw χ.D (j : ℤ) else 0) := by
    intro x
    have h := ordinary_source_interior_driver_words hχ hW hHH hI hph (j := (j : ℤ))
      (c := (x.val : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM) (by positivity)
      (by change (x.val : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast Nat.lt_succ_iff.mp x.isLt)
    have e : (((j * χ.ω.period.toNat + x.val : ℕ) : ℤ)) = (j : ℤ) * χ.period + (x.val : ℤ) := by
      push_cast; rw [hp]
    rw [e]
    exact h
  have hxw : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ≤ span χ.ω.W := fun x => by
    change (x.val : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have bx : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ∈ betaX χ.ω.W ↔ Xw χ.ω.W (x.val : ℤ) = 1 :=
    fun x => (native_beta_words hWc (by positivity) (hxw x)).1
  have by' : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ∈ betaY χ.ω.W ↔ Yw χ.ω.W (x.val : ℤ) = 1 :=
    fun x => (native_beta_words hWc (by positivity) (hxw x)).2
  have hXs : ∀ x : Fin (χ.ω.width + 1), Xw χ.ω.W (x.val : ℤ) = 0 ∨ Xw χ.ω.W (x.val : ℤ) = 1 :=
    fun x => Xw_bit hWc (by positivity) (hxw x)
  have hYs : ∀ x : Fin (χ.ω.width + 1), Yw χ.ω.W (x.val : ℤ) = 0 ∨ Yw χ.ω.W (x.val : ℤ) = 1 :=
    fun x => Yw_bit hWc (by positivity) (hxw x)
  have rowsW : ∀ x : Fin (χ.ω.width + 1),
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (χ.ω.compose χ.D)).2 hTop) ↔
        Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 := fun x => by
    rw [window_row_mem_iff _ hF hTop ht x]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have colsW : ∀ x : Fin (χ.ω.width + 1),
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (χ.ω.compose χ.D)).2 hTop) ↔
        Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 := fun x => by
    rw [window_col_mem_iff _ hF hTop ht x]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have haval : ∀ x : Fin (χ.ω.width + 1), x = a ↔ (x.val : ℤ) = s := fun x => by
    rw [← ha]; constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext (by exact_mod_cast h)
  have htval : ∀ x : Fin (χ.ω.width + 1), x = b ↔ (x.val : ℤ) = t := fun x => by
    rw [← hb]; constructor
    · rintro rfl; rfl
    · intro h; exact Fin.ext (by exact_mod_cast h)
  constructor
  · intro hl
    have hX1 : Xw χ.D (j : ℤ) = 1 := by
      unfold ordinarySourceLiveBit at hl; simpa using hl
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [(hV x).1, bx, rowsW, (words x).1, hX1]
      by_cases h : (x.val : ℤ) = s <;> simp [h]
    · rw [(hV x).2, by', colsW, (words x).2, hX1]
      by_cases h : (x.val : ℤ) = t <;> simp [h]
  · intro hl
    have hX0 : Xw χ.D (j : ℤ) = 0 := by
      unfold ordinarySourceLiveBit at hl
      have := of_decide_eq_false hl
      rcases hbit with h | h
      · exact h
      · exact absurd h this
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hZr, Finset.mem_erase, (hV x).1, bx, rowsW, (words x).1, hX0]
      by_cases h : (x.val : ℤ) = s
      · have hxa : x = a := (haval x).mpr h
        simp [hxa, ha, hXsW]
      · have hxa : x ≠ a := fun e => h ((haval x).mp e)
        simp [h, hxa]
    · rw [hZc, Finset.mem_erase, (hV x).2, by', colsW, (words x).2, hX0]
      by_cases h : (x.val : ℤ) = t
      · have hx0 : x = b := (htval x).mpr h
        simp [hx0, hb, hYtW]
      · have hx0 : x ≠ b := fun e => h ((htval x).mp e)
        simp [h, hx0]

/-- **The flags of a turned source window at a pin, against the boards of the turned reading.**
The live board has the flags of the half-turned mark at a pin whose half-turned source bit is live,
and the zero board, with the last row and the reversed phase column deleted, at a zero pin. -/
theorem tts_turned_pin_flags {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (rotate (χ.ω.compose χ.D)))
    (hTop : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (ht : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1)
    (V Z : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))) (a : Fin (χ.ω.width + 1))
    (ha : (a.val : ℤ) = s) (b : Fin (χ.ω.width + 1)) (hb : (b.val : ℤ) = t)
    (hV : ∀ i : Fin (χ.ω.width + 1), (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX (rotate χ.ω.W)) ∧
      (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY (rotate χ.ω.W)))
    (hZr : Z.rows = V.rows.erase b.rev) (hZc : Z.cols = V.cols.erase a.rev) :
    (ordinarySourceLiveBit (rotate χ.D) j = true →
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ V.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop))) ∧
    (ordinarySourceLiveBit (rotate χ.D) j = false →
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.rows ↔
        strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop)) ∧
      (∀ x : Fin (χ.ω.width + 1), x ∈ Z.cols ↔
        strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop))) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hcont := ordinary_source_hh_live_contacts hω hD hHH
    (by rw [← hω.1.period_toNat_cast]; exact_mod_cast hχ.1.two_le_period) hph
  have hXsW : Xw χ.ω.W s = 1 := hcont.1
  have hYtW : Yw χ.ω.W t = 1 := hcont.2
  have hbit := Xw_bit hD (by positivity : (0 : ℤ) ≤ ((span χ.D - j : ℕ) : ℤ))
    (by exact_mod_cast Nat.sub_le (span χ.D) j)
  have hTb := turned_bit_eq_forward hD hI hj hjM
  have words : ∀ x : Fin (χ.ω.width + 1),
      Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Yw χ.ω.W ((χ.ω.width : ℤ) - x.val) -
          (if (χ.ω.width : ℤ) - x.val = t then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) ∧
      Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
        Xw χ.ω.W ((χ.ω.width : ℤ) - x.val) -
          (if (χ.ω.width : ℤ) - x.val = s then 1 - Xw χ.D ((span χ.D - j : ℕ) : ℤ) else 0) :=
    fun x => tts_turned_pin_words_gen hχ hW hHH hI hph hj hjM
      (Nat.lt_succ_iff.mp x.isLt)
  have hxw : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ≤ span χ.ω.W := fun x => by
    change (x.val : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast Nat.lt_succ_iff.mp x.isLt
  have bx : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ∈ betaX (rotate χ.ω.W) ↔
      Yw χ.ω.W ((χ.ω.width : ℤ) - x.val) = 1 := fun x => by
    rw [(native_beta_words hWr (by positivity) (by rw [span_rotate]; exact hxw x)).1,
      Xw_rotate_eq hWc (by positivity) (hxw x)]
    exact Iff.rfl
  have by' : ∀ x : Fin (χ.ω.width + 1), (x.val : ℤ) ∈ betaY (rotate χ.ω.W) ↔
      Xw χ.ω.W ((χ.ω.width : ℤ) - x.val) = 1 := fun x => by
    rw [(native_beta_words hWr (by positivity) (by rw [span_rotate]; exact hxw x)).2,
      Yw_rotate_eq hWc (by positivity) (hxw x)]
    exact Iff.rfl
  have rowsW : ∀ x : Fin (χ.ω.width + 1),
      strideWindow ht x ∈ Set.range (wholeProperRows (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop) ↔
        Xw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 := fun x => by
    have hp0 : 0 < χ.ω.period.toNat := by
      have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
      have := hχ.1.two_le_period; omega
    have hjp : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj hp0
    rw [window_row_mem_iff _ hF hTop ht x]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have colsW : ∀ x : Fin (χ.ω.width + 1),
      strideWindow ht x ∈ Set.range (wholeProperCols (cellProfile (rotate (χ.ω.compose χ.D))).2 hTop) ↔
        Yw (rotate (χ.ω.compose χ.D)) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 := fun x => by
    have hp0 : 0 < χ.ω.period.toNat := by
      have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
      have := hχ.1.two_le_period; omega
    have hjp : 1 ≤ j * χ.ω.period.toNat := Nat.mul_pos hj hp0
    rw [window_col_mem_iff _ hF hTop ht x]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have hlast : ∀ x : Fin (χ.ω.width + 1), x = b.rev ↔ (χ.ω.width : ℤ) - x.val = t := fun x => by
    rw [Fin.ext_iff, Fin.val_rev, ← hb]
    have := x.isLt; have := b.isLt
    omega
  have hrev : ∀ x : Fin (χ.ω.width + 1), x = a.rev ↔ (χ.ω.width : ℤ) - x.val = s := fun x => by
    rw [Fin.ext_iff, Fin.val_rev, ← ha]
    have := x.isLt; have := a.isLt
    omega
  constructor
  · intro hl
    rw [hTb] at hl
    have hX1 : Xw χ.D ((span χ.D - j : ℕ) : ℤ) = 1 := by
      unfold ordinarySourceLiveBit at hl; simpa using hl
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [(hV x).1, bx, rowsW, (words x).1, hX1]
      by_cases h : (χ.ω.width : ℤ) - x.val = t <;> simp [h]
    · rw [(hV x).2, by', colsW, (words x).2, hX1]
      by_cases h : (χ.ω.width : ℤ) - x.val = s <;> simp [h]
  · intro hl
    rw [hTb] at hl
    have hX0 : Xw χ.D ((span χ.D - j : ℕ) : ℤ) = 0 := by
      unfold ordinarySourceLiveBit at hl
      have := of_decide_eq_false hl
      rcases hbit with h | h
      · exact h
      · exact absurd h this
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hZr, Finset.mem_erase, (hV x).1, bx, rowsW, (words x).1, hX0]
      by_cases h : (χ.ω.width : ℤ) - x.val = t
      · have hxa : x = b.rev := (hlast x).mpr h
        rw [h, hYtW]
        simp [hxa]
      · have hxa : x ≠ b.rev := fun e => h ((hlast x).mp e)
        simp [h, hxa]
    · rw [hZc, Finset.mem_erase, (hV x).2, by', colsW, (words x).2, hX0]
      by_cases h : (χ.ω.width : ℤ) - x.val = s
      · have hxa : x = a.rev := (hrev x).mpr h
        rw [h, hXsW]
        simp [hxa]
      · have hxa : x ≠ a.rev := fun e => h ((hrev x).mp e)
        simp [h, hxa]

end SkewRestorationBash
