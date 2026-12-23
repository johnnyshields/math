/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastWeights
import SkewRestorationBash.Exit.AllEastOutputSide

/-!
# The separation of the two column replacements at an all-east mate

The weights of the paired boards are fixed by the paired sums: at the first pin and at the cap of
a read, the sum of the two readings has the weight of the source.  The row lists of the pin and of
the cap agree, the column lists differ by one replacement of a positive cap column by the column
`0`, and the turned reading is the reflection of the forward reading at the last pin.  The
replaced columns `t` and `t'` of the two readings then satisfy `t + t' + s = w`.

The paper (`rs:interior-cap-separation`): "The ratio's weight in the actual mate is
\(s'-t'-w\) from the two real flag replacements; that of the original source is \(s-w\).
Consequently \(s'-t'=s>0\)."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **A pin window whose band equals the cap band has the words of the cap.** -/
theorem one_tail_pin_cap_words_eq {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (hbands : oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j =
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w 0) :
    ∀ x : ℕ, x ≤ w →
      (Xw D ((j * p + x : ℕ) : ℤ) = 1 ↔ 1 ≤ x ∧ Xw D (x : ℤ) = 1) ∧
        (Yw D ((j * p + x : ℕ) : ℤ) = 1 ↔ 1 ≤ x ∧ Yw D (x : ℤ) = 1) := by
  classical
  obtain ⟨hg, B, C, hB, hC, hbj, hb0⟩ := read_boards hD hT hN hw cD hj hjM
  have hinv : B.physicalInverse = C.physicalInverse :=
    normalizedInverse_injective _ (hbj.symm.trans (hbands.trans hb0))
  obtain ⟨hr, hc⟩ := gapBoard_flags_of_inverse_eq B C hinv
  intro x hx
  have hxF : x < w + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [← (hB ⟨x, hxF⟩).1, ← (hC ⟨x, hxF⟩).1, hr]
  · rw [← (hB ⟨x, hxF⟩).2, ← (hC ⟨x, hxF⟩).2, hc]


/-- **A pin window of the turned reading is the reflection of a window of the forward reading.** -/
theorem reflect_pin_words {D : Diagram} (hD : IsConnectedSkew D) {M p w j j' : ℕ}
    (hsp : span D = M * p + w) (hjj : j + j' = M) {x : ℕ} (hx : x ≤ w) :
    Xw (rotate D) ((j' * p + x : ℕ) : ℤ) = Yw D ((j * p + (w - x) : ℕ) : ℤ) ∧
      Yw (rotate D) ((j' * p + x : ℕ) : ℤ) = Xw D ((j * p + (w - x) : ℕ) : ℤ) := by
  have hle : j * p + (w - x) ≤ span D := by
    have : j * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hT' := terminal_closed_words_rotate hD (x := ((j * p + (w - x) : ℕ) : ℤ)) (by positivity)
    (by exact_mod_cast hle)
  have hpos : (span D : ℤ) - ((j * p + (w - x) : ℕ) : ℤ) = ((j' * p + x : ℕ) : ℤ) := by
    have e1 : (M : ℤ) = j + j' := by exact_mod_cast hjj.symm
    have e2 : ((w - x : ℕ) : ℤ) = (w : ℤ) - x := Nat.cast_sub hx
    rw [hsp]
    push_cast [e2, e1]
    ring
  rw [hpos] at hT'
  exact ⟨hT'.1, hT'.2⟩

/-- Deleting a row and the column `0` lowers the weight by the row. -/
theorem weight_erase_row {w : ℕ} (R C : Finset (Fin (w + 1))) (a z : Fin (w + 1)) (ha : a ∈ R)
    (hz : z.val = 0) :
    oneTailFlagWeight (R.erase a) (C.erase z) = oneTailFlagWeight R C - a.val := by
  have hr := Finset.sum_erase_add R (fun i : Fin (w + 1) => (i.val : ℤ)) ha
  have hc : ∑ i ∈ C.erase z, (i.val : ℤ) = ∑ i ∈ C, (i.val : ℤ) :=
    Finset.sum_erase C (by simp [hz])
  unfold oneTailFlagWeight
  rw [hc]
  omega

/-- **The flag moves of the all-east mate.**  In both readings the row list of the first pin is the
row list of the cap, and the column list of the first pin is the cap's with one positive column
replaced by `0`, or unchanged. -/
def AllEastFlagMoves (H : Diagram) (χ : Chart) {N : ℕ} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) : Prop :=
  (∀ (σ : Bool) (x : ℕ), x ≤ χ.ω.width →
    (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
      1 ≤ x ∧ Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1)) ∧
  (∀ σ : Bool, ∃ t : ℕ,
    PinColReplace (oneTailOriginalRead H hH hNH σ).diagram χ.ω.period.toNat χ.ω.width t)

/-- **The flag moves follow from the vanishing of the first-row-removed defect.** -/
theorem all_east_flag_moves_of_defect {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0) :
    AllEastFlagMoves H χ hH hNH := by
  refine ⟨all_east_row_lists_equal hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hE,
    fun σ => ?_⟩
  have h0 := all_east_pin_cols_both hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hE σ
  dsimp only at h0
  rcases h0 with ⟨h0, hx⟩ | ⟨h0, t, ht1, htw, hYt, hx⟩
  · exact ⟨0, Or.inl ⟨rfl, h0, hx⟩⟩
  · exact ⟨t, Or.inr ⟨ht1, htw, h0, hYt, hx⟩⟩

set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported cap and window data.
/-- **The two column replacements of the all-east mate separate.** -/
theorem all_east_separation_of_flags {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D)
    (hFlags : AllEastFlagMoves H χ hH hNH)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    ∃ t t' : ℕ,
      PinColReplace (oneTailOriginalRead H hH hNH false).diagram χ.ω.period.toNat χ.ω.width t ∧
      PinColReplace (oneTailOriginalRead H hH hNH true).diagram χ.ω.period.toNat χ.ω.width t' ∧
      (t : ℤ) + t' + s = χ.ω.width := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨c, hcR, hc0, hcw, hfalse, -, htrue, h6, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have h3p : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM3
  have hpos : 0 < p := by omega
  have fit : ∀ k, k < M → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have conv : ∀ (σ : Bool) (k : ℕ), k * p + (w + 1) ≤ N + 1 →
      oneTailBand (f σ) p w k =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ) (k * p) w := by
    intro σ k hk
    cases σ
    · exact (padWin_eq_band_false hF hNF hFTop hk).symm
    · exact (padWin_eq_band_true hF hNF hFTop hk).symm
  have sf : ∀ j, 0 < j → j < M → oneTailBand (f false) p w j = oneTailBand (f false) p w 0 := by
    intro j hj hjM
    rw [conv false j (fit j hjM), conv false 0 (fit 0 (by omega))]
    exact hfalse j hj hjM
  have hwsum : ∀ j, j * p + (w + 1) ≤ N + 1 →
      oneTailBand (h false) p w j + oneTailBand (h true) p w j =
        oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hB1 := hwsum 1 (fit 1 (by omega))
  have hB0 := hwsum 0 (fit 0 (by omega))
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  -- the boards of the mate
  obtain ⟨hgf, Bf, Cf, hBf, hCf, hbf1, hbf0⟩ := read_boards (D := H) hH (hT := (h false).top) hN
    hwp cH (j := 1) one_pos (by omega)
  obtain ⟨hgt, Bt, Ct, hBt, hCt, hbt1, hbt0⟩ := read_boards (D := rotate H) hHr
    (hT := (h true).top) hN hwp cHr (j := 1) one_pos (by omega)
  -- the boards of the source
  obtain ⟨hgsf, Sbf, Scf, hSbf, hScf, hsbf1, hsbf0⟩ := read_boards (D := χ.ω.compose χ.D) hF
    (hT := (f false).top) hN hwp cF (j := 1) one_pos (by omega)
  obtain ⟨hgsm, Sbm, Scm, hSbm, hScm, hsbm1, hsbm0⟩ := read_boards (D := χ.ω.compose χ.D) hF
    (hT := (f false).top) hN hwp cF (j := M - 1) (by omega) (by omega)
  obtain ⟨hgst, Sbt, Sct, hSbt, hSct, hsbt1, hsbt0⟩ := read_boards (D := rotate (χ.ω.compose χ.D))
    hFr (hT := (f true).top) hN hwp cFr (j := 1) one_pos (by omega)
  -- the weights of the paired sums
  have tz1 : -Matrix.trace (oneTailBand (h false) p w 1 * physicalWeightedRaw (w + 1)) +
      -Matrix.trace (oneTailBand (h true) p w 1 * physicalWeightedRaw (w + 1)) =
      -Matrix.trace (oneTailBand (f false) p w 1 * physicalWeightedRaw (w + 1)) +
      -Matrix.trace (oneTailBand (f true) p w 1 * physicalWeightedRaw (w + 1)) := by
    rw [← neg_trace_add, ← neg_trace_add, hB1]
  have tz0 : -Matrix.trace (oneTailBand (h false) p w 0 * physicalWeightedRaw (w + 1)) +
      -Matrix.trace (oneTailBand (h true) p w 0 * physicalWeightedRaw (w + 1)) =
      -Matrix.trace (oneTailBand (f false) p w 0 * physicalWeightedRaw (w + 1)) +
      -Matrix.trace (oneTailBand (f true) p w 0 * physicalWeightedRaw (w + 1)) := by
    rw [← neg_trace_add, ← neg_trace_add, hB0]
  have rBf : -Matrix.trace (oneTailBand (h false) p w 1 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Bf.rows Bf.cols : ℤ) : CohField) := band_weight (hg := hgf) Bf hbf1
  have rBt : -Matrix.trace (oneTailBand (h true) p w 1 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Bt.rows Bt.cols : ℤ) : CohField) := band_weight (hg := hgt) Bt hbt1
  have rCf : -Matrix.trace (oneTailBand (h false) p w 0 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Cf.rows Cf.cols : ℤ) : CohField) := band_weight (hg := hgf) Cf hbf0
  have rCt : -Matrix.trace (oneTailBand (h true) p w 0 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Ct.rows Ct.cols : ℤ) : CohField) := band_weight (hg := hgt) Ct hbt0
  have rSbf : -Matrix.trace (oneTailBand (f false) p w 1 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Sbf.rows Sbf.cols : ℤ) : CohField) :=
    band_weight (hg := hgsf) Sbf hsbf1
  have rSbt : -Matrix.trace (oneTailBand (f true) p w 1 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Sbt.rows Sbt.cols : ℤ) : CohField) :=
    band_weight (hg := hgst) Sbt hsbt1
  have rScf : -Matrix.trace (oneTailBand (f false) p w 0 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Scf.rows Scf.cols : ℤ) : CohField) :=
    band_weight (hg := hgsf) Scf hsbf0
  have rSct : -Matrix.trace (oneTailBand (f true) p w 0 * physicalWeightedRaw (w + 1)) =
      ((oneTailFlagWeight Sct.rows Sct.cols : ℤ) : CohField) :=
    band_weight (hg := hgst) Sct hsbt0
  rw [rBf, rBt, rSbf, rSbt] at tz1
  rw [rCf, rCt, rScf, rSct] at tz0
  have W1 : oneTailFlagWeight Bf.rows Bf.cols + oneTailFlagWeight Bt.rows Bt.cols =
      oneTailFlagWeight Sbf.rows Sbf.cols + oneTailFlagWeight Sbt.rows Sbt.cols := by
    exact_mod_cast tz1
  have W0 : oneTailFlagWeight Cf.rows Cf.cols + oneTailFlagWeight Ct.rows Ct.cols =
      oneTailFlagWeight Scf.rows Scf.cols + oneTailFlagWeight Sct.rows Sct.cols := by
    exact_mod_cast tz0
  -- the mate: the rows agree and a column is replaced
  obtain ⟨hrowsA, toRep⟩ := hFlags
  obtain ⟨t, htF⟩ := toRep false
  obtain ⟨t', htT⟩ := toRep true
  have rowsF : Bf.rows = Cf.rows := by
    ext x
    rw [(hBf x).1, (hCf x).1]
    exact hrowsA false x.val (by have := x.isLt; omega)
  have rowsT : Bt.rows = Ct.rows := by
    ext x
    rw [(hBt x).1, (hCt x).1]
    exact hrowsA true x.val (by have := x.isLt; omega)
  have wF := pin_col_weight rowsF (fun x => (hBf x).2) (fun x => (hCf x).2) htF
  have wT := pin_col_weight rowsT (fun x => (hBt x).2) (fun x => (hCt x).2) htT
  -- the turned pin of the mate reflects the forward pin
  have hpf := one_tail_pin_words_eq_of_upper hH (hT := (h false).top) hN hwp cH
    (j := 1) (k := M - 1) one_pos (by omega) (by omega) (by omega)
    (fun x y hxy => hMark false 1 (M - 1) one_pos (by omega) (by omega) (by omega) x y hxy)
  have hspH : span H = M * p + w := by rw [hNH]; exact hN
  have mrefl1 : ∀ x : Fin (w + 1), x ∈ Bt.rows ↔ Fin.revPerm x ∈ Bf.cols := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hBt x).1, (hBf (Fin.revPerm x)).2, hrv]
    have hr := (reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) hxw).1
    have hq := (hpf (w - x.val) (by omega)).2
    change Xw (rotate H) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔ Yw H ((1 * p + (w - x.val) : ℕ) : ℤ) = 1
    rw [hr, hq]
  have mrefl2 : ∀ x : Fin (w + 1), x ∈ Bt.cols ↔ Fin.revPerm x ∈ Bf.rows := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hBt x).2, (hBf (Fin.revPerm x)).1, hrv]
    have hr := (reflect_pin_words hH hspH (j := M - 1) (j' := 1) (by omega) hxw).2
    have hq := (hpf (w - x.val) (by omega)).1
    change Yw (rotate H) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔ Xw H ((1 * p + (w - x.val) : ℕ) : ℤ) = 1
    rw [hr, hq]
  have wRefl := flag_weight_reflect Bf.card_rows_eq_card_cols mrefl1 mrefl2
  -- the source: the pins are the cap, and the turned pin reflects the last forward pin
  have hsfw : ∀ j, 0 < j → j < M → ∀ x : ℕ, x ≤ w →
      (Xw (χ.ω.compose χ.D) ((j * p + x : ℕ) : ℤ) = 1 ↔
        1 ≤ x ∧ Xw (χ.ω.compose χ.D) (x : ℤ) = 1) ∧
      (Yw (χ.ω.compose χ.D) ((j * p + x : ℕ) : ℤ) = 1 ↔
        1 ≤ x ∧ Yw (χ.ω.compose χ.D) (x : ℤ) = 1) := fun j hj hjM =>
    one_tail_pin_cap_words_eq hF (f false).top hN hwp cF hj hjM (sf j hj hjM)
  have hspF : span (χ.ω.compose χ.D) = M * p + w := by rw [hNF]; exact hN
  have rowsS : Sbf.rows = Scf.rows := by
    ext x
    rw [(hSbf x).1, (hScf x).1]
    exact (hsfw 1 one_pos (by omega) x.val (by have := x.isLt; omega)).1
  have colsS : Sbf.cols = Scf.cols := by
    ext x
    rw [(hSbf x).2, (hScf x).2]
    exact (hsfw 1 one_pos (by omega) x.val (by have := x.isLt; omega)).2
  have srefl1 : ∀ x : Fin (w + 1), x ∈ Sbt.rows ↔ Fin.revPerm x ∈ Scf.cols := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hSbt x).1, (hScf (Fin.revPerm x)).2, hrv]
    have hr := (reflect_pin_words hF hspF (j := M - 1) (j' := 1) (by omega) hxw).1
    have hq := (hsfw (M - 1) (by omega) (by omega) (w - x.val) (by omega)).2
    change Xw (rotate (χ.ω.compose χ.D)) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      1 ≤ w - x.val ∧ Yw (χ.ω.compose χ.D) ((w - x.val : ℕ) : ℤ) = 1
    rw [hr, hq]
  have srefl2 : ∀ x : Fin (w + 1), x ∈ Sbt.cols ↔ Fin.revPerm x ∈ Scf.rows := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hSbt x).2, (hScf (Fin.revPerm x)).1, hrv]
    have hr := (reflect_pin_words hF hspF (j := M - 1) (j' := 1) (by omega) hxw).2
    have hq := (hsfw (M - 1) (by omega) (by omega) (w - x.val) (by omega)).1
    change Yw (rotate (χ.ω.compose χ.D)) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      1 ≤ w - x.val ∧ Xw (χ.ω.compose χ.D) ((w - x.val : ℕ) : ℤ) = 1
    rw [hr, hq]
  have sRefl := flag_weight_reflect Scf.card_rows_eq_card_cols srefl1 srefl2
  -- the weights of the two source caps
  have hwN : w < N + 1 := by omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hTr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (f true).top
  obtain ⟨a, ha, hAo, hBo, -, -⟩ := ordinary_one_tail_source_cap_flags hω hHH hp2 hD hph hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁)
  have hfA := cap_flags_of_words hF (f false).top hwN hc₀
  have hfB := cap_flags_of_words hFr hTr hwN hc₁
  have hScfA : Scf.rows = (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀).rows ∧
      Scf.cols = (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀).cols := by
    constructor <;> ext x
    · rw [(hScf x).1, (hfA x).1]
    · rw [(hScf x).2, (hfA x).2]
  have hSctB : Sct.rows = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁).rows ∧
      Sct.cols = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁).cols := by
    constructor <;> ext x
    · rw [(hSct x).1, (hfB x).1]
    · rw [(hSct x).2, (hfB x).2]
  have wScf : oneTailFlagWeight Scf.rows Scf.cols = (χ.ω.W.card : ℤ) - s := by
    rw [hScfA.1, hScfA.2]
    obtain ⟨haA, hr, hc⟩ := hAo
    dsimp only [OneTailActualCap.physicalBoard] at hr hc
    refine (congrArg₂ oneTailFlagWeight hr hc).trans ?_
    exact (weight_erase_row _ _ _ _ haA rfl).trans
      (by rw [OneTailClosedFlags.weight_eq_area _ hWc, ha])
  have wSct : oneTailFlagWeight Sct.rows Sct.cols = (χ.ω.W.card : ℤ) - w := by
    rw [hSctB.1, hSctB.2]
    obtain ⟨haA, hr, hc⟩ := hBo
    dsimp only [OneTailActualCap.physicalBoard] at hr hc
    refine (congrArg₂ oneTailFlagWeight hr hc).trans ?_
    exact (weight_erase_row _ _ _ _ haA rfl).trans (by
      rw [OneTailClosedFlags.weight_eq_area _ (isConnectedSkew_rotate hWc),
        SkewGluing.Chart.card_rotate, Fin.val_last])
  -- the arithmetic
  have eSbf : oneTailFlagWeight Sbf.rows Sbf.cols = oneTailFlagWeight Scf.rows Scf.cols := by
    rw [rowsS, colsS]
  refine ⟨t, t', htF, htT, ?_⟩
  omega

/-- **The two column replacements separate, from the vanishing of the defect.** -/
theorem all_east_separation {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 2 ≤ span χ.D)
    (hE : dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 1 - oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat
        χ.ω.width 0) = 0)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    ∃ t t' : ℕ,
      PinColReplace (oneTailOriginalRead H hH hNH false).diagram χ.ω.period.toNat χ.ω.width t ∧
      PinColReplace (oneTailOriginalRead H hH hNH true).diagram χ.ω.period.toNat χ.ω.width t' ∧
      (t : ℤ) + t' + s = χ.ω.width :=
  all_east_separation_of_flags hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3
    (all_east_flag_moves_of_defect hχ hW hHH hI hph hshort hF hNF hH hs hNH hAE hM3 hE) hMark

end SkewRestorationBash
