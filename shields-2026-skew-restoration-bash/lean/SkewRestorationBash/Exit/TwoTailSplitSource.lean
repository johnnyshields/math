/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastSeparation
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapFlags
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceWindow

/-!
# The weights of the source boards of a two-tail zero-pin source

At a zero-bit interior pin the forward source carries the words of its mark with the row `s` and
the column `t` deleted.  The weight of that pin board is therefore the area of the mark minus
`s` plus `t`, the weight of the forward cap is the area minus `s`, and the turned pin board is the
reflection of the forward one.  The turned cap omits the row `w - t`.

The paper (`subsec:uniform-entering-edge-e46`): "The exact paired weight of the cap/zero
determinant ratio is \(s'-t'-w\) in the actual lists; in the native source it is \(s-w\)."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (betaX betaY)
open SkewCoframeRigidity.Coframe (CohField)

/-- Deleting a row and a column lowers the weight by the row and raises it by the column. -/
theorem weight_erase_both {w : ℕ} (R C : Finset (Fin (w + 1))) (a b : Fin (w + 1)) (ha : a ∈ R)
    (hb : b ∈ C) :
    oneTailFlagWeight (R.erase a) (C.erase b) = oneTailFlagWeight R C - a.val + b.val := by
  have hr := Finset.sum_erase_add R (fun i : Fin (w + 1) => (i.val : ℤ)) ha
  have hc := Finset.sum_erase_add C (fun i : Fin (w + 1) => (i.val : ℤ)) hb
  unfold oneTailFlagWeight
  omega

/-- **A zero-bit pin of the forward source carries the words of its mark with row `s` and column
`t` deleted.** -/
theorem tts_source_zero_pin_words_gen {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j)
    (hjM : j < span χ.D) (hz : ordinarySourceLiveBit χ.D j = false) (k : ℕ)
    (hk : k ≤ χ.ω.width) :
    Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Xw χ.ω.W (k : ℤ) - (if (k : ℤ) = s then 1 else 0) ∧
      Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) =
        Yw χ.ω.W (k : ℤ) - (if (k : ℤ) = t then 1 else 0) := by
  have hbit : Xw χ.D (j : ℤ) = 0 := by
    have hne : Xw χ.D (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit χ.D j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    rcases Xw_bit hχ.1.1 (k := (j : ℤ)) (by positivity) (by exact_mod_cast hjM.le) with h | h
    · exact h
    · exact absurd h hne
  have hc : (k : ℤ) ≤ χ.ω.widthZ := by
    change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk
  have h := ordinary_source_interior_driver_words hχ hW hHH hI hph
    (j := (j : ℤ)) (c := (k : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    (by positivity) hc
  have hp : (χ.ω.period.toNat : ℤ) = χ.period := hχ.1.2.2.2.period_toNat_cast
  rw [hbit] at h
  simp only [Nat.cast_add, Nat.cast_mul, hp]
  rw [h.1, h.2]
  simp

/-- Membership in the closed row flags of a connected mark. -/
theorem ofSpan_rows_mem {D : Diagram} {w : ℕ} (hD : IsConnectedSkew D) (hw : span D = w)
    (x : Fin (w + 1)) :
    x ∈ (OneTailClosedFlags.ofSpan D hD hw).rows ↔ 1 ≤ (x.val : ℤ) ∧ Xw D (x.val : ℤ) = 1 := by
  have hx := x.isLt
  simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  change (x.val : ℤ) ∈ betaX D ↔ _
  rw [SkewRibbonPeriod.mem_betaX_iff_Xw hD]
  have : (x.val : ℤ) ≤ (span D : ℤ) := by rw [hw]; exact_mod_cast Nat.lt_succ_iff.mp hx
  tauto

/-- Membership in the closed column flags of a connected mark. -/
theorem ofSpan_cols_mem {D : Diagram} {w : ℕ} (hD : IsConnectedSkew D) (hw : span D = w)
    (x : Fin (w + 1)) :
    x ∈ (OneTailClosedFlags.ofSpan D hD hw).cols ↔ (x.val : ℤ) < w ∧ Yw D (x.val : ℤ) = 1 := by
  simp only [OneTailClosedFlags.ofSpan, Finset.mem_filter, Finset.mem_univ, true_and]
  change (x.val : ℤ) ∈ betaY D ↔ _
  rw [SkewRibbonPeriod.mem_betaY_iff_Yw hD]
  have : (0 : ℤ) ≤ (x.val : ℤ) := by positivity
  rw [hw]
  tauto


set_option maxHeartbeats 6400000 in
-- The assembly runs through the exported board and window data.
/-- **The two column replacements of a split-zero mate separate.**  With the flag moves of both
readings, the replaced columns satisfy `t_F + t_T + s = w + t`. -/
theorem tts_split_separation_of_flags {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hFlags : AllEastFlagMoves H χ hH hNH)
    (hMark : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y) :
    ∃ tF tT : ℕ,
      PinColReplace (oneTailOriginalRead H hH hNH false).diagram χ.ω.period.toNat χ.ω.width tF ∧
      PinColReplace (oneTailOriginalRead H hH hNH true).diagram χ.ω.period.toNat χ.ω.width tT ∧
      (tF : ℤ) + tT + s = χ.ω.width + t := by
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
  have h2p : 2 * p ≤ M * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have fit : ∀ k, k < M → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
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
  obtain ⟨tF, htF⟩ := toRep false
  obtain ⟨tT, htT⟩ := toRep true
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
  -- the source boards
  have hspF : span (χ.ω.compose χ.D) = M * p + w := by rw [hNF]; exact hN
  have hwN : w < N + 1 := by omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hTr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (f true).top
  have hsrc : ∀ j, 0 < j → j < M → ∀ k : ℕ, k ≤ w →
      Xw (χ.ω.compose χ.D) ((j * p + k : ℕ) : ℤ) =
          Xw χ.ω.W (k : ℤ) - (if (k : ℤ) = s then 1 else 0) ∧
        Yw (χ.ω.compose χ.D) ((j * p + k : ℕ) : ℤ) =
          Yw χ.ω.W (k : ℤ) - (if (k : ℤ) = t then 1 else 0) := fun j hj hjM k hk =>
    tts_source_zero_pin_words_gen hχ hW hHH hI hph hj hjM (hz0 j hj hjM) k hk
  have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp2 hph
  obtain ⟨a, b, ha, hb, hAo, hBo, -, -⟩ := two_tail_source_cap_flags hω hHH hp2 hD hph ht hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁)
  have hsW : s ∈ betaX χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : t ∈ betaY χ.ω.W := by
    rw [SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have hsw1 : Xw χ.ω.W s = 1 := hContacts.1
  have htw1 : Yw χ.ω.W t = 1 := hContacts.2
  have htlt : t < (w : ℤ) := hph.2.2.2.1
  have htFin : t.toNat < w + 1 := by omega
  let bF : Fin (w + 1) := ⟨t.toNat, htFin⟩
  have hbF : (bF.val : ℤ) = t := Int.toNat_of_nonneg (by omega)
  let Cc : OneTailClosedFlags χ.ω.W χ.ω.width := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  have hCcrows : ∀ x : Fin (w + 1), x ∈ Cc.rows ↔ 1 ≤ (x.val : ℤ) ∧ Xw χ.ω.W (x.val : ℤ) = 1 :=
    ofSpan_rows_mem (w := χ.ω.width) hWc rfl
  have hCccols : ∀ x : Fin (w + 1), x ∈ Cc.cols ↔ (x.val : ℤ) < w ∧ Yw χ.ω.W (x.val : ℤ) = 1 :=
    ofSpan_cols_mem (w := χ.ω.width) hWc rfl
  have haC : a ∈ Cc.rows := by
    rw [hCcrows a, ha]; exact ⟨hph.1, hsw1⟩
  have hbC : bF ∈ Cc.cols := by
    rw [hCccols bF, hbF]; exact ⟨htlt, htw1⟩
  -- the forward pin board of the source
  have hXb : ∀ k : ℕ, k ≤ w → Xw χ.ω.W (k : ℤ) = 0 ∨ Xw χ.ω.W (k : ℤ) = 1 := fun k hk =>
    Xw_bit hWc (by positivity) (by change (k : ℤ) ≤ (w : ℤ); exact_mod_cast hk)
  have hYb : ∀ k : ℕ, k ≤ w → Yw χ.ω.W (k : ℤ) = 0 ∨ Yw χ.ω.W (k : ℤ) = 1 := fun k hk =>
    Yw_bit hWc (by positivity) (by change (k : ℤ) ≤ (w : ℤ); exact_mod_cast hk)
  have rowsF : ∀ x : Fin (w + 1), (Xw (χ.ω.compose χ.D) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      x ∈ Cc.rows.erase a) := by
    intro x
    have hk : x.val ≤ w := by have := x.isLt; omega
    rw [(hsrc 1 one_pos (by omega) x.val hk).1, Finset.mem_erase, hCcrows x]
    by_cases hxs : (x.val : ℤ) = s
    · have hxa : x = a := Fin.ext (by have : (a.val : ℤ) = s := ha; omega)
      rw [ite_eq_left hxs, hxs, hsw1]
      simp [hxa]
    · have hxa : x ≠ a := fun h => hxs (by rw [h]; exact ha)
      rw [ite_eq_right hxs, sub_zero]
      constructor
      · intro h
        refine ⟨hxa, ?_, h⟩
        by_contra hlt
        have h0 : x.val = 0 := by omega
        rw [h0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, h⟩; exact h
  have colsF : ∀ x : Fin (w + 1), (Yw (χ.ω.compose χ.D) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      x ∈ Cc.cols.erase bF) := by
    intro x
    have hk : x.val ≤ w := by have := x.isLt; omega
    rw [(hsrc 1 one_pos (by omega) x.val hk).2, Finset.mem_erase, hCccols x]
    by_cases hxt : (x.val : ℤ) = t
    · have hxb : x = bF := Fin.ext (by omega)
      rw [ite_eq_left hxt, hxt, htw1]
      simp [hxb]
    · have hxb : x ≠ bF := fun h => hxt (by rw [h]; exact hbF)
      rw [ite_eq_right hxt, sub_zero]
      constructor
      · intro h
        refine ⟨hxb, ?_, h⟩
        by_contra hge
        have hxw : (x.val : ℤ) = w := by omega
        have hz := Yw_span (P := χ.ω.W) (by change 1 ≤ (w : ℤ); exact_mod_cast hw0)
        change (x.val : ℤ) = (span χ.ω.W : ℤ) at hxw
        rw [hxw, hz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, h⟩; exact h
  have wSbf : oneTailFlagWeight Sbf.rows Sbf.cols = (χ.ω.W.card : ℤ) - s + t := by
    have e1 : Sbf.rows = Cc.rows.erase a := by
      ext x; rw [(hSbf x).1]; exact rowsF x
    have e2 : Sbf.cols = Cc.cols.erase bF := by
      ext x; rw [(hSbf x).2]; exact colsF x
    rw [e1, e2, weight_erase_both _ _ _ _ haC hbC, OneTailClosedFlags.weight_eq_area _ hWc, ha, hbF]
  -- the turned pin board reflects the forward pin board
  have srefl1 : ∀ x : Fin (w + 1), x ∈ Sbt.rows ↔ Fin.revPerm x ∈ Sbf.cols := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hSbt x).1, (hSbf (Fin.revPerm x)).2, hrv]
    have hr := (reflect_pin_words hF hspF (j := M - 1) (j' := 1) (by omega) hxw).1
    have h1 := (hsrc (M - 1) (by omega) (by omega) (w - x.val) (by omega)).2
    have h2 := (hsrc 1 one_pos (by omega) (w - x.val) (by omega)).2
    change Xw (rotate (χ.ω.compose χ.D)) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      Yw (χ.ω.compose χ.D) ((1 * p + (w - x.val) : ℕ) : ℤ) = 1
    rw [hr, h1, h2]
  have srefl2 : ∀ x : Fin (w + 1), x ∈ Sbt.cols ↔ Fin.revPerm x ∈ Sbf.rows := by
    intro x
    have hxw : x.val ≤ w := by have := x.isLt; omega
    have hrv : ((Fin.revPerm x : Fin (w + 1)).val) = w - x.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [(hSbt x).2, (hSbf (Fin.revPerm x)).1, hrv]
    have hr := (reflect_pin_words hF hspF (j := M - 1) (j' := 1) (by omega) hxw).2
    have h1 := (hsrc (M - 1) (by omega) (by omega) (w - x.val) (by omega)).1
    have h2 := (hsrc 1 one_pos (by omega) (w - x.val) (by omega)).1
    change Yw (rotate (χ.ω.compose χ.D)) ((1 * p + x.val : ℕ) : ℤ) = 1 ↔
      Xw (χ.ω.compose χ.D) ((1 * p + (w - x.val) : ℕ) : ℤ) = 1
    rw [hr, h1, h2]
  have wSbt : oneTailFlagWeight Sbt.rows Sbt.cols = oneTailFlagWeight Sbf.rows Sbf.cols :=
    flag_weight_reflect Sbf.card_rows_eq_card_cols srefl1 srefl2
  -- the weights of the two source caps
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
  have wSct : oneTailFlagWeight Sct.rows Sct.cols = (χ.ω.W.card : ℤ) - (w - t) := by
    rw [hSctB.1, hSctB.2]
    obtain ⟨haA, hr, hc⟩ := hBo
    dsimp only [OneTailActualCap.physicalBoard] at hr hc
    refine (congrArg₂ oneTailFlagWeight hr hc).trans ?_
    exact (weight_erase_row _ _ _ _ haA rfl).trans (by
      rw [OneTailClosedFlags.weight_eq_area _ (isConnectedSkew_rotate hWc),
        SkewGluing.Chart.card_rotate, hb])
  refine ⟨tF, tT, htF, htT, ?_⟩
  omega

end SkewRestorationBash
