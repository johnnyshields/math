/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastFlagMovesLower
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSourceWindow
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCapFlags

/-!
# The flag moves of the two-tail split-zero mate from the strictly lower change

`all_east_flag_moves_of_lower` for a source with both tails and every interior pin zero in both
readings.  The one-tail argument reads the source only through column counts of its boards: the
forward source pin board has as many columns as the forward cap, because it is the cap with one
column replaced; the turned pin board of the first pin reflects the forward board of the last pin;
and the two caps have the same number of columns.  The flag inclusions of the mate then follow
from the strictly lower change, exactly as in the one-tail case.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The cap row words are interior row words, in both readings, for a strictly lower change.** -/
theorem tts_split_cap_rows_both_lower {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hM3 : 2 ≤ span χ.D)
    (hlow : ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0) :
    ∀ (σ : Bool) (x : ℕ), 1 ≤ x → x ≤ χ.ω.width →
      Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1 →
        Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 := by
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  intro σ
  cases σ
  · exact cap_rows_in_first_pin_lower hH (oneTailOriginalRead H hH hNH false).top hN hwp
      (by omega) cH (hlow false)
  · exact cap_rows_in_first_pin_lower (isConnectedSkew_rotate hH)
      (oneTailOriginalRead H hH hNH true).top hN hwp (by omega) cHr (hlow true)

/-- **A zero pin of the two-tail source has as many columns as the cap.**  The pin board of the
forward source is the cap with the column `t` replaced by the column `0`. -/
theorem tts_split_source_pin_cols_card {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (_hF : IsConnectedSkew (χ.ω.compose χ.D)) (_hNF : span (χ.ω.compose χ.D) = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D) (hz : ordinarySourceLiveBit χ.D j = false)
    (Sb Sc : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1)))
    (hSb : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ Sb.rows ↔ Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ Sb.cols ↔ Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1))
    (hSc : ∀ x : Fin (χ.ω.width + 1),
      (x ∈ Sc.rows ↔ 1 ≤ x.val ∧ Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1) ∧
        (x ∈ Sc.cols ↔ 1 ≤ x.val ∧ Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) :
    Sb.cols.card = Sc.cols.card := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hpZ : (χ.ω.period.toNat : ℤ) = χ.period := hω.1.period_toNat_cast
  have hbit : Xw χ.D (j : ℤ) = 0 := by
    have hne : Xw χ.D (j : ℤ) ≠ 1 := fun h => by
      have : ordinarySourceLiveBit χ.D j = true := decide_eq_true h
      rw [hz] at this; exact Bool.false_ne_true this
    rcases Xw_bit hD (k := (j : ℤ)) (by positivity) (by exact_mod_cast hjM.le) with h | h
    · exact h
    · exact absurd h hne
  have hcontact := ordinary_source_hh_live_contacts hω hD hHH hp2 hph
  have hw0 : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
  have htw : t < (χ.ω.width : ℤ) := hph.2.2.2.1
  let w := χ.ω.width
  have hY : ∀ x : Fin (w + 1), Yw χ.ω.W (x.val : ℤ) = 0 ∨ Yw χ.ω.W (x.val : ℤ) = 1 := fun x =>
    Yw_bit hWc (by positivity) (by
      have := x.isLt
      have : (span χ.ω.W : ℤ) = w := rfl
      omega)
  have hpin : ∀ x : Fin (w + 1), Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + x.val : ℕ) : ℤ) =
      Yw χ.ω.W (x.val : ℤ) - (if (x.val : ℤ) = t then 1 else 0) := by
    intro x
    have h := two_tail_source_pin_flags hχ hW hHH hI hph (j := j) hj hjM (c := (x.val : ℤ))
      (by positivity) (by have := x.isLt; change (x.val : ℤ) ≤ (χ.ω.width : ℤ); omega)
    simp only [Nat.cast_add, Nat.cast_mul, hpZ]
    rw [h.2, hbit]
    simp
  have hcap : ∀ x : Fin (w + 1), Yw (χ.ω.compose χ.D) (x.val : ℤ) = Yw χ.ω.W (x.val : ℤ) := by
    intro x
    exact (ordinary_first_mark_closed_words hω hHH hp2 hph hD (k := (x.val : ℤ)) (by positivity)
      (by have := x.isLt; change (x.val : ℤ) ≤ (w : ℤ); omega)).2
  let Yset : Finset (Fin (w + 1)) := Finset.univ.filter fun x => Yw χ.ω.W (x.val : ℤ) = 1
  let ty : Fin (w + 1) := ⟨t.toNat, by omega⟩
  have hty : (ty.val : ℤ) = t := by simp only [ty]; omega
  have htY : ty ∈ Yset := by
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hty]; exact hcontact.2
  have h0Y : (0 : Fin (w + 1)) ∈ Yset := by
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Yw_zero _
  have e1 : Sb.cols = Yset.erase ty := by
    ext x
    rw [(hSb x).2, hpin x, Finset.mem_erase]
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hx := hY x
    have hxt : x = ty ↔ (x.val : ℤ) = t := by
      constructor
      · intro h; rw [h]; exact hty
      · intro h; exact Fin.ext (by omega)
    by_cases h : (x.val : ℤ) = t
    · rw [ite_eq_left h]
      constructor
      · intro h'; omega
      · rintro ⟨hne, -⟩; exact absurd (hxt.mpr h) hne
    · rw [ite_eq_right h]
      constructor
      · intro h'; exact ⟨fun hh => h (hxt.mp hh), by omega⟩
      · rintro ⟨-, h'⟩; omega
  have e2 : Sc.cols = Yset.erase 0 := by
    ext x
    rw [(hSc x).2, hcap x, Finset.mem_erase]
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hh => by rw [hh] at h1; simp at h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hh
      have hx0 : ¬ 1 ≤ x.val := hh
      exact h1 (Fin.ext (by rw [Fin.val_zero]; omega))
  rw [e1, e2, Finset.card_erase_of_mem htY, Finset.card_erase_of_mem h0Y]

/-- **The row lists of the cap and of the first interior window agree, in both readings, for a
strictly lower change.** -/
theorem tts_split_row_lists_equal_lower {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hlow : ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0) :
    ∀ (σ : Bool) (x : ℕ), x ≤ χ.ω.width →
      (Xw (oneTailOriginalRead H hH hNH σ).diagram ((1 * χ.ω.period.toNat + x : ℕ) : ℤ) = 1 ↔
        1 ≤ x ∧ Xw (oneTailOriginalRead H hH hNH σ).diagram (x : ℤ) = 1) := by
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
  -- ranks
  have rkBf := band_rank (hg := hgf) Bf hbf1
  have rkCf := band_rank (hg := hgf) Cf hbf0
  have rkBt := band_rank (hg := hgt) Bt hbt1
  have rkCt := band_rank (hg := hgt) Ct hbt0
  have rkSbf := band_rank (hg := hgsf) Sbf hsbf1
  have rkScf := band_rank (hg := hgsf) Scf hsbf0
  have rkSbm := band_rank (hg := hgsm) Sbm hsbm1
  have rkScm := band_rank (hg := hgsm) Scm hsbm0
  have rkSbt := band_rank (hg := hgst) Sbt hsbt1
  have rkSct := band_rank (hg := hgst) Sct hsbt0
  -- source: the forward pin boards and the cap have as many columns
  have c1 : (Sbf.cols.card : CohField) = Scf.cols.card := by
    exact_mod_cast tts_split_source_pin_cols_card hχ hW hHH hI hph ht hF hNF (j := 1) one_pos
      (by omega) (hz0 1 one_pos (by omega)) Sbf Scf hSbf hScf
  have c2 : (Sbm.cols.card : CohField) = Scm.cols.card := by
    exact_mod_cast tts_split_source_pin_cols_card hχ hW hHH hI hph ht hF hNF (j := M - 1)
      (by omega) (by omega) (hz0 (M - 1) (by omega) (by omega)) Sbm Scm hSbm hScm
  have c3 : (Scm.cols.card : CohField) = Scf.cols.card := by
    rw [← rkScm, ← rkScf]
  -- source: the turned pin board has as many columns as the forward board at the last pin has rows
  have hwN : w < N + 1 := by omega
  have hrefl : Sbt.cols.card = Sbm.rows.card := by
    refine Finset.card_equiv Fin.revPerm (fun i => ?_)
    rw [(hSbt i).2, (hSbm (Fin.revPerm i)).1]
    have hi := i.isLt
    have hrv : ((Fin.revPerm i : Fin (w + 1)).val) = w - i.val := by
      simp [Fin.revPerm_apply, Fin.val_rev]
    rw [hrv]
    have hle : (M - 1) * p + (w - i.val) ≤ span (χ.ω.compose χ.D) := by
      rw [hNF.trans (by rfl : N + 1 = N + 1)]
      have := Nat.mul_le_mul_right p (show M - 1 ≤ M by omega)
      omega
    have hT' := terminal_closed_words_rotate hF
      (x := (((M - 1) * p + (w - i.val) : ℕ) : ℤ)) (by positivity)
      (by exact_mod_cast hle)
    have hpos' : (span (χ.ω.compose χ.D) : ℤ) - (((M - 1) * p + (w - i.val) : ℕ) : ℤ) =
        ((1 * p + i.val : ℕ) : ℤ) := by
      have e : span (χ.ω.compose χ.D) = M * p + w := by rw [hNF]; exact hN
      rw [e]
      have hM1 : (M - 1) * p + p = M * p := by
        have : (M - 1 + 1) * p = M * p := by rw [Nat.sub_add_cancel (by omega)]
        rw [Nat.add_mul, one_mul] at this
        exact this
      have h2 : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h3 : ((w - i.val : ℕ) : ℤ) = (w : ℤ) - i.val := Nat.cast_sub (by omega)
      push_cast [h2, h3]
      ring
    rw [hpos'] at hT'
    rw [hT'.2]
  -- source: the two caps have the same number of columns
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 (by omega)
  have hTr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) := (f true).top
  obtain ⟨a, b, ha, hb, -, -, hAc, hBc⟩ := two_tail_source_cap_flags hω hHH hp2 hD hph ht hNF
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁)
  have hAcard : (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀).cols.card =
      (cellProfile χ.ω.W).1 := by
    have := congrArg Finset.card hAc
    rw [Finset.card_map, SkewCoframeRigidity.Coframe.card_colSet] at this
    exact this
  have hrank := ordinary_one_tail_source_rank_of_literal_cols hWc hWc rfl
    (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀)
    (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁) hAc hBc
  have hfA := cap_flags_of_words hF (f false).top hwN hc₀
  have hfB := cap_flags_of_words hFr hTr hwN hc₁
  have hScfA : Scf.cols = (OneTailActualCap.ofCut (χ.ω.compose χ.D) w hc₀).cols := by
    ext x; rw [(hScf x).2, (hfA x).2]
  have hSctB : Sct.cols = (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) w hc₁).cols := by
    ext x; rw [(hSct x).2, (hfB x).2]
  have hcaps : Sct.cols.card = Scf.cols.card := by
    rw [hSctB, hScfA]
    omega
  -- the mate pair sums
  have tz1 : -Matrix.trace (oneTailBand (h false) p w 1 * physicalRawMatrix (w + 1)) +
      -Matrix.trace (oneTailBand (h true) p w 1 * physicalRawMatrix (w + 1)) =
      -Matrix.trace (oneTailBand (f false) p w 1 * physicalRawMatrix (w + 1)) +
      -Matrix.trace (oneTailBand (f true) p w 1 * physicalRawMatrix (w + 1)) := by
    rw [← neg_trace_add, ← neg_trace_add, hB1]
  have tz0 : -Matrix.trace (oneTailBand (h false) p w 0 * physicalRawMatrix (w + 1)) +
      -Matrix.trace (oneTailBand (h true) p w 0 * physicalRawMatrix (w + 1)) =
      -Matrix.trace (oneTailBand (f false) p w 0 * physicalRawMatrix (w + 1)) +
      -Matrix.trace (oneTailBand (f true) p w 0 * physicalRawMatrix (w + 1)) := by
    rw [← neg_trace_add, ← neg_trace_add, hB0]
  have rBf : -Matrix.trace (oneTailBand (h false) p w 1 * physicalRawMatrix (w + 1)) =
      (Bf.cols.card : CohField) := rkBf
  have rBt : -Matrix.trace (oneTailBand (h true) p w 1 * physicalRawMatrix (w + 1)) =
      (Bt.cols.card : CohField) := rkBt
  have rCf : -Matrix.trace (oneTailBand (h false) p w 0 * physicalRawMatrix (w + 1)) =
      (Cf.cols.card : CohField) := rkCf
  have rCt : -Matrix.trace (oneTailBand (h true) p w 0 * physicalRawMatrix (w + 1)) =
      (Ct.cols.card : CohField) := rkCt
  have rSbf : -Matrix.trace (oneTailBand (f false) p w 1 * physicalRawMatrix (w + 1)) =
      (Sbf.cols.card : CohField) := rkSbf
  have rSbt : -Matrix.trace (oneTailBand (f true) p w 1 * physicalRawMatrix (w + 1)) =
      (Sbt.cols.card : CohField) := rkSbt
  have rScf : -Matrix.trace (oneTailBand (f false) p w 0 * physicalRawMatrix (w + 1)) =
      (Scf.cols.card : CohField) := rkScf
  have rSct : -Matrix.trace (oneTailBand (f true) p w 0 * physicalRawMatrix (w + 1)) =
      (Sct.cols.card : CohField) := rkSct
  rw [rBf, rBt, rSbf, rSbt] at tz1
  rw [rCf, rCt, rScf, rSct] at tz0
  have hsq : ∀ B : OrdinaryGapBoard (physicalRawMatrix (w + 1)), B.rows.card = B.cols.card :=
    fun B => B.card_rows_eq_card_cols
  have hSbt' : Sbt.cols.card = Scf.cols.card := by
    have h1 : Sbm.cols.card = Scm.cols.card := by exact_mod_cast c2
    have h2 : Scm.cols.card = Scf.cols.card := by exact_mod_cast c3
    rw [hrefl, hsq Sbm, h1, h2]
  have hSbf' : Sbf.cols.card = Scf.cols.card := by exact_mod_cast c1
  have hsumN : Bf.cols.card + Bt.cols.card = Cf.cols.card + Ct.cols.card := by
    have : ((Bf.cols.card + Bt.cols.card : ℕ) : CohField) = ((Cf.cols.card + Ct.cols.card : ℕ) :
        CohField) := by
      push_cast
      rw [tz1, tz0, hSbf', hSbt', hcaps]
    exact_mod_cast this
  -- the inclusions
  have hinc := tts_split_cap_rows_both_lower hχ hW hI hF hNF hH hs hNH hM3 hlow
  have hsubF : Cf.rows ⊆ Bf.rows := by
    intro x hx
    have h1 := (hCf x).1.mp hx
    have := hinc false x.val h1.1 (by have := x.isLt; omega) h1.2
    exact (hBf x).1.mpr this
  have hsubT : Ct.rows ⊆ Bt.rows := by
    intro x hx
    have h1 := (hCt x).1.mp hx
    have := hinc true x.val h1.1 (by have := x.isLt; omega) h1.2
    exact (hBt x).1.mpr this
  have lF := Finset.card_le_card hsubF
  have lT := Finset.card_le_card hsubT
  have eF := hsq Cf
  have eF' := hsq Bf
  have eT := hsq Ct
  have eT' := hsq Bt
  have hF_eq : Cf.rows = Bf.rows :=
    Finset.eq_of_subset_of_card_le hsubF (by omega)
  have hT_eq : Ct.rows = Bt.rows :=
    Finset.eq_of_subset_of_card_le hsubT (by omega)
  intro σ x hx
  have hxF : x < w + 1 := by omega
  cases σ
  · have h1 := (hBf ⟨x, hxF⟩).1
    have h2 := (hCf ⟨x, hxF⟩).1
    rw [← hF_eq] at h1
    exact h1.symm.trans h2
  · have h1 := (hBt ⟨x, hxF⟩).1
    have h2 := (hCt ⟨x, hxF⟩).1
    rw [← hT_eq] at h1
    exact h1.symm.trans h2


/-- **The first-pin column words of the split-zero mate, in both readings, for a strictly lower
change.** -/
theorem tts_split_pin_cols_both_lower {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hlow : ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0)
    (σ : Bool) :
    let R := oneTailOriginalRead H hH hNH σ
    let p := χ.ω.period.toNat
    let w := χ.ω.width
    (Yw R.diagram ((1 * p : ℕ) : ℤ) = 0 ∧ ∀ x : ℕ, x ≤ w → 1 ≤ x →
        (Yw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R.diagram (x : ℤ) = 1)) ∨
      (Yw R.diagram ((1 * p : ℕ) : ℤ) = 1 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ w ∧ Yw R.diagram (t : ℤ) = 1 ∧
        ∀ x : ℕ, x ≤ w → 1 ≤ x →
          (Yw R.diagram ((1 * p + x : ℕ) : ℤ) = 1 ↔ Yw R.diagram (x : ℤ) = 1 ∧ x ≠ t)) := by
  intro R p w
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have hrows := tts_split_row_lists_equal_lower hχ hW hHH hI hph ht hF hNF hH hs hNH hz0 hM3
    hlow σ
  cases σ
  · exact pin_cols_words_lower hH (oneTailOriginalRead H hH hNH false).top hN hwp (by omega) cH
      (hlow false) hrows
  · exact pin_cols_words_lower (isConnectedSkew_rotate hH) (oneTailOriginalRead H hH hNH true).top
      hN hwp (by omega) cHr (hlow true) hrows

/-- **The flag moves of the split-zero mate follow from the strictly lower change.** -/
theorem tts_split_flag_moves_of_lower {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hlow : ∀ (σ : Bool) (i j : Fin (χ.ω.width + 1)), i ≠ 0 → i ≤ j →
      (oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 0) i j = 0) :
    AllEastFlagMoves H χ hH hNH := by
  refine ⟨tts_split_row_lists_equal_lower hχ hW hHH hI hph ht hF hNF hH hs hNH hz0 hM3 hlow,
    fun σ => ?_⟩
  have h0 := tts_split_pin_cols_both_lower hχ hW hHH hI hph ht hF hNF hH hs hNH hz0 hM3 hlow σ
  dsimp only at h0
  rcases h0 with ⟨h0, hx⟩ | ⟨h0, t, ht1, htw, hYt, hx⟩
  · exact ⟨0, Or.inl ⟨rfl, h0, hx⟩⟩
  · exact ⟨t, Or.inr ⟨ht1, htw, h0, hYt, hx⟩⟩

end SkewRestorationBash
