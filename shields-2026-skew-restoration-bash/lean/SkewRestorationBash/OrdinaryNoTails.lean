/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.ChartReceipt
import SkewRestorationBash.LiveCapAssembly
import SkewRestorationBash.EmptyRibbonEnergy
import SkewRestorationBash.OrdinaryCapLabels
import SkewRestorationBash.OrdinaryLiveChart
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRibbonPeriod.Empty.SeamOrient
import SkewRestorationBash.OrdinarySeatGeometry

/-!
# The native words for an ordinary overlap without tails

The native chart exit uses the actual end cuts and both literal flag words.
A connected overlap can be made from the first marked proper minor even when
no marked site has a live occurrence. The live and no-live observations supply
these words by different routes (`rs:ordinary-no-tails`).
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- Actual closed-word receipts at the unchanged mate. Interior marked and private
coordinates return literally. The two live slots are left free at internal seams;
only the omission at the respective true cap is prescribed. -/
structure OrdinaryNoTailWords (H : Diagram) (M : ℕ) (p w : ℤ) : Prop where
  marked : ∀ j r : ℤ, 0 ≤ j → j ≤ M → 0 < r → r < w →
    Xw H (j * p + r) = Xw H r ∧ Yw H (j * p + r) = Yw H r
  privateWords : ∀ j r : ℤ, 0 ≤ j → j < M → w < r → r < p →
    Xw H (j * p + r) = Xw H r ∧ Yw H (j * p + r) = Yw H r
  fixedRows : ∀ j : ℤ, 0 ≤ j → j ≤ M → Xw H (j * p) = 0
  fixedCols : ∀ j : ℤ, 0 ≤ j → j ≤ M → Yw H (j * p + w) = 0
  firstCapRow : Xw H w = 0
  lastCapCol : Yw H ((M : ℤ) * p) = 0

private theorem no_tails_fixed_word {H : Diagram} {M : ℕ} {p w : ℤ}
    (hm : 1 ≤ M) (hw : 0 < w) (hp : w < p)
    (hspan : (span H : ℤ) = (M : ℤ) * p + w) (hword : OrdinaryNoTailWords H M p w)
    (k : ℤ) (hk : 0 ≤ k) (hkN : k ≤ span H) :
    let read := ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)
    (k % p ∉ holesB .a w 0 → Xw H k = Xw H read) ∧
    (k % p ∉ holesA .a w 0 → Yw H k = Yw H read) := by
  have hp₀ : 0 < p := by omega
  have hM₀ : (1 : ℤ) ≤ M := by exact_mod_cast hm
  by_cases hk₀ : k = 0
  · subst k
    simp [natPos, ordinaryLiveReadPosition, hp₀]
  let j := k / p
  let r := k % p
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ hp₀.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hp₀
  have hkr : k = j * p + r := by
    dsimp [j, r]
    rw [mul_comm]
    exact (Int.mul_ediv_add_emod k p).symm
  have hj₀ : 0 ≤ j := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) hp₀.le
    rw [neg_one_mul] at he
    omega
  have hjM : j ≤ M := by
    by_contra! hn
    have he := mul_le_mul_of_nonneg_right (show (M : ℤ) + 1 ≤ j by omega) hp₀.le
    rw [add_mul, one_mul] at he
    omega
  change (r ∉ holesB .a w 0 → Xw H k =
      Xw H (ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k))) ∧
    (r ∉ holesA .a w 0 → Yw H k =
      Yw H (ordinaryLiveReadPosition p ((M : ℤ) * p) (natPos p M k)))
  by_cases hr : r = 0
  · have hj : 0 < j := by
      by_contra! hn
      have : j = 0 := by omega
      rw [this, hr, zero_mul, add_zero] at hkr
      exact hk₀ hkr
    have hdiv : (k - 1) / p = j - 1 := by
      apply ediv_eq_of_bounds hp₀
      · rw [sub_mul, one_mul]; omega
      · rw [show j - 1 + 1 = j by ring]; omega
    have hpos : natPos p M k = p := by
      rw [natPos, ite_eq_right (show ¬ k ≤ 0 by omega), hdiv,
        min_eq_left (show j - 1 ≤ (M : ℤ) - 1 by omega), hkr, hr, add_zero]
      ring
    rw [hpos, ordinaryLiveReadPosition, ite_eq_right (lt_irrefl p), sub_self, add_zero]
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · rw [hkr, hr, add_zero, hword.fixedRows j hj₀ hjM,
        hword.fixedRows (M : ℤ) (by omega) le_rfl]
    · simp [holesA, hr] at h
  · have hrpos : 0 < r := by omega
    have hdiv : (k - 1) / p = j := by
      apply ediv_eq_of_bounds hp₀
      · omega
      · rw [add_mul, one_mul]; omega
    by_cases hLast : j = M
    · have hpos : natPos p M k = p + r := by
        rw [natPos, ite_eq_right (show ¬ k ≤ 0 by omega), hdiv, hLast,
          min_eq_right (show (M : ℤ) - 1 ≤ M by omega), hkr, hLast]
        ring
      rw [hpos, ordinaryLiveReadPosition, ite_eq_right (show ¬ p + r < p by omega)]
      have hread : (M : ℤ) * p + (p + r - p) = k := by rw [hkr, hLast]; ring
      rw [hread]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · have hj' : j < M := by omega
      have hpos : natPos p M k = r := by
        rw [natPos, ite_eq_right (show ¬ k ≤ 0 by omega), hdiv,
          min_eq_left (show j ≤ (M : ℤ) - 1 by omega), hkr]
        ring
      rw [hpos, ordinaryLiveReadPosition, ite_eq_left hrp, hkr]
      rcases lt_trichotomy r w with hlt | he | hgt
      · obtain ⟨hx, hy⟩ := hword.marked j r hj₀ hjM hrpos hlt
        exact ⟨fun _ => hx, fun _ => hy⟩
      · rw [he]
        refine ⟨fun h => (h (by simp only [holesB, Finset.mem_singleton])).elim, fun _ => ?_⟩
        exact (hword.fixedCols j hj₀ hjM).trans
          (by simpa only [zero_mul, zero_add] using
            (hword.fixedCols 0 le_rfl (by omega)).symm)
      · obtain ⟨hx, hy⟩ := hword.privateWords j r hj₀ hj' hgt hrp
        exact ⟨fun _ => hx, fun _ => hy⟩

private theorem no_tails_connected_overlap {H : Diagram} {w : ℕ}
    (hH : IsConnectedSkew H) (hw : 0 < w) (hwH : w ≤ span H)
    (hpin : HasPhysicalSquareCutBefore H w) :
    ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧ minContent U = minContent H ∧
      diagLo U (minContent U) = diagLo H (minContent H) ∧
      ∀ k : ℤ, 0 < k → k < (w : ℤ) → Xw U k = Xw H k ∧ Yw U k = Yw H k := by
  let A := ordFold_wA H
  let B := ordFold_wB H
  have hL : w - 1 < span H := by omega
  have hword := ordFold_wordData_wA_wB hH
  have hh := (physical_square_cut_after_iff_word_height hH hL).mp
    (by rw [show w - 1 + 1 = w by omega]; exact hpin)
  have hlast : heightWord A B (w - 1) = 1 := by
    rw [ordFold_heightWord_wA_wB hH _ hL]
    rwa [hwd_eq_height hH (by omega) (by exact_mod_cast hL)] at hh
  have hd : IsBitData w A B :=
    ⟨hw, fun k h1 h2 => hword.bits k h1 (h2.trans_le hwH),
      fun k hk => hword.pos k (hk.trans_le hwH), hlast⟩
  let V := fromBits w A B
  let a := diagLo H (minContent H)
  let v : ℤ × ℤ := (a, a + minContent H)
  let U := translate v V
  have hV : IsConnectedSkew V := isConnectedSkew_fromBits hd
  have hv : content v = minContent H := by simp [v, content]
  have hminV : minContent V = 0 := minContent_fromBits hd
  have hU : IsConnectedSkew U := isConnectedSkew_translate v hV
  have hspanV : span V = w := span_fromBits hd
  have hspanU : span U = w := (span_translate v).trans hspanV
  have hminU : minContent U = minContent H := by
    change minContent (translate v V) = _
    rw [minContent_translate hV.2.1, hminV, zero_add, hv]
  have hdiag : diagLo V 0 = 0 := by
    simpa only [V, Nat.cast_zero, bitsLo, Finset.range_zero, Finset.sum_empty, neg_zero] using
      diagLo_fromBits hd hw
  have hb := diagLo_translate (D := V) v (minContent V) (minContent_mem hV.2.1)
  rw [hminV, zero_add, hv, hdiag, zero_add] at hb
  refine ⟨U, hU, hspanU, hminU, by rw [hminU]; exact hb, ?_⟩
  intro k hk hkw
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk)
  have h1 : 1 ≤ l := by omega
  have h2 : l < w := by exact_mod_cast hkw
  have h1z : (1 : ℤ) ≤ l := by exact_mod_cast h1
  have hVz : (l : ℤ) < span V := by rw [hspanV]; exact hkw
  have hUz : (l : ℤ) < span U := by rw [hspanU]; exact hkw
  have hHz : (l : ℤ) < span H := by exact_mod_cast h2.trans_le hwH
  have ha := bitA_fromBits hd h1 h2
  have hb' := bitB_fromBits hd h1 h2
  rw [Xw_of_mem h1z hUz, Xw_of_mem h1z hHz, Yw_of_mem h1z hUz, Yw_of_mem h1z hHz]
  change wordB (translate v V) l = wordB H l ∧ wordA (translate v V) l = wordA H l
  rw [wordA_translate hV v h1z hVz, wordB_translate hV v h1z hVz]
  change bitA V (minContent V + l) = A l at ha
  change bitB V (minContent V + l) = B l at hb'
  change bitB V (minContent V + l) = B l ∧ bitA V (minContent V + l) = A l
  rw [hminV, zero_add] at ha hb' ⊢
  exact ⟨hb', ha⟩

private theorem no_tails_cap_words {H U : Diagram} {M : ℕ} {p w : ℤ}
    (hH : IsConnectedSkew H) (hU : IsConnectedSkew U) (hm : 1 ≤ M)
    (hspan : (span H : ℤ) = (M : ℤ) * p + w) (hwidth : (span U : ℤ) = w)
    (hword : OrdinaryNoTailWords H M p w)
    (hinner : ∀ k : ℤ, 0 < k → k < w → Xw U k = Xw H k ∧ Yw U k = Yw H k) :
    (∀ k : ℤ, 0 ≤ k → k ≤ w → Xw H k = Xw U k - (if k = w then 1 else 0) ∧
      Yw H k = Yw U k) ∧
    (∀ k : ℤ, 0 ≤ k → k ≤ w → Xw H ((M : ℤ) * p + k) = Xw U k ∧
      Yw H ((M : ℤ) * p + k) = Yw U k - (if k = 0 then 1 else 0)) := by
  have hw : 1 ≤ w := by rw [← hwidth]; exact span_pos hU
  have hxU : Xw U w = 1 := by rw [← hwidth]; exact Xw_span (span_pos hU)
  have hyU : Yw U w = 0 := by rw [← hwidth]; exact Yw_span (span_pos hU)
  constructor
  · intro k hk hkw
    by_cases h0 : k = 0
    · subst k
      simp [Xw_zero, Yw_zero, show (0 : ℤ) ≠ w by omega]
    by_cases h1 : k = w
    · subst k
      have hyH : Yw H w = 0 := by
        simpa only [zero_mul, zero_add] using hword.fixedCols 0 le_rfl (by omega)
      simp [hword.firstCapRow, hyH, hxU, hyU]
    obtain ⟨hx, hy⟩ := hinner k (by omega) (by omega)
    exact ⟨by rw [ite_eq_right h1, sub_zero]; exact hx.symm, hy.symm⟩
  · intro k hk hkw
    by_cases h0 : k = 0
    · subst k
      rw [add_zero, hword.fixedRows _ (by omega) le_rfl, hword.lastCapCol, Xw_zero, Yw_zero]
      simp
    by_cases h1 : k = w
    · subst k
      rw [← hspan, Xw_span (span_pos hH), Yw_span (span_pos hH), hxU, hyU]
      simp [show w ≠ 0 by omega]
    obtain ⟨hx, hy⟩ := hinner k (by omega) (by omega)
    obtain ⟨ha, hb⟩ := hword.marked M k (by omega) le_rfl (by omega) (by omega)
    exact ⟨ha.trans hx.symm, by rw [ite_eq_right h0, sub_zero]; exact hb.trans hy.symm⟩

/-- Once the two actual words are stationary at the nonvariable sites, the no-tail
chart of the original mate is supplied even without a live pole. The overlap is
built from the original first proper minor, and the decoder retains both strict
occupied-factor inequalities. -/
theorem ordinary_no_tails_chart_of_native_words {H : Diagram} (hH : IsConnectedSkew H)
    {M p w : ℕ} (hM : 2 ≤ M) (hw : 0 < w) (hp : w < p)
    (hspan : span H = M * p + w) (hc : OrdinaryRibbonGridCuts H M p w)
    (hproperMark : HasPhysicalSquareCutBefore H w)
    (hword : OrdinaryNoTailWords H M p w) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
      ψ.ω.case = .a ∧ ψ.ω.HasPhases w 0 ∧ span ψ.ω.W = w ∧
      span ψ.D = M ∧ ψ.D.card = span ψ.D ∧ ψ.D.card < H.card ∧ ψ.ω.E.card < H.card := by
  have hspanZ : (span H : ℤ) = (M : ℤ) * (p : ℤ) + (w : ℤ) := by exact_mod_cast hspan
  have hwp : (w : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hMn : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
  have hN₁ : M * p ≤ span H := by omega
  have hN₂ : p ≤ span H := hMn.trans hN₁
  obtain ⟨U, hU, hwidth, hmin, hlo, hmatch⟩ :=
    no_tails_connected_overlap hH hw (hp.le.trans hN₂) hproperMark
  have hwidthZ : (span U : ℤ) = (w : ℤ) := by exact_mod_cast hwidth
  obtain ⟨hLow, hHigh⟩ := no_tails_cap_words hH hU (by omega : 1 ≤ M)
    hspanZ hwidthZ hword hmatch
  have hPin (j : ℕ) (hbound : j < M) : hwd H ((j * p + w : ℕ) : ℤ) = 1 := by
    have hjp : j * p < M * p := Nat.mul_lt_mul_of_pos_right hbound (by omega)
    exact (physical_square_cut_after_iff_word_height hH (by omega)).mp (hc.2 j hbound)
  have hEnd (k : ℕ) (hk0 : 0 < k) (hk : k ≤ span H)
      (hCut : HasPhysicalSquareCutBefore H k) :
      diagLo H (minContent H + (k : ℤ) - 1) =
        diagHi H (minContent H + (k : ℤ) - 1) := by
    have hpred : k - 1 < span H := by omega
    have hh := (physical_square_cut_after_iff_word_height hH hpred).mp
      (by rw [show k - 1 + 1 = k by omega]; exact hCut)
    rw [hwd_eq_height hH (by positivity) (by exact_mod_cast hpred), height] at hh
    rw [Nat.cast_sub (show 1 ≤ k by omega)] at hh
    have harg : minContent H + ((k : ℤ) - 1) = minContent H + (k : ℤ) - 1 := by ring
    rw [Nat.cast_one, harg] at hh
    omega
  have hMp : 0 < M * p := Nat.mul_pos (by omega) (by omega)
  obtain ⟨ψ, hψ, hχ, hperiod, hW, hcase, hphase, _, hD, hcard, hstrictD, hstrictE⟩ :=
    ordinary_live_pinned_chart hH hU hM (by exact_mod_cast hw) hwp hwidthZ hspanZ
      (by exact_mod_cast hw : (0 : ℤ) < w) le_rfl le_rfl (by exact_mod_cast hw) hmin hlo.symm
      (hEnd p (by omega) hN₂ (by simpa only [one_mul] using hc.1 1 (by decide) (by omega)))
      (by simpa only [Nat.cast_mul] using hEnd (M * p) hMp hN₁ (hc.1 M (by omega) le_rfl))
      hLow hHigh (fun j hj hjM => by
        obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        have hh := hPin a (by exact_mod_cast hjM)
        push_cast at hh
        exact hh)
      (no_tails_fixed_word (by omega) (by exact_mod_cast hw) hwp hspanZ hword)
  exact ⟨ψ, hψ, hχ, hperiod, hcase, hphase, hW.symm ▸ hwidth, hD, hcard, hstrictD, hstrictE⟩

/-- Apply the original strict lower-area fiber theorem only after decoding the
same specified mate. Both occupied factors are returned below its area. -/
theorem ordinary_no_tails_fiber_of_native_words {a : ℕ}
    (hJ : SkewAreaInduction.JointPackage a) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (harea : F.card = a + 1)
    {M p w : ℕ} (hM : 2 ≤ M) (hw : 0 < w) (hp : w < p)
    (hspan : span H = M * p + w) (hc : OrdinaryRibbonGridCuts H M p w)
    (hproperMark : HasPhysicalSquareCutBefore H w) (hword : OrdinaryNoTailWords H M p w) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
      ψ.ω.case = .a ∧ ψ.ω.HasPhases w 0 ∧
      (2 ≤ ψ.D.card ∧ ψ.D.card ≤ a) ∧ (2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card ≤ a) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨ψ, hψ, hchart, hperiod, hcase, hphase, _, _, _, _, _⟩ :=
    ordinary_no_tails_chart_of_native_words hH hM hw hp hspan hc hproperMark hword
  have hHn : H.card = a + 1 :=
    (SkewAreaInduction.card_eq_of_cellSchur_eq
      (SkewAreaInduction.isConnectedSkew_of_isSourceMinimal hχ) hH hwhole).symm.trans harea
  have hbound := chart_factor_bounds hψ hchart
  rw [hHn, Nat.add_sub_cancel] at hbound
  exact ⟨ψ, hψ, hchart, hperiod, hcase, hphase, hbound.1, hbound.2,
    prescribed_fiber_of_chart hJ hχ hwhole harea hH hψ hchart⟩

section Stationarity

open SkewCoframeRigidity.Coframe (CohField)

variable {d L : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d) CohField

private theorem no_tail_shift_apply_mul (q : ℕ) (X : Mat) (i j : Fin d) :
    (ordinaryStrideShift CohField d q * X) i j =
      if _h : q ≤ i.val then X ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩ j else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hi : q ≤ i.val
  · rw [dite_eq_left hi]
    let k : Fin d := ⟨i.val - q, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hk : i.val = k.val + q := by change i.val = i.val - q + q; omega
    rw [Finset.sum_eq_single k]
    · change (if i.val = k.val + q then (1 : CohField) else 0) * X k j = X k j
      rw [ite_eq_left hk, one_mul]
    · intro l _ hl
      have he : i.val ≠ l.val + q := by
        intro he
        apply hl
        exact Fin.ext (by change l.val = i.val - q; omega)
      simp [ordinaryStrideShift, he]
    · simp
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn : i.val ≠ j.val + q := by omega
    simp [ordinaryStrideShift, hn]

private theorem no_tail_shift_mul_lower (q : ℕ) (X : Mat)
    (h : ∀ i k : Fin d, i.val + q < k.val → X i k = 0) :
    ∀ i j : Fin d, i < j → (ordinaryStrideShift CohField d q * X) i j = 0 := by
  intro i j hij
  rw [no_tail_shift_apply_mul]
  split
  · rename_i hi
    exact h _ _ (by change i.val - q + q < j.val; omega)
  · rfl

/-- A finite physical raw shift commutes with the truncated moving coframe. -/
theorem no_tail_shift_commute (q : ℕ) (a : ℕ → CohField) :
    Commute (ordinaryStrideShift CohField d q) (Shields.toeplitzLower a d) := by
  let b : ℕ → CohField := fun i => if i = q then 1 else 0
  have hb : ordinaryStrideShift CohField d q = Shields.toeplitzLower b d := by
    apply Matrix.ext
    intro i j
    by_cases h : j.val ≤ i.val
    · have he : i.val = j.val + q ↔ i.val - j.val = q := by omega
      simp [ordinaryStrideShift, b, h, he]
    · have he : i.val ≠ j.val + q := by omega
      simp [ordinaryStrideShift, b, h, he]
  rw [hb]
  change _ * _ = _ * _
  rw [Shields.toeplitzLower_mul, Shields.toeplitzLower_mul]
  congr 1
  funext k
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun i => a (k - i) * b i) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega, mul_comm]

/-- At each physically projected edge the two moving normalizers are retained.
The equal-stride scalar is read only after the greatest-offset support bound. -/
private theorem no_tail_supported_edge (q : ℕ) (Am Ap Bm Bp Sm Sp : Mat)
    (cm cp fm fp : ℕ → CohField)
    (hn : Bm + Bp = Am + Ap)
    (he : pathEdge (ordinaryStrideShift CohField d q) (Shields.toeplitzLower cm d) Am Bm +
          pathEdge (ordinaryStrideShift CohField d q) (Shields.toeplitzLower cp d) Ap Bp =
        pathEdge (ordinaryStrideShift CohField d q) (Shields.toeplitzLower fm d) Sm Sm +
          pathEdge (ordinaryStrideShift CohField d q) (Shields.toeplitzLower fp d) Sp Sp)
    (hself₀ : tracePair (ordinaryStrideShift CohField d q)
        (ordinaryStrideShift CohField d q) Am Am +
        tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Ap Ap =
      tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Sm Sm +
        tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Sp Sp)
    (hself₁ : tracePair (ordinaryStrideShift CohField d q)
        (ordinaryStrideShift CohField d q) Bm Bm +
        tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Bp Bp =
      tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Sm Sm +
        tracePair (ordinaryStrideShift CohField d q) (ordinaryStrideShift CohField d q) Sp Sp)
    (hbound : ∀ i j : Fin d, i.val + q < j.val → (Bm - Am) i j = 0) :
    let Z := ordinaryStrideShift CohField d q * (Bm - Am)
    (∑ i, (Z i i) ^ 2) = (cm 0 - cp 0) * Matrix.trace Z := by
  intro Z
  let T := ordinaryStrideShift CohField d q
  let W := Shields.toeplitzLower cm d - Shields.toeplitzLower cp d
  have hZ : ∀ i j : Fin d, i < j → Z i j = 0 := no_tail_shift_mul_lower q _ hbound
  have hW : ∀ i j : Fin d, i < j → W i j = 0 := by
    intro i j hij
    have hn : ¬ j.val ≤ i.val := not_le.mpr (show i.val < j.val from hij)
    simp [W, Shields.toeplitzLower_apply, hn]
  have hWd (i : Fin d) : W i i = cm 0 - cp 0 := by simp [W]
  have h := empty_edge_polarization T (Shields.toeplitzLower cm d)
    (Shields.toeplitzLower cp d) (Shields.toeplitzLower fm d)
    (Shields.toeplitzLower fp d) Am Ap Bm Bp Sm Sp
    (no_tail_shift_commute q cm) (no_tail_shift_commute q cp)
    (no_tail_shift_commute q fm) (no_tail_shift_commute q fp) hn he hself₀ hself₁
  rw [tracePair_self_eq_sum_squares T _ hZ] at h
  change (∑ i, (Z i i) ^ 2) = Matrix.trace (Z * W) at h
  rw [trace_mul_lower Z W hZ hW] at h
  simp only [hWd] at h
  rw [Matrix.trace, Finset.mul_sum]
  simpa only [Matrix.diag_apply, mul_comm (cm 0 - cp 0)] using h

/-- The scalar cancellation across the two actual nonwrapped strides. The
matrices are the paid physical projections; `hEdge` is their complete
derivative equality, not an equality of shortened parents. Zero residual
phase is allowed and does not differentiate a new zeroth raw. -/
theorem ordinary_no_tail_stationary_upper
    (A : Bool → ℕ → Mat) (S : Bool → Mat)
    (c f : Bool → ℕ → ℕ → ℕ → CohField) (_hL : 0 < L)
    (hNode : ∀ j ≤ L, A false j + A true j = S false + S true)
    (hSelf : ∀ j ≤ L, ∀ q < d,
      let T := ordinaryStrideShift CohField d q
      tracePair T T (A false j) (A false j) + tracePair T T (A true j) (A true j) =
        tracePair T T (S false) (S false) + tracePair T T (S true) (S true))
    (hEdge : ∀ j t q, (t = 1 ∨ t = L) → j + t ≤ L → q < d →
      let T := ordinaryStrideShift CohField d q
      pathEdge T (Shields.toeplitzLower (c false t q) d) (A false j) (A false (j + t)) +
        pathEdge T (Shields.toeplitzLower (c true t q) d) (A true j) (A true (j + t)) =
      pathEdge T (Shields.toeplitzLower (f false t q) d) (S false) (S false) +
        pathEdge T (Shields.toeplitzLower (f true t q) d) (S true) (S true))
    (hOpp : ∀ q < d, c false L q 0 - c true L q 0 = -(c false 1 q 0 - c true 1 q 0)) :
    ∀ j ≤ L, ∀ i k : Fin d, i ≤ k → A false j i k = A false 0 i k := by
  classical
  let W := fun q => ∃ j < L, ∃ i k : Fin d, k.val = i.val + q ∧
    (A false (j + 1) - A false j) i k ≠ 0
  let m := (Finset.range d).filter W
  have hnone : ¬ m.Nonempty := by
    intro hm
    let v := m.max' hm
    have hvm : v ∈ m := Finset.max'_mem m hm
    obtain ⟨hvd, j, hj, i, k, hik, hne⟩ := Finset.mem_filter.mp hvm
    have hv : v < d := Finset.mem_range.mp hvd
    have hadj (l : ℕ) (hl : l < L) (a b : Fin d) (hab : a.val + v < b.val) :
        (A false (l + 1) - A false l) a b = 0 := by
      by_contra h
      have hB := b.isLt
      have hs : b.val - a.val ∈ m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), l, hl, a, b, by omega, h⟩
      have hh : b.val - a.val ≤ v := Finset.le_max' m _ hs
      omega
    have hfixed (l : ℕ) (hl : l ≤ L) (a b : Fin d) (hab : a.val + v < b.val) :
        A false l a b = A false 0 a b := by
      induction l with
      | zero => rfl
      | succ l ih =>
        exact (sub_eq_zero.mp (hadj l (by omega) a b hab)).trans (ih (by omega))
    let T := ordinaryStrideShift CohField d v
    let Z (j t : ℕ) : Mat := T * (A false (j + t) - A false j)
    have hrec (j t : ℕ) (ht : t = 1 ∨ t = L) (hj : j + t ≤ L) :
        (∑ a : Fin d, (Z j t a a) ^ 2) =
          (c false t v 0 - c true t v 0) * Matrix.trace (Z j t) := by
      have hj₀ : j ≤ L := by omega
      refine no_tail_supported_edge v _ _ _ _ _ _ _ _ _ _
        ((hNode _ hj).trans (hNode _ hj₀).symm) (hEdge _ _ _ ht hj hv)
        (hSelf _ hj₀ _ hv) (hSelf _ hj _ hv) (fun a b hab => ?_)
      exact sub_eq_zero.mpr ((hfixed _ hj a b hab).trans (hfixed _ hj₀ a b hab).symm)
    have ht : (∑ j ∈ Finset.range L, Matrix.trace (Z j 1)) = Matrix.trace (Z 0 L) := by
      simpa only [Z, zero_add, mul_sub, Matrix.trace_sub] using
        Finset.sum_range_sub (fun j => Matrix.trace (T * A false j)) L
    let δ := c false 1 v 0 - c true 1 v 0
    have hAdjSum : (∑ j : Fin L, ∑ a : Fin d, (Z j.val 1 a a) ^ 2) =
        δ * Matrix.trace (Z 0 L) := by
      let f (j : ℕ) : CohField := ∑ a : Fin d, (Z j 1 a a) ^ 2
      change (∑ j : Fin L, f j.val) = _
      rw [Fin.sum_univ_eq_sum_range f, ← ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        hrec j 1 (Or.inl rfl) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hLast : (∑ a : Fin d, (Z 0 L a a) ^ 2) = -δ * Matrix.trace (Z 0 L) := by
      have h := hrec 0 L (Or.inr rfl) (by omega)
      rw [hOpp v hv] at h
      exact h
    let ksum : (Fin L × Fin d) ⊕ Fin d → CohField :=
      Sum.elim (fun z => Z z.1.val 1 z.2 z.2) (fun a => Z 0 L a a)
    have hsq : ∑ x, (ksum x) ^ 2 = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      change (∑ j : Fin L, ∑ a : Fin d, (Z j.val 1 a a) ^ 2) +
        (∑ a : Fin d, (Z 0 L a a) ^ 2) = 0
      rw [hAdjSum, hLast, neg_mul, add_neg_cancel]
    have hz : Z j 1 k k = 0 := empty_eq_zero_of_sum_squares ksum hsq (Sum.inl (⟨j, hj⟩, k))
    change (ordinaryStrideShift CohField d v *
      (A false (j + 1) - A false j)) k k = 0 at hz
    rw [no_tail_shift_apply_mul, dite_eq_left (show v ≤ k.val by omega)] at hz
    have hk : (⟨k.val - v, (Nat.sub_le _ _).trans_lt k.isLt⟩ : Fin d) = i :=
      Fin.ext (by change k.val - v = i.val; omega)
    exact hne (hk ▸ hz)
  intro j
  induction j with
  | zero => exact fun _ _ _ _ => rfl
  | succ j ih =>
    intro hj i k hik
    have he : (A false (j + 1) - A false j) i k = 0 := by
      by_contra hn
      have hk := k.isLt
      have hm : k.val - i.val ∈ m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), j, by omega, i, k, by omega, hn⟩
      exact hnone ⟨_, hm⟩
    exact (sub_eq_zero.mp he).trans (ih (by omega) i k hik)

end Stationarity

section NativeFlags

open SkewAreaInduction (profileBetaDiagram)
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Ambient" => Matrix (Fin (n + 1)) (Fin (n + 1)) CohField

private theorem no_tail_embedding_positions (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    (i : Fin (cellProfile D).1) :
    (wholeProperRows (cellProfile D).2 hD i).val = rowPos (profileBetaDiagram (cellProfile D).2) i ∧
    (wholeProperCols (cellProfile D).2 hD i).val =
      colPos (profileBetaDiagram (cellProfile D).2) i := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  have hr := rowPos_cast B i
  have hc := colPos_cast B i
  change (rowPos B i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hr
  change (colPos B i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hc
  rw [P.zeta_last, sub_zero] at hr hc
  exact ⟨by exact_mod_cast (whole_proper_row_int P hD i).trans hr.symm,
    by exact_mod_cast (whole_proper_col_int P hD i).trans hc.symm⟩

private theorem no_tail_square_embeddings (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    {x : ℕ} (hc : HasPhysicalSquareCutBefore D x) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hD i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hD i).val) x := by
  intro i
  obtain ⟨hr, hc'⟩ := no_tail_embedding_positions D hD i
  change (wholeProperRows (cellProfile D).2 hD i).val < x ↔
    (wholeProperCols (cellProfile D).2 hD i).val < x
  rw [hr, hc']
  exact hc i

/-- A comparison on and above the diagonal of two windows of the same actual
reading returns the complete respective original flag lists, not just their
positive components. Both windows must have genuine square cuts on both ends. -/
theorem ordinary_no_tail_native_flags_of_upper (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = Top) {a b d : ℕ}
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1)
    (ha₀ : HasPhysicalSquareCutBefore D a) (ha₁ : HasPhysicalSquareCutBefore D (a + d))
    (hb₀ : HasPhysicalSquareCutBefore D b) (hb₁ : HasPhysicalSquareCutBefore D (b + d))
    (hupper : ∀ i j : Fin d, i ≤ j →
      emptyRibbonPhysicalQ D hD (strideWindow ha i) (strideWindow ha j) =
        emptyRibbonPhysicalQ D hD (strideWindow hb i) (strideWindow hb j)) :
    let R := Set.range (wholeProperRows (cellProfile D).2 hD)
    let C := Set.range (wholeProperCols (cellProfile D).2 hD)
    (∀ i, strideWindow ha i ∈ R ↔ strideWindow hb i ∈ R) ∧
      ∀ i, strideWindow ha i ∈ C ↔ strideWindow hb i ∈ C := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  let U := embeddedNegativeInverse rows cols B
  let g := wholeCreationCoefficients P hD
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hD)
  let G := toeplitzGaugeUnit d hg
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hD
  have hlocal {t : ℕ} (ht : t + d ≤ n + 1) (hl : HasPhysicalSquareCutBefore D t)
      (hr : HasPhysicalSquareCutBefore D (t + d)) :
      ∃ (s : Finset (Fin (cellProfile D).1)) (r c : ↥s ↪ Fin d) (V : Matrix ↥s ↥s CohField),
        (physicalRawMatrix d).submatrix r c * V = 1 ∧
        V * (physicalRawMatrix d).submatrix r c = 1 ∧
        (∀ x, x ∈ Set.range r ↔ strideWindow ht x ∈ Set.range rows) ∧
        (∀ x, x ∈ Set.range c ↔ strideWindow ht x ∈ Set.range cols) ∧
        (emptyRibbonPhysicalQ D hD).submatrix (strideWindow ht) (strideWindow ht) =
          normalizedInverse G (embeddedNegativeInverse r c V) := by
    have hl' := no_tail_square_embeddings D hD hl
    have hr' := no_tail_square_embeddings D hD hr
    obtain ⟨s, r, c, V, iAB, iBA, hR, hC, hV⟩ :=
      empty_window_native ht rows cols B hAB hBA hl' hr'
    refine ⟨s, r, c, V, iAB, iBA, hR, hC, ?_⟩
    change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg) U).submatrix _ _ = _
    rw [ordinary_normalized_window U ht g hg
      (ordinary_raw_cut_of_square_flags rows cols B hBA _ hl')
      (ordinary_raw_cut_of_square_flags rows cols B hBA _ hr')]
    exact congrArg (normalizedInverse G) hV
  obtain ⟨s, r, c, A, h1, h2, hra, hca, ha'⟩ := hlocal ha ha₀ ha₁
  obtain ⟨s', r', c', A', h1', h2', hrb, hcb, hb'⟩ := hlocal hb hb₀ hb₁
  have toeplitzLower (a : ℕ → CohField) : (Shields.toeplitzLower a d).IsLowerTriangular := by
    intro i j hij
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show i.val < j.val from hij))]
  have hRaw : (physicalRawMatrix d).IsLowerTriangular := toeplitzLower physicalLetters
  have hG : (↑G : Matrix (Fin d) (Fin d) CohField).IsLowerTriangular := toeplitzLower g
  have hcomp (i j : Fin d) (hij : i ≤ j) :
      normalizedInverse G (embeddedNegativeInverse r c A) i j =
        normalizedInverse G (embeddedNegativeInverse r' c' A') i j := by
    rw [← ha', ← hb']
    exact hupper i j hij
  obtain ⟨hR, hC, _⟩ := upper_recognition r c r' c' (physicalRawMatrix d) hRaw
    A A' h1 h2 h1' h2' G G hG hG hcomp
  exact ⟨fun i => (hra i).symm.trans (hR ▸ hrb i),
    fun i => (hca i).symm.trans (hC ▸ hcb i)⟩

/-- Both actual proper flags are absent at this original physical coordinate. -/
def NoTailVacant (D : Diagram) (x : ℕ) : Prop :=
  let B := profileBetaDiagram (cellProfile D).2
  x ∉ rowSet B ∧ x ∉ colSet B

private theorem no_tail_adjacent_cut_at_vacancy (D : Diagram) (x : ℕ)
    (hv : NoTailVacant D x) :
    HasPhysicalSquareCutBefore D x ↔ HasPhysicalSquareCutBefore D (x + 1) := by
  let B := profileBetaDiagram (cellProfile D).2
  have hl (i : Fin (cellProfile D).1) : rowPos B i ≠ x :=
    fun hi => hv.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have hr (i : Fin (cellProfile D).1) : colPos B i ≠ x :=
    fun hi => hv.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
  have he₁ (i : Fin (cellProfile D).1) : rowPos B i < x ↔ rowPos B i < x + 1 := by
    have := hl i
    omega
  have he₂ (i : Fin (cellProfile D).1) : colPos B i < x ↔ colPos B i < x + 1 := by
    have := hr i
    omega
  constructor
  · intro h i
    exact (he₁ i).symm.trans ((h i).trans (he₂ i))
  · intro h i
    exact (he₁ i).trans ((h i).trans (he₂ i).symm)

/-- If both original source readings are vacant at a proposed no-live lip and
one cut is already supplied in each, both actual cuts transport separately.
No pole, order of occurrences, or proposed mate chart is used. -/
theorem ordinary_no_tail_transport_vacant_cuts {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {x : ℕ} (hx : x < span F) (hf : NoTailVacant F x) (hr : NoTailVacant (rotate F) x)
    (cF : HasPhysicalSquareCutBefore F x ∨ HasPhysicalSquareCutBefore F (x + 1))
    (cR : HasPhysicalSquareCutBefore (rotate F) x ∨ HasPhysicalSquareCutBefore (rotate F) (x + 1)) :
    (HasPhysicalSquareCutBefore H x ∧ HasPhysicalSquareCutBefore H (x + 1)) ∧
      (HasPhysicalSquareCutBefore (rotate H) x ∧
        HasPhysicalSquareCutBefore (rotate H) (x + 1)) := by
  have h1 := no_tail_adjacent_cut_at_vacancy F x hf
  have h2 := no_tail_adjacent_cut_at_vacancy (rotate F) x hr
  have hF₀ : HasPhysicalSquareCutBefore F x := cF.elim id h1.mpr
  have hR₀ : HasPhysicalSquareCutBefore (rotate F) x := cR.elim id h2.mpr
  obtain ⟨hL, hL'⟩ := paired_physical_square_cut_of_whole hF hH hwhole hx.le hF₀ hR₀
  obtain ⟨hU, hU'⟩ := paired_physical_square_cut_of_whole hF hH hwhole
    (Nat.succ_le_of_lt hx) (h1.mp hF₀) (h2.mp hR₀)
  exact ⟨⟨hL, hU⟩, ⟨hL', hU'⟩⟩

private theorem no_tail_whole_cap_eq (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top) :
    (wholePhysicalCoframeCap (cellProfile D).2 hD).normalized = emptyRibbonPhysicalQ D hD := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  let U := wholePhysicalCoframeCap P hD
  have he : U.negativeInverse = embeddedNegativeInverse rows cols B :=
    (physical_coframe_cap_of_embeddings_preserves rows cols B
      (fun ⟨i, hi⟩ => whole_proper_rows_ne_zero P hD i hi)
      (fun ⟨i, hi⟩ => whole_proper_cols_ne_zero P hD i hi)
      (whole_proper_inverse_laws P hD).1 (whole_proper_inverse_laws P hD).2).2.2
  have hg : U.gauge = toeplitzGaugeUnit (n + 1) (embedded_creation_coefficient_zero rows cols B
      (whole_proper_cols_ne_zero P hD)) := by
    apply Units.ext
    change Shields.toeplitzLower
      (columnCoefficients (creationColumn U.negativeInverse (physicalRawMatrix (n + 1))
        (Pi.single 0 1))) (n + 1) = _
    rw [he]; rfl
  change normalizedInverse U.gauge U.negativeInverse = _
  rw [hg, he]; rfl

private theorem no_tail_cap_profile_congr {P Q : AnyProfile} (e : P = Q)
    (hP : P.2.xi 0 = Top) (hQ : Q.2.xi 0 = Top) :
    (wholePhysicalCoframeCap P.2 hP).normalized =
      (wholePhysicalCoframeCap Q.2 hQ).normalized := by
  subst Q
  rfl

/-- Complete Schur equality gives the sum of the two own-gauged physical
inverses on the common original coordinate set. -/
theorem no_tail_q_pair {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (f : (cellProfile F).2.xi 0 = Top) (fr : (cellProfile (rotate F)).2.xi 0 = Top)
    (h : (cellProfile H).2.xi 0 = Top) (hr : (cellProfile (rotate H)).2.xi 0 = Top) :
    emptyRibbonPhysicalQ H h + emptyRibbonPhysicalQ (rotate H) hr =
      emptyRibbonPhysicalQ F f + emptyRibbonPhysicalQ (rotate F) fr := by
  have hs' : (cellProfile F).2.schur = (cellProfile H).2.schur := by
    simpa only [cellSchur_of_isConnectedSkew hF, cellSchur_of_isConnectedSkew hH] using hs
  have he := whole_global_normalized_sum (cellProfile F).2 (cellProfile H).2 f h hs'
  have ef := no_tail_cap_profile_congr (cellProfile_rotate hF).symm
    ((profile_rotate_top (cellProfile F).2).trans f) fr
  have eh := no_tail_cap_profile_congr (cellProfile_rotate hH).symm
    ((profile_rotate_top (cellProfile H).2).trans h) hr
  rw [ef, eh, no_tail_whole_cap_eq F f, no_tail_whole_cap_eq H h,
    no_tail_whole_cap_eq (rotate F) fr, no_tail_whole_cap_eq (rotate H) hr] at he
  exact he.symm

private theorem no_tail_row_absent_iff (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1)) :
    x.val ∉ rowSet (profileBetaDiagram (cellProfile D).2) ↔
      ¬ ∃ i, wholeProperRows (cellProfile D).2 hD i = x := by
  apply not_congr
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    exact ⟨i, Fin.ext ((no_tail_embedding_positions D hD i).1.trans hi)⟩
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
      (no_tail_embedding_positions D hD i).1.symm.trans (congrArg Fin.val hi)⟩

private theorem no_tail_flags_absent (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1))
    (hl : HasPhysicalSquareCutBefore D x.val) (hr : HasPhysicalSquareCutBefore D (x.val + 1))
    (hz : ¬ ∃ i, wholeProperRows (cellProfile D).2 hD i = x) : NoTailVacant D x.val := by
  have hr' := (no_tail_row_absent_iff D hD x).mpr hz
  have he : x.val ∈ rowSet (profileBetaDiagram (cellProfile D).2) ↔
      x.val ∈ colSet (profileBetaDiagram (cellProfile D).2) :=
    physical_singleton_flags_of_two_cuts D x.val hl hr
  exact ⟨hr', fun h => hr' (he.mpr h)⟩

/-- The original paired diagonal excludes a genuine unit at a transported
vacant lip, since its value would be `-1` and neither actual read can contribute
a positive value. This uses the two complete geometrical readings. -/
theorem ordinary_no_tail_vacancy_of_whole {F H : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {x : ℕ} (hx : x < span F) (hf : NoTailVacant F x) (hr : NoTailVacant (rotate F) x)
    (cF : HasPhysicalSquareCutBefore F x ∨ HasPhysicalSquareCutBefore F (x + 1))
    (cR : HasPhysicalSquareCutBefore (rotate F) x ∨ HasPhysicalSquareCutBefore (rotate F) (x + 1)) :
    (NoTailVacant H x ∧ HasPhysicalSquareCutBefore H x ∧ HasPhysicalSquareCutBefore H (x + 1)) ∧
      (NoTailVacant (rotate H) x ∧ HasPhysicalSquareCutBefore (rotate H) x ∧
        HasPhysicalSquareCutBefore (rotate H) (x + 1)) := by
  let n := span F - 1
  have hn : span F = n + 1 := by dsimp [n]; omega
  have hspan : span H = span F := (span_eq_of_cellSchur_eq hF hH hs).symm
  have hTop (E : Diagram) (hE : IsConnectedSkew E) (he : span E = span F) :
      (cellProfile E).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hE, he, hn]
  let f := hTop F hF rfl
  let fr := hTop (rotate F) (isConnectedSkew_rotate hF) span_rotate
  let h := hTop H hH hspan
  let hr' := hTop (rotate H) (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
  let u : Fin (n + 1) := ⟨x, by rw [← hn]; exact hx⟩
  have hf' : ¬ ∃ i, wholeProperRows (cellProfile F).2 f i = u :=
    (no_tail_row_absent_iff F f u).mp hf.1
  have hfr' : ¬ ∃ i, wholeProperRows (cellProfile (rotate F)).2 fr i = u :=
    (no_tail_row_absent_iff (rotate F) fr u).mp hr.1
  have h1 := no_tail_adjacent_cut_at_vacancy F x hf
  have h2 := no_tail_adjacent_cut_at_vacancy (rotate F) x hr
  have hl := cF.elim id h1.mpr
  have hl' := cR.elim id h2.mpr
  obtain ⟨⟨ha, hb⟩, ha', hb'⟩ :=
    ordinary_no_tail_transport_vacant_cuts hF hH hs hx hf hr cF cR
  have hobs := congrArg (fun Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField => Q u u)
    (no_tail_q_pair hF hH hs f fr h hr')
  simp only [Matrix.add_apply, empty_ribbon_grid_diagonal F f u hl (h1.mp hl),
    empty_ribbon_grid_diagonal (rotate F) fr u hl' (h2.mp hl'),
    ite_eq_right hf', ite_eq_right hfr', neg_zero, add_zero] at hobs
  rw [empty_ribbon_grid_diagonal H h u ha hb,
    empty_ribbon_grid_diagonal (rotate H) hr' u ha' hb'] at hobs
  have hres :
      (¬ ∃ i, wholeProperRows (cellProfile H).2 h i = u) ∧
      (¬ ∃ i, wholeProperRows (cellProfile (rotate H)).2 hr' i = u) := by
    by_cases hL : ∃ i, wholeProperRows (cellProfile H).2 h i = u
    · by_cases hR : ∃ i, wholeProperRows (cellProfile (rotate H)).2 hr' i = u
      · exfalso; norm_num [hL, hR] at hobs
      · exfalso; norm_num [hL, hR] at hobs
    · by_cases hR : ∃ i, wholeProperRows (cellProfile (rotate H)).2 hr' i = u
      · exfalso; norm_num [hL, hR] at hobs
      · exact ⟨hL, hR⟩
  exact ⟨⟨no_tail_flags_absent H h u ha hb hres.1, ha, hb⟩,
    ⟨no_tail_flags_absent (rotate H) hr' u ha' hb' hres.2, ha', hb'⟩⟩

private theorem no_tail_vacant_of_closed_words {D : Diagram} (hD : IsConnectedSkew D)
    {x : ℕ} (hx₀ : 0 < x) (hxN : x < span D)
    (hX : Xw D (x : ℤ) = 0) (hY : Yw D (x : ℤ) = 0) : NoTailVacant D x := by
  let P := (cellProfile D).2
  let B := profileBetaDiagram P
  have hN : (x : ℤ) < span D := by exact_mod_cast hxN
  have hx : (1 : ℤ) ≤ x := by exact_mod_cast hx₀
  have hX' := Xw_of_mem (P := D) hx hN
  have hY' := Yw_of_mem (P := D) hx hN
  refine ⟨?_, ?_⟩
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hw := rowPos_cast B i
    change (rowPos B i : ℤ) = P.xi i.succ - P.zeta (Fin.last _) at hw
    rw [P.zeta_last, sub_zero, hi] at hw
    have hmem := (SkewRibbonPeriod.mem_xi_iff_word hD (x : ℤ)).mp
      (Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, hw.symm⟩)
    rcases hmem with he | ⟨_, _, he⟩ <;> omega
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
    have hw := colPos_cast B i
    change (colPos B i : ℤ) = P.zeta i.castSucc - P.zeta (Fin.last _) at hw
    rw [P.zeta_last, sub_zero, hi] at hw
    have hmem := (SkewRibbonPeriod.mem_zeta_iff_word hD (x : ℤ)).mp
      (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, hw.symm⟩)
    rcases hmem with he | ⟨_, _, he⟩ <;> omega

/-- On the true cap reads of an actual no-tail HH source, the internal
coordinate `w` is vacant. Its vacancy and both adjacent cuts return on the
unchanged mate independently of any live marked slot. -/
theorem ordinary_no_tail_true_caps {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H) :
    (NoTailVacant H ω.width ∧ HasPhysicalSquareCutBefore H ω.width ∧
      HasPhysicalSquareCutBefore H (ω.width + 1)) ∧
      (NoTailVacant (rotate H) ω.width ∧ HasPhysicalSquareCutBefore (rotate H) ω.width ∧
        HasPhysicalSquareCutBefore (rotate H) (ω.width + 1)) := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hwZ : (span ω.W : ℤ) = ω.widthZ := rfl
  have hw := hω.width_pos
  have hw₀ : 0 < ω.width := by
    have hev : (0 : ℤ) < (ω.width : ℤ) := by change 0 < ω.widthZ; omega
    exact_mod_cast hev
  obtain ⟨hN, cF, cR⟩ := ordinary_source_marked_square_cuts hω hp hD
  have hF' := ordinary_first_mark_closed_words hω ha hp hph hD
    (k := ω.widthZ) (by omega) le_rfl
  have hR' := ordinary_turned_first_mark_closed_words hω ha hp hph hD
    (k := 0) le_rfl (by omega)
  have hxW : Xw ω.W ω.widthZ = 1 := by rw [← hwZ]; exact Xw_span (span_pos hW)
  have hyW : Yw ω.W ω.widthZ = 0 := by rw [← hwZ]; exact Yw_span (span_pos hW)
  simp only [hxW, hyW] at hF'
  simp only [sub_zero, Yw_zero, Xw_zero] at hR'
  exact ordinary_no_tail_vacancy_of_whole hF hH hwhole hN
    (no_tail_vacant_of_closed_words hF hw₀ hN hF'.1 hF'.2)
    (no_tail_vacant_of_closed_words (isConnectedSkew_rotate hF) hw₀
      (by rwa [span_rotate]) hR'.1 hR'.2) (Or.inr cF) (Or.inr cR)

private theorem no_tail_source_zero_grid {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hrow : IsRowDiagram D) :
    (∀ j : ℤ, 0 < j → j ≤ span D →
      Xw (ω.compose D) (j * ω.period) = 0 ∧ Yw (ω.compose D) (j * ω.period) = 0) ∧
    (∀ j : ℤ, 0 ≤ j → j < span D →
      Xw (ω.compose D) (j * ω.period + ω.widthZ) = 0 ∧
        Yw (ω.compose D) (j * ω.period + ω.widthZ) = 0) := by
  let p := ω.period
  let w := ω.widthZ
  let M : ℤ := span D
  let F := ω.compose D
  have hp₀ : 0 < p := by change 0 < ω.period; omega
  have hw : 0 < w := hω.width_pos
  have hwp : w < p := hω.width_lt_period
  have hspan : (span F : ℤ) = M * p + w := MarkedInner.span_compose_Z hω.1 hD
  have hphase : ω.HasPhases w 0 := Or.inr ⟨hω.2, hph⟩
  have hports (j : ℤ) (hj : 0 ≤ j) (hJ : j ≤ M) :
      Xw F (j * p + w) = Xw D j ∧ Yw F (j * p) = Yw D j := by
    have he := hω.ports_a hD ha hph j hj hJ
    simpa only [ha, portDecode, add_zero, Prod.mk.injEq] using he
  have hreader (j r : ℤ) (hj : 0 ≤ j) (hjM : j < M) (hr : 0 < r) (hrp : r < p) :
      natPos p M (j * p + r) = r := by
    have hpos : 0 < j * p + r := by have := mul_nonneg hj hp₀.le; omega
    have hdiv : (j * p + r - 1) / p = j := by
      apply ediv_eq_of_bounds hp₀
      · omega
      · rw [add_mul, one_mul]; omega
    rw [natPos, ite_eq_right (not_le.mpr hpos), hdiv, min_eq_left (show j ≤ M - 1 by omega)]
    ring
  have hNativeY : Yw ω.E w = 0 := by
    have hF₀ := ordinary_first_mark_closed_words hω ha hp hph hD (k := w) hw.le le_rfl
    have hwF : w ≤ (span F : ℤ) := by
      rw [hspan]
      have hm : 0 ≤ M := by dsimp [M]; positivity
      exact le_add_of_nonneg_left (mul_nonneg hm hp₀.le)
    have hn := (hω.1.compose_native hphase hp hD w hw.le hwF).2
    have ht : w % p ∉ holesA ω.case w 0 := by
      rw [ha, Int.emod_eq_of_lt hw.le hwp]
      simp [holesA, hw.ne']
    have hh := hn ht
    have hread := hreader 0 w le_rfl (by have := span_pos hD; omega) hw hwp
    simp only [zero_mul, zero_add] at hread
    change Yw F w = Yw ω.E (natPos p M w) at hh
    rw [hread] at hh
    rw [← hh, hF₀.2]
    exact Yw_span (span_pos hω.nonemptyMark.2.1)
  have hNativeX : Xw ω.E p = 0 :=
    (SkewAreaInduction.native_period_seam_nonvariable hω.1 hphase).1
      (by simp [ha, holesB, (ne_of_lt hw : (0 : ℤ) ≠ w)])
  constructor
  · intro j hj hJ
    change j ≤ M at hJ
    have hjp : 0 < j * p := mul_pos hj hp₀
    have hjN : j * p ≤ (span F : ℤ) := by
      rw [hspan]
      exact (mul_le_mul_of_nonneg_right hJ hp₀.le).trans (le_add_of_nonneg_right hw.le)
    have hXM := (hω.1.compose_native hphase hp hD (j * p) hjp.le hjN).1
      (by
        change (j * p) % p ∉ holesB ω.case w 0
        have he : (j * p) % p = 0 := by
          simpa only [zero_add, Int.zero_emod] using Int.add_mul_emod_self_right 0 j p
        rw [he]
        simp [ha, holesB, (ne_of_lt hw : (0 : ℤ) ≠ w)])
    have hdiv : (j * p - 1) / p = j - 1 := by
      apply ediv_eq_of_bounds hp₀
      · rw [sub_mul, one_mul]; omega
      · rw [show j - 1 + 1 = j by ring]; omega
    have hread : natPos p M (j * p) = p := by
      rw [natPos, ite_eq_right (not_le.mpr hjp), hdiv,
        min_eq_left (show j - 1 ≤ M - 1 by omega)]
      ring
    change Xw F (j * p) = Xw ω.E (natPos p M (j * p)) at hXM
    rw [hread] at hXM
    refine ⟨hXM.trans hNativeX, (hports j hj.le hJ).2.trans ?_⟩
    rcases lt_or_eq_of_le hJ with hj' | hj'
    · have h1 : 1 ≤ j := by omega
      rw [Yw_of_mem h1 hj']
      exact (SkewRibbonPeriod.words_row hD hrow h1 hj').1
    · rw [hj']
      exact Yw_span (span_pos hD)
  · intro j hj hJ
    change j < M at hJ
    have hjN : j * p + w ≤ (span F : ℤ) := by
      rw [hspan]
      simpa only [add_comm w] using add_le_add_right
        (mul_le_mul_of_nonneg_right hJ.le hp₀.le) w
    have hj₀ : 0 ≤ j * p + w := add_nonneg (mul_nonneg hj hp₀.le) hw.le
    have hYM := (hω.1.compose_native hphase hp hD (j * p + w) hj₀ hjN).2
      (by
        change (j * p + w) % p ∉ holesA ω.case w 0
        rw [ha, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hw.le hwp]
        simp [holesA, hw.ne'])
    change Yw F (j * p + w) = Yw ω.E (natPos p M (j * p + w)) at hYM
    rw [hreader j w hj hJ hw hwp] at hYM
    refine ⟨(hports j hj hJ.le).1.trans ?_, hYM.trans hNativeY⟩
    by_cases hz : j = 0
    · rw [hz, Xw_zero]
    · have h1 : 1 ≤ j := by omega
      rw [Xw_of_mem h1 hJ]
      exact (SkewRibbonPeriod.words_row hD hrow h1 hJ).2

/-- In the genuine no-live (all-east row source) branch all lips of the marked
proper interiors are vacant on the two actual mates. Transport starts from the
larger actual marked cuts and never introduces the true exterior as a flag. -/
theorem ordinary_no_tail_no_live_lips {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hrow : IsRowDiagram D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (ω.compose D) = cellSchur H) :
    let p := ω.period.toNat
    let w := ω.width
    let M := span D
    (∀ j, 0 < j → j ≤ M →
      (NoTailVacant H (j * p) ∧ HasPhysicalSquareCutBefore H (j * p + 1)) ∧
        (NoTailVacant (rotate H) (j * p) ∧ HasPhysicalSquareCutBefore (rotate H) (j * p + 1))) ∧
    (∀ j, j < M →
      (NoTailVacant H (j * p + w) ∧ HasPhysicalSquareCutBefore H (j * p + w)) ∧
        (NoTailVacant (rotate H) (j * p + w) ∧
          HasPhysicalSquareCutBefore (rotate H) (j * p + w))) := by
  intro p w M
  let F := ω.compose D
  have hF := hω.1.isConnectedSkew_compose hD
  have hD' := isConnectedSkew_rotate hD
  have hF' := isConnectedSkew_rotate hF
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp₀ : 0 < p := by exact_mod_cast (show (0 : ℤ) < p by rw [hpZ]; omega)
  have hw₀ : 0 < w := by
    have he : (0 : ℤ) < (w : ℤ) := by
      change 0 < ω.widthZ
      have := hω.width_pos
      omega
    exact_mod_cast he
  obtain ⟨hN, cF, cR⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have ha' : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
  have hph' : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
    simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
  have hsrc := no_tail_source_zero_grid hω ha hp hph hD hrow
  have hturn := no_tail_source_zero_grid hω.rotate ha' (by rwa [MarkedInner.period_rotate])
    hph' hD' (SkewRibbonPeriod.isRowDiagram_rotate hrow)
  rw [MarkedInner.rotate_compose hD.2.1 ω, span_rotate, MarkedInner.period_rotate,
    MarkedInner.widthZ_rotate] at hturn
  constructor
  · intro j hj hjM
    have hL : 0 < j * p := Nat.mul_pos hj hp₀
    have hU : j * p < span F := by
      have hjp := Nat.mul_le_mul_right p hjM
      change span F = M * p + w at hN
      omega
    have hsrc' := hsrc.1 (j : ℤ) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    have hturn' := hturn.1 (j : ℤ) (by exact_mod_cast hj) (by exact_mod_cast hjM)
    have he : (((j * p : ℕ) : ℤ)) = (j : ℤ) * ω.period := by rw [Nat.cast_mul, hpZ]
    have V₁ := no_tail_vacant_of_closed_words hF hL hU
      (by rw [he]; exact hsrc'.1) (by rw [he]; exact hsrc'.2)
    have V₂ := no_tail_vacant_of_closed_words hF' hL (by rwa [span_rotate])
      (by rw [he]; exact hturn'.1) (by rw [he]; exact hturn'.2)
    obtain ⟨⟨h1, _, h2⟩, h3, _, h4⟩ := ordinary_no_tail_vacancy_of_whole hF hH hwhole
      hU V₁ V₂ (Or.inl (cF.1 j hj hjM)) (Or.inl (cR.1 j hj hjM))
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · intro j hj
    have hL : 0 < j * p + w := by omega
    have hU : j * p + w < span F := by
      have hjp := Nat.mul_lt_mul_of_pos_right hj hp₀
      change span F = M * p + w at hN
      omega
    have hsrc' := hsrc.2 (j : ℤ) (by positivity) (by exact_mod_cast hj)
    have hturn' := hturn.2 (j : ℤ) (by positivity) (by exact_mod_cast hj)
    have he : (((j * p + w : ℕ) : ℤ)) = (j : ℤ) * ω.period + ω.widthZ := by
      rw [Nat.cast_add, Nat.cast_mul, hpZ]; rfl
    have V₁ := no_tail_vacant_of_closed_words hF hL hU
      (by rw [he]; exact hsrc'.1) (by rw [he]; exact hsrc'.2)
    have V₂ := no_tail_vacant_of_closed_words hF' hL (by rwa [span_rotate])
      (by rw [he]; exact hturn'.1) (by rw [he]; exact hturn'.2)
    obtain ⟨⟨h1, h2, _⟩, h3, h4, _⟩ := ordinary_no_tail_vacancy_of_whole hF hH hwhole
      hU V₁ V₂ (Or.inr (cF.2 j hj)) (Or.inr (cR.2 j hj))
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- A true flag cut is a northeast zero rectangle in the actual moving gauge. -/
theorem no_tail_normalized_cut (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    {x : ℕ} (hc : HasPhysicalSquareCutBefore D x) :
    ordinarySeatCut (emptyRibbonPhysicalQ D hD) x := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hD
  let cols := wholeProperCols P hD
  let B := wholeProperInverse P
  let g := wholeCreationCoefficients P hD
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hD)
  exact ordinary_normalized_cut_of_square_flags rows cols B (whole_proper_inverse_laws P hD).2
    x (no_tail_square_embeddings D hD hc) g hg

/-- Projection at the actual physical raw `h_(ell+q)` on two equally wide
windows a physical stride `ell` apart. At a no-live marked window this may
end exactly at the proper cutoff; the true terminal flag need not be added. -/
theorem ordinary_no_tail_projected_physical (D : Diagram)
    (hD : (cellProfile D).2.xi 0 = Top) {a ell d q : ℕ}
    (ha : a + d ≤ n + 1) (hb : a + ell + d ≤ n + 1)
    (u : Fin (n + 1)) (hu : u.val = ell + q) (hu₀ : 0 < u.val)
    (cL : HasPhysicalSquareCutBefore D a)
    (cR : HasPhysicalSquareCutBefore D (a + ell + d))
    (cU : HasPhysicalSquareCutBefore D ell) :
    let Q := emptyRibbonPhysicalQ D hD
    (matrixDerivative (rawLetterDerivation u.val) Q).submatrix (strideWindow hb) (strideWindow ha) =
      pathEdge (ordinaryStrideShift CohField d q)
        (Shields.toeplitzLower (fun r => columnCoefficients (Q *ᵥ Pi.single u 1) (ell + r)) d)
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
  let P := (cellProfile D).2
  have hl := no_tail_normalized_cut D hD cL
  have hr := no_tail_normalized_cut D hD cR
  have hd := no_tail_normalized_cut D hD cU
  exact ordinary_stride_project_embedded_derivative
    (wholeProperRows P hD) (wholeProperCols P hD) (wholeProperInverse P)
    (whole_proper_cols_ne_zero P hD) u hu₀ (whole_proper_inverse_laws P hD).1
    (whole_proper_inverse_laws P hD).2 q ha hb hu
    (fun k j hk => hl k _ hk (by change a ≤ a + j.val; omega))
    (fun i k hk => hr _ k (by change a + ell + i.val < _; have := i.isLt; omega) hk)
    (fun k hk => hd k u hk (by omega))

/-- In the actual no-live route the constant of the moving multiplier is zero
at every phase, including zero phase at a positive physical driver. -/
theorem ordinary_no_tail_driver_vacant (D : Diagram) (hD : (cellProfile D).2.xi 0 = Top)
    {ell : ℕ} (hN : ell < n + 1) (hv : NoTailVacant D ell)
    (cL : HasPhysicalSquareCutBefore D ell) (cR : HasPhysicalSquareCutBefore D (ell + 1))
    (u : Fin (n + 1)) (hu : ell ≤ u.val) :
    columnCoefficients (emptyRibbonPhysicalQ D hD *ᵥ Pi.single u 1) ell = 0 := by
  let x : Fin (n + 1) := ⟨ell, hN⟩
  rw [ordinary_stride_driver_constant _ u hN]
  change emptyRibbonPhysicalQ D hD x u = 0
  by_cases he : ell = u.val
  · have hu' : u = x := Fin.ext he.symm
    rw [hu']
    have h := (no_tail_row_absent_iff D hD x).mp hv.1
    rw [empty_ribbon_grid_diagonal D hD x cL cR, ite_eq_right h, neg_zero]
  · exact no_tail_normalized_cut D hD cR x u
      (by change ell < ell + 1; omega) (by omega)

end NativeFlags

section LiveResidues

open Polynomial

variable {L K : Type*} [Field L] [Field K] [CharZero L] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

omit [CharZero L] in
private theorem no_tail_live_native_tensor (g : (PowerSeries L)ˣ) (r v S : PowerSeries L)
    (hg : PowerSeries.trunc (w + 1) (g : PowerSeries L) = PowerSeries.trunc (w + 1) r)
    (hp : PowerSeries.trunc (w + 1) (((↑g⁻¹ : PowerSeries L) * r) * v) =
      PowerSeries.trunc (w + 1) S) :
    coframeTensor w ((↑g⁻¹ : PowerSeries L) * r) v = coframeTensor w 1 S := by
  have hu : PowerSeries.trunc (w + 1) ((↑g⁻¹ : PowerSeries L) * r) =
      PowerSeries.trunc (w + 1) 1 := by
    have ht := congrArg (fun p : L[X] =>
      PowerSeries.trunc (w + 1) ((↑g⁻¹ : PowerSeries L) * (p : PowerSeries L))) hg
    simpa only [PowerSeries.trunc_mul_trunc, Units.inv_mul] using ht.symm
  have hv : PowerSeries.trunc (w + 1) v = PowerSeries.trunc (w + 1) S := by
    rw [← PowerSeries.trunc_trunc_mul, hu, PowerSeries.trunc_trunc_mul, one_mul] at hp
    exact hp
  apply Matrix.ext
  intro i j
  have hi := congrArg (fun p : L[X] => p.coeff i.val) hu
  have hj := congrArg (fun p : L[X] => p.coeff j.rev.val) hv
  simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at hi
  simp only [PowerSeries.coeff_trunc, ite_eq_left j.rev.isLt] at hj
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, hi, hj]

/-- A genuinely observed live pole returns both cap factors and the complete
allocated normalized residue in each reading. A nonmatching side in the
one-live branch remains a zero observation, not a second pole. -/
theorem ordinary_no_tail_live_residue_return (e : L[X] →+* K) (he : Function.Injective e)
    (α : L) (F : Mat K) (H : Bool → Mat K) (g : Bool → (PowerSeries L)ˣ)
    (r : Bool → PowerSeries L) (S : PowerSeries L)
    (hpair : F = H false + H true)
    (hg : ∀ σ, PowerSeries.constantCoeff (g σ : PowerSeries L) = 1)
    (hr : ∀ σ, PowerSeries.constantCoeff (r σ) = 1)
    (hS : PowerSeries.constantCoeff S = 1)
    (hprod : PowerSeries.trunc (w + 1) ((g false : PowerSeries L) * (g true : PowerSeries L)) =
      PowerSeries.trunc (w + 1) (r false * r true))
    (hres : LiveCapResidueBranch e α F H g r S) :
    (∀ σ, PowerSeries.trunc (w + 1) (g σ : PowerSeries L) = PowerSeries.trunc (w + 1) (r σ)) ∧
      ∀ σ, HasClearedLiveMatrix e α (H σ) (-coframeTensor w 1 S) ∨
        HasClearedLiveMatrix e α (H σ) 0 := by
  have hG := live_gauges_of_original_pair e he α F H g r S hpair hg hr hS hprod hres
  refine ⟨hG, ?_⟩
  cases hres with
  | one σ v hF hH hZ hv =>
    have hp : F = H σ + H (!σ) := by
      cases σ
      · exact hpair
      · exact hpair.trans (add_comm _ _)
    have hz : HasClearedLiveMatrix e α (0 : Mat K) (0 : Mat L) :=
      hasClearedLiveMatrix_of_exact e α 0 (by ext i j; simp) (by ext i j; simp)
    have hpair' : H σ + H (!σ) = F + (0 : Mat K) := by rw [add_zero]; exact hp.symm
    have ht := paired_live_matrix_specialize e he α hH hZ hF hz hpair'
    simp only [add_zero] at ht
    rw [ht] at hH
    cases σ <;> intro τ <;> cases τ
    · exact Or.inl hH
    · exact Or.inr hZ
    · exact Or.inr hZ
    · exact Or.inl hH
  | two v₀ v₁ hF h₀ h₁ hv₀ hv₁ hp₀ hp₁ =>
    have ht₀ := no_tail_live_native_tensor (g false) (r false) v₀ S (hG false) hp₀
    have ht₁ := no_tail_live_native_tensor (g true) (r true) v₁ S (hG true) hp₁
    rw [ht₀] at h₀
    rw [ht₁] at h₁
    intro σ
    cases σ
    · exact Or.inl h₀
    · exact Or.inl h₁

end LiveResidues

section RegularCoefficient

open Polynomial

variable {L K : Type*} [Field L] [Field K] {d : ℕ}
local notation "Mat" => Matrix (Fin d) (Fin d)

private noncomputable def noTailAffine (A B : Mat L) : Mat (L[X]) :=
  Matrix.of fun i j => C (A i j) + (X : L[X]) * C (B i j)

private theorem no_tail_affine_constant (A B : Mat L) :
    (evalRingHom (0 : L)).mapMatrix (noTailAffine A B) = A := by
  apply Matrix.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, noTailAffine, Matrix.of_apply]
  change (C (A i j) + X * C (B i j)).eval 0 = A i j
  simp

private theorem no_tail_map_edge {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (T W A B : Mat R) :
    e.mapMatrix (pathEdge T W A B) =
      pathEdge (e.mapMatrix T) (e.mapMatrix W) (e.mapMatrix A) (e.mapMatrix B) := by
  simp only [pathEdge, map_add, map_sub, map_mul]

/-- Strip the full displayed pole at infinity *after* comparing the original
projected edges. The variable in the lift is the reciprocal of the true pole,
not `h₀` and not the alphabet of a shorter parent. The affine parts must be
supplied by the actual marked-window and moving-column decompositions. -/
theorem ordinary_no_tail_regular_edge_coefficient
    (e : L[X] →+* K) (he : Function.Injective e)
    (T : Mat L) (A B W A' B' W' Ap Bp Wp Ap' Bp' Wp' : Bool → Mat L)
    (hwhole :
      (let U := e.mapMatrix (noTailAffine T 0)
       let D (G Gp : Bool → Mat L) (σ : Bool) := e.mapMatrix (noTailAffine (G σ) (Gp σ))
       pathEdge U (D W Wp false) (D A Ap false) (D B Bp false) +
         pathEdge U (D W Wp true) (D A Ap true) (D B Bp true) =
       pathEdge U (D W' Wp' false) (D A' Ap' false) (D B' Bp' false) +
         pathEdge U (D W' Wp' true) (D A' Ap' true) (D B' Bp' true))) :
    pathEdge T (W false) (A false) (B false) + pathEdge T (W true) (A true) (B true) =
      pathEdge T (W' false) (A' false) (B' false) + pathEdge T (W' true) (A' true) (B' true) := by
  let U := noTailAffine T 0
  let D (G Gp : Bool → Mat L) (σ : Bool) := noTailAffine (G σ) (Gp σ)
  let P := pathEdge U (D W Wp false) (D A Ap false) (D B Bp false) +
    pathEdge U (D W Wp true) (D A Ap true) (D B Bp true)
  let Q := pathEdge U (D W' Wp' false) (D A' Ap' false) (D B' Bp' false) +
    pathEdge U (D W' Wp' true) (D A' Ap' true) (D B' Bp' true)
  have h : e.mapMatrix P = e.mapMatrix Q := by
    simpa only [P, Q, U, D, map_add, no_tail_map_edge] using hwhole
  have hh : P = Q := by
    apply Matrix.ext
    intro i j
    apply he
    exact congrArg (fun X : Mat K => X i j) h
  have hr := congrArg (evalRingHom (0 : L)).mapMatrix hh
  simpa only [P, Q, U, D, map_add, no_tail_map_edge, no_tail_affine_constant] using hr

end RegularCoefficient


end SkewRestorationBash
