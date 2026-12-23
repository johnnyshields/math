/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedTopCorners
import SkewRestorationBash.OrdinaryPinchConsumer
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists

/-!
# Read the mixed marked heads directly from the original window

Between its two true square cuts the marked-window charge is the original
height minus one. A zero charge is a true interior square cut. If none occurs,
construct the connected head from those same physical words.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewRibbonPeriod (indicator betaX betaY)

private theorem mixed_actual_head_height {n a w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (h : a + (w + 1) ≤ n + 1)
    (cut : HasPhysicalSquareCutBefore D.diagram a) {X Y : Finset ℤ}
    (hX : ∀ i ∈ X, 0 ≤ i) (hY : ∀ i ∈ Y, 0 ≤ i)
    (hWords : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = indicator X k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = indicator Y k) :
    ∀ k : ℕ, k ≤ w → hwd D.diagram ((a + k : ℕ) : ℤ) = 1 + SkewRibbonPeriod.height X Y k := by
  have hTop : span D.diagram = n + 1 := by
    exact_mod_cast (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hPrev : hwd D.diagram ((a : ℤ) - 1) = 1 := by
    have he := (physical_square_cut_after_iff_word_height hD
      (show a - 1 < span D.diagram by omega)).mp
      (by rwa [show a - 1 + 1 = a by omega])
    rwa [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one] at he
  have hEmpty : SkewRibbonPeriod.height X Y (-1) = 0 := by
    have hx : X.filter (· ≤ (-1 : ℤ)) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
      have := hX i hi
      omega
    have hy : Y.filter (· ≤ (-1 : ℤ)) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
      have := hY i hi
      omega
    simp [SkewRibbonPeriod.height, hx, hy]
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨hx, hy⟩ := hWords 0 hk
    have he := hwd_succ D.diagram (k := (a : ℤ) - 1) (by omega)
    have hb := SkewRibbonPeriod.height_step X Y 0
    rw [show (0 : ℤ) - 1 = -1 by decide, hEmpty] at hb
    simp only [Nat.add_zero, Nat.cast_zero] at hx hy ⊢
    rw [sub_add_cancel, hPrev, hx, hy] at he
    omega
  | succ k ih =>
    intro hk
    obtain ⟨hx, hy⟩ := hWords (k + 1) hk
    have he := hwd_succ D.diagram (k := ((a + k : ℕ) : ℤ)) (by positivity)
    have he' : ((a + (k + 1) : ℕ) : ℤ) = ((a + k : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [← he', ih (by omega), hx, hy] at he
    have hb := SkewRibbonPeriod.height_step X Y ((k + 1 : ℕ) : ℤ)
    rw [show (((k + 1 : ℕ)) : ℤ) - 1 = (k : ℤ) by omega] at hb
    omega

/-- The actual finite lists either give the literal spanning head or the
actual separating cut. No corner observation is needed as input. -/
theorem mixed_actual_native_head_of_flags {n a w : ℕ} (D : NoTailRead n)
    (hD : IsConnectedSkew D.diagram) (ha : 0 < a) (hw : 0 < w)
    (h : a + (w + 1) ≤ n + 1)
    (c₀ : HasPhysicalSquareCutBefore D.diagram a)
    (c₁ : HasPhysicalSquareCutBefore D.diagram (a + (w + 1)))
    {X Y : Finset ℤ} (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ (w : ℤ))
    (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ (w : ℤ))
    (hWords : ∀ k : ℕ, k ≤ w → Xw D.diagram ((a + k : ℕ) : ℤ) = indicator X k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = indicator Y k) :
    (∃ k : ℕ, k < w ∧ SkewRibbonPeriod.height X Y k = 0 ∧ MixedNativeHeadRead D a w none) ∨
    (∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧ betaX U = X ∧ betaY U = Y ∧
      MixedNativeHeadRead D a w (some U)) := by
  have hTop : span D.diagram = n + 1 := by
    exact_mod_cast (SkewRibbonPeriod.span_eq_xi_zero hD).trans D.top
  have hb : a + w < span D.diagram := by omega
  have hHeight := mixed_actual_head_height D hD ha h c₀
    (fun i hi => (hX i hi).1) (fun i hi => (hY i hi).1) hWords
  by_cases hCut : ∃ k : ℕ, k < w ∧ SkewRibbonPeriod.height X Y k = 0
  · obtain ⟨k, hk, hz⟩ := hCut
    have hc := (physical_square_cut_after_iff_word_height hD (show a + k < span D.diagram by omega)).mpr (by
      rw [hHeight k hk.le, hz, add_zero])
    exact Or.inl ⟨k, hk, hz, .split (by omega) (by omega) hc⟩
  right
  have hHigh (k : ℕ) (hk : k < w) : 2 ≤ hwd D.diagram ((a + k : ℕ) : ℤ) := by
    have hpos := hwd_pos hD (by positivity : (0 : ℤ) ≤ ((a + k : ℕ) : ℤ))
      (show ((a + k : ℕ) : ℤ) < span D.diagram by omega)
    have hne : SkewRibbonPeriod.height X Y k ≠ 0 := fun hz => hCut ⟨k, hk, hz⟩
    have he := hHeight k hk.le
    omega
  have hPrev : hwd D.diagram ((a : ℤ) - 1) = 1 := by
    have he := (physical_square_cut_after_iff_word_height hD
      (show a - 1 < span D.diagram by omega)).mp
      (by rwa [show a - 1 + 1 = a by omega])
    rwa [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one] at he
  have hFirst : hwd D.diagram (a : ℤ) = 2 ∧ Xw D.diagram a = 0 ∧ Yw D.diagram a = 1 := by
    have hh := hwd_succ D.diagram (k := (a : ℤ) - 1) (by omega)
    rw [sub_add_cancel, hPrev] at hh
    have hh' := hHigh 0 hw
    simp only [add_zero] at hh'
    have hx := Xw_bit hD (by positivity : (0 : ℤ) ≤ a) (by omega)
    have hy := Yw_bit hD (by positivity : (0 : ℤ) ≤ a) (by omega)
    omega
  let b := a + w
  have hEnd : hwd D.diagram (b : ℤ) = 1 :=
    (physical_square_cut_after_iff_word_height hD hb).mp (by simpa [b, Nat.add_assoc] using c₁)
  have hEndIdx : ((a + (w - 1) : ℕ) : ℤ) = (b : ℤ) - 1 := by dsimp [b]; omega
  have hLast : hwd D.diagram ((b : ℤ) - 1) = 2 ∧ Xw D.diagram b = 1 ∧ Yw D.diagram b = 0 := by
    have hh := hwd_succ D.diagram (k := (b : ℤ) - 1) (by dsimp [b]; omega)
    rw [sub_add_cancel, hEnd] at hh
    have he := hHigh (w - 1) (by omega)
    rw [hEndIdx] at he
    have hx := Xw_bit hD (by positivity : (0 : ℤ) ≤ b) (by dsimp [b]; omega)
    have hy := Yw_bit hD (by positivity : (0 : ℤ) ≤ b) (by dsimp [b]; omega)
    omega
  let A (j : ℕ) := Yw D.diagram ((a + j : ℕ) : ℤ)
  let B (j : ℕ) := Xw D.diagram ((a + j : ℕ) : ℤ)
  have hWord (j : ℕ) : heightWord A B j + 1 = hwd D.diagram ((a + j : ℕ) : ℤ) := by
    induction j with
    | zero => simp [heightWord, hFirst.1]
    | succ j ih =>
      have he : ((a + (j + 1) : ℕ) : ℤ) = ((a + j : ℕ) : ℤ) + 1 := by push_cast; ring
      have hs := hwd_succ D.diagram (k := ((a + j : ℕ) : ℤ)) (by positivity)
      rw [← he] at hs
      rw [heightWord_succ, hs]
      change heightWord A B j + (A (j + 1) - B (j + 1)) + 1 =
        hwd D.diagram ((a + j : ℕ) : ℤ) + (A (j + 1) - B (j + 1))
      omega
  have hdata : IsBitData w A B := by
    refine ⟨hw, ?_, fun j hj => ?_, ?_⟩
    · intro j _ hj
      exact ⟨Yw_bit hD (by positivity) (by omega), Xw_bit hD (by positivity) (by omega)⟩
    · have hh := hHigh j hj
      have he := hWord j
      omega
    · have hh := hWord (w - 1)
      rw [hEndIdx, hLast.1] at hh
      omega
  let U := fromBits w A B
  have hU : IsConnectedSkew U := isConnectedSkew_fromBits hdata
  have hUw : span U = w := span_fromBits hdata
  have hFull (k : ℕ) (hk : k ≤ w) : Xw D.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
      Yw D.diagram ((a + k : ℕ) : ℤ) = Yw U k := by
    by_cases hzero : k = 0
    · subst k
      simpa only [add_zero, Nat.cast_zero, Xw_zero, Yw_zero] using And.intro hFirst.2.1 hFirst.2.2
    by_cases he : k = w
    · subst k
      have hU_X : Xw U (w : ℤ) = 1 := by rw [← hUw]; exact Xw_span (span_pos hU)
      have hU_Y : Yw U (w : ℤ) = 0 := by rw [← hUw]; exact Yw_span (span_pos hU)
      exact ⟨hLast.2.1.trans hU_X.symm, hLast.2.2.trans hU_Y.symm⟩
    have hlt : k < w := lt_of_le_of_ne hk he
    have h1 : 1 ≤ k := by omega
    have hbound : (k : ℤ) < span U := by rw [hUw]; exact_mod_cast hlt
    have hx := bitB_fromBits hdata h1 hlt
    have hy := bitA_fromBits hdata h1 hlt
    rw [Xw_of_mem (P := U) (by omega) hbound, Yw_of_mem (P := U) (by omega) hbound]
    change B k = bitB U (minContent U + k) ∧ A k = bitA U (minContent U + k)
    exact ⟨hx.symm, hy.symm⟩
  have hLists (r : ℤ) (hr : 0 ≤ r) (hrw : r ≤ w) :
      (r ∈ betaX U ↔ r ∈ X) ∧ (r ∈ betaY U ↔ r ∈ Y) := by
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    have hk : k ≤ w := by exact_mod_cast hrw
    have hw' : (k : ℤ) ≤ span U := by rw [hUw]; exact_mod_cast hk
    obtain ⟨hx, hy⟩ := native_beta_words hU (by positivity) hw'
    obtain ⟨hUX, hUY⟩ := hFull k hk
    obtain ⟨hX', hY'⟩ := hWords k hk
    rw [← hUX, hX'] at hx
    rw [← hUY, hY'] at hy
    constructor
    · by_cases hi : (k : ℤ) ∈ X <;> simpa [indicator, hi] using hx
    · by_cases hi : (k : ℤ) ∈ Y <;> simpa [indicator, hi] using hy
  refine ⟨U, hU, hUw, ?_, ?_, .spanning hU hUw hFull⟩
  · ext r
    constructor
    · intro hr
      have hb := SkewRibbonPeriod.betaX_bounds hU hr
      exact ((hLists r (by omega) (by omega)).1).mp hr
    · intro hr
      exact ((hLists r (hX r hr).1 (hX r hr).2).1).mpr hr
  · ext r
    constructor
    · intro hr
      have hb := SkewRibbonPeriod.betaY_bounds hU hr
      exact ((hLists r (by omega) (by omega)).2).mp hr
    · intro hr
      exact ((hLists r (hY r hr).1 (hY r hr).2).2).mpr hr

/-- At the two reflected physical seats, the returned case-(d) flag inventory
determines distinct observed options.  Both source vertices are read on
`H`; the second is transferred to the actual opposite reader by the original
physical turn, not by independently matching an unordered pair. -/
theorem mixed_d_asymmetric_options_of_marked_return
    {H : Diagram} {n p w M v : ℕ} {X Y : Finset ℤ} {s t : ℤ} {live : ℤ → Bool}
    (hH : IsConnectedSkew H) (hH₀ : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hH₁ : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hSize : n + 1 = M * p + w) (hw : 0 < w) (hwp : w < p)
    (hv : 0 < v) (hvM : v < M)
    (cH : OrdinaryRibbonGridCuts H M p w) (cHr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (ht : 0 ≤ t) (hts : t < s) (hs : s ≤ (w : ℤ)) (hsFresh : s ∉ Y) (htMem : t ∈ Y)
    (hMark : MixedMarkedFlagProfile X Y w)
    (hMarks : MixedDMarkedReturn H p w M s t X Y live)
    (hAs : live (v : ℤ) ≠ live ((M - v : ℕ) : ℤ)) :
    ∃ α β : Option (markedCapLowerField w), α ≠ β ∧
      noTailConnection ⟨H, hH₀⟩ (v * p) w 0 = observedLiveCorner (noTailTopEval w) α ∧
      noTailConnection ⟨rotate H, hH₁⟩ (v * p) w 0 = observedLiveCorner (noTailTopEval w) β := by
  let D : NoTailRead n := ⟨H, hH₀⟩
  let Yj (j : ℕ) : Finset ℤ := if live (j : ℤ) then Y else insert s (Y.erase t)
  have hBound (j : ℕ) (hj : j < M) : j * p + (w + 1) ≤ n + 1 := by
    have he := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at he
    omega
  have hRows (j : ℕ) (hj : 0 < j) (hjM : j < M) :
      ∃ α : Option (markedCapLowerField w),
        noTailConnection D (j * p) w 0 = observedLiveCorner (noTailTopEval w) α ∧
        ((α = none ∧ live (j : ℤ) = false) ∨
          ∃ U : Diagram, ∃ u : markedCapLowerField w, IsConnectedSkew U ∧
            betaX U = X ∧ betaY U = Yj j ∧ α = some u ∧
            noTailTopEval w (Polynomial.X - Polynomial.C u) = noTailPanelMonic (cellProfile U).2) := by
    have hjp : 0 < j * p := Nat.mul_pos hj (by omega)
    have hLeft := cH.1 j hj hjM.le
    have hRight : HasPhysicalSquareCutBefore H (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cH.2 j hjM
    have hYj (k : ℤ) (hk : k ∈ Yj j) : 0 ≤ k ∧ k ≤ w := by
      by_cases hb : live (j : ℤ)
      · exact hMark.cols_on_band k (by simpa [Yj, hb] using hk)
      · have he : k ∈ insert s (Y.erase t) := by simpa [Yj, hb] using hk
        rcases Finset.mem_insert.mp he with rfl | he
        · exact ⟨by omega, hs⟩
        · exact hMark.cols_on_band _ (Finset.mem_of_mem_erase he)
    have hWords (k : ℕ) (hk : k ≤ w) :
        Xw H ((j * p + k : ℕ) : ℤ) = indicator X k ∧
        Yw H ((j * p + k : ℕ) : ℤ) = indicator (Yj j) k := by
      have hjz : (0 : ℤ) < j := by exact_mod_cast hj
      have hjMz : (j : ℤ) < M := by exact_mod_cast hjM
      have hkw : (k : ℤ) ≤ w := by exact_mod_cast hk
      simpa only [Nat.cast_add, Nat.cast_mul, Yj] using
        hMarks.internal (j : ℤ) hjz hjMz (k : ℤ) (by positivity) hkw
    rcases mixed_actual_native_head_of_flags D hH hjp hw (hBound j hjM) hLeft hRight
      hMark.rows_on_band hYj hWords with ⟨k, hk, hz, hRead⟩ | ⟨U, hU, hspan, hX, hY, hRead⟩
    · have hn : live (j : ℤ) = false := by
        cases hb : live (j : ℤ)
        · rfl
        · have hp := hMark.positive k (by positivity) (by exact_mod_cast hk)
          simp only [Yj, hb, ↓reduceIte] at hz
          omega
      exact ⟨none, mixed_native_head_corner_of_actual D hH hjp (hBound j hjM) hLeft hRight hRead,
        Or.inl ⟨rfl, hn⟩⟩
    · obtain ⟨α, hα, _, hmono⟩ := mixed_native_head_observed_option D hH hjp hw
        (hBound j hjM) hLeft hRight hRead
      obtain ⟨u, hu, hmon⟩ := hmono U rfl
      exact ⟨α, hα, Or.inr ⟨U, u, hU, hX, hY, hu, hmon⟩⟩
  let j := M - v
  have hj : 0 < j := by dsimp [j]; omega
  have hjM : j < M := by dsimp [j]; omega
  have hSum : j * p + v * p + w = n + 1 := by
    rw [← Nat.add_mul, show j + v = M by dsimp [j]; omega, ← hSize]
  obtain ⟨α, hα, hA⟩ := hRows v hv hvM
  obtain ⟨β, hβ, hB⟩ := hRows j hj hjM
  have hTurn := ordinary_actual_driver_turn hH hH₀ hH₁ (hBound j hjM) (hBound v hvM)
    (Nat.mul_pos hj (by omega)) (Nat.mul_pos hv (by omega)) hSum
    (cH.1 j hj hjM.le) (by simpa only [Nat.add_assoc] using cH.2 j hjM)
    (cHr.1 v hv hvM.le) (by simpa only [Nat.add_assoc] using cHr.2 v hvM)
  refine ⟨α, β, ?_, hα, hTurn.trans hβ⟩
  intro heq
  rcases hA with ⟨hAn, hAb⟩ | ⟨A, a, hAc, hAX, hAY, ha, hAm⟩
  · rcases hB with ⟨_, hBb⟩ | ⟨B, b, _, _, _, hb, _⟩
    · exact hAs (hAb.trans hBb.symm)
    · have he : (none : Option (markedCapLowerField w)) = some b := hAn.symm.trans (heq.trans hb)
      cases he
  · rcases hB with ⟨hBn, _⟩ | ⟨B, b, hBc, hBX, hBY, hb, hBm⟩
    · have he : (some a : Option (markedCapLowerField w)) = none := ha.symm.trans (heq.trans hBn)
      cases he
    · have hab : a = b := Option.some.inj (ha.symm.trans (heq.trans hb))
      subst b
      have hEq := ordinary_no_tail_same_monic_schur hAc hBc (hAm.symm.trans hBm)
      have hcard := card_eq_of_cellSchur_eq hAc hBc hEq
      cases hLiveA : live (v : ℤ) <;> cases hLiveB : live (j : ℤ)
      · exact hAs (hLiveA.trans hLiveB.symm)
      · simp only [Yj, hLiveA, Bool.false_eq_true, ite_false] at hAY
        simp only [Yj, hLiveB, ↓reduceIte] at hBY
        have hs' := mixed_d_spanning_zero_smaller hBc hAc hts (hBY.symm ▸ htMem)
          (hBY.symm ▸ hsFresh) (hAX.trans hBX.symm) (by rw [hBY]; exact hAY)
        exact (ne_of_lt hs') hcard
      · simp only [Yj, hLiveA, ↓reduceIte] at hAY
        simp only [Yj, hLiveB, Bool.false_eq_true, ite_false] at hBY
        have hs' := mixed_d_spanning_zero_smaller hAc hBc hts (hAY.symm ▸ htMem)
          (hAY.symm ▸ hsFresh) (hBX.trans hAX.symm) (by rw [hAY]; exact hBY)
        exact (ne_of_lt hs') hcard.symm
      · exact hAs (hLiveA.trans hLiveB.symm)

end SkewRestorationBash
