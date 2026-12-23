/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitIncrements
import SkewRestorationBash.Exit.MixedSourceCuts

/-!
# The split source windows from two forward cuts

A cut of the forward interior zero board before `L₂` is a cut of the turned interior board before
`w + 1 - L₂` (the turned words are the reflected forward words with rows and columns exchanged), so
the source windows of a two-tail zero-pin source are controlled by two forward cuts: the end of the
first component and the start of the last.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The turned cut from the forward cut.**  A cut of the forward interior zero board before
\(L_2\) is a cut of the turned interior board before \(w+1-L_2\): the turned words are the
reflected forward words with rows and columns exchanged. -/
theorem tts_split_turned_split_of_forward {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L₂ : ℕ} (hL₂ : L₂ ≤ χ.ω.width)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - L₂ ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - L₂ ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  set F₀ := χ.ω.compose χ.D with hF₀
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, -, -⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFs : span F₀ = M * p + w := hFspan
  -- the total flag counts of the interior board at pin one
  obtain ⟨-, B, hB, -⟩ := tts_read_band_board hF hFTop hN hwp cF (j := 1) (by omega) (by omega)
  have htot : (Finset.univ.filter (fun x : Fin (w + 1) =>
        Xw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => Yw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1)).card := by
    have e1 : B.rows = Finset.univ.filter (fun x : Fin (w + 1) =>
        Xw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).1]
    have e2 : B.cols = Finset.univ.filter (fun x : Fin (w + 1) =>
        Yw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).2]
    rw [← e1, ← e2]; exact B.card_rows_eq_card_cols
  have hsuf := suffix_counts_of_prefix (fun x : Fin (w + 1) => Xw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1)
    (fun x : Fin (w + 1) => Yw F₀ ((1 * p + x.val : ℕ) : ℤ) = 1) L₂ htot hs₂
  -- the turned words at pin one are the reflected forward words at pin one
  have hbitC : ordinarySourceLiveBit χ.D ((M - 1 : ℕ) : ℤ) = ordinarySourceLiveBit χ.D ((1 : ℕ) : ℤ) := by
    rw [hAE (M - 1) (by omega) (by omega), hAE 1 (by omega) (by omega)]
  have hTw : ∀ x : Fin (w + 1),
      Xw (rotate F₀) ((1 * p + x.val : ℕ) : ℤ) = Yw F₀ ((1 * p + (Fin.rev x).val : ℕ) : ℤ) ∧
      Yw (rotate F₀) ((1 * p + x.val : ℕ) : ℤ) = Xw F₀ ((1 * p + (Fin.rev x).val : ℕ) : ℤ) := by
    intro x
    have T := mixed_c_source_turned_words hF hFs (j := 1) (by omega) (k := x.val) (by omega)
    have P1 := (tts_split_source_words hχ hW hHH hI hph (j := M - 1) (by omega) (by omega)
      (hAE (M - 1) (by omega) (by omega))).1 (w - x.val) (by omega)
    have P2 := (tts_split_source_words hχ hW hHH hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega))).1 (w - x.val) (by omega)
    have P : Xw F₀ ((((M - 1) * p + (w - x.val) : ℕ)) : ℤ) = Xw F₀ ((1 * p + (w - x.val) : ℕ) : ℤ) ∧
        Yw F₀ ((((M - 1) * p + (w - x.val) : ℕ)) : ℤ) = Yw F₀ ((1 * p + (w - x.val) : ℕ) : ℤ) :=
      ⟨P1.1.trans P2.1.symm, P1.2.trans P2.2.symm⟩
    have hr : (Fin.rev x).val = w - x.val := by have := Fin.val_rev x; omega
    rw [hr, T.1, T.2]
    exact ⟨P.2, P.1⟩
  have e1 : (Finset.univ.filter (fun x : Fin (w + 1) =>
      x.val < w + 1 - L₂ ∧ Xw (rotate F₀) ((1 * p + x.val : ℕ) : ℤ) = 1)) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < w + 1 - L₂ ∧
        (fun y : Fin (w + 1) => Yw F₀ ((1 * p + y.val : ℕ) : ℤ) = 1) (Fin.rev x)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hTw x).1]
  have e2 : (Finset.univ.filter (fun x : Fin (w + 1) =>
      x.val < w + 1 - L₂ ∧ Yw (rotate F₀) ((1 * p + x.val : ℕ) : ℤ) = 1)) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < w + 1 - L₂ ∧
        (fun y : Fin (w + 1) => Xw F₀ ((1 * p + y.val : ℕ) : ℤ) = 1) (Fin.rev x)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hTw x).2]
  rw [e1, e2, card_filter_rev_lt (fun y : Fin (w + 1) => Yw F₀ ((1 * p + y.val : ℕ) : ℤ) = 1) L₂,
    card_filter_rev_lt (fun y : Fin (w + 1) => Xw F₀ ((1 * p + y.val : ℕ) : ℤ) = 1) L₂]
  exact hsuf.symm

/-- **The source windows along the grid with two forward cuts.**  If the zero board of the
interior windows of the all-east mixed (c) source has equal flag counts before \(L_1\) and before
\(L_2\), then the forward windows at the interior pins agree and the forward and turned padded
windows between any two sites have no entry \((a,b)\) with \(a+\max(L_1-1,\,w-L_2)<b\). -/
theorem tts_split_source_window_increments_of_cuts {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : L₂ ≤ χ.ω.width)
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₁ ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₁ ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1), a.val + max (L₁ - 1) (χ.ω.width - L₂) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  classical
  have hsplit' := tts_split_turned_split_of_forward hχ hW hHH hI hph ht hF hNF hFTop hAE hL₂ hs₂
  set w := χ.ω.width with hw'
  have key := tts_split_source_window_increments hχ hW hHH hI hph ht hF hNF hFTop hAE hL₁
    (L' := w + 1 - L₂) (by omega) hs₁ hsplit'
  refine ⟨key.1, key.2.1, fun σ j t' hjt a b hab => key.2.2 σ j t' hjt a b ?_⟩
  have : max (L₁ - 1) (w + 1 - L₂ - 1) = max (L₁ - 1) (w - L₂) := by
    congr 1; omega
  rw [this]; exact hab

/-- **The split source windows from the two reader starts.**  If the forward interior zero board
is square before `w + 1 - c_t` and the turned one before `w + 1 - c_f`, the interior forward windows agree and the windows
of either reading between two sites differ by a matrix with no entry `(a, b)` with
`a + max (w - c_f) (w - c_t) < b`. -/
theorem tts_split_source_window_increments_of_caps {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {cf ct : Fin (χ.ω.width + 1)}
    (hs₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - ct.val ∧
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card)
    (hs₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < χ.ω.width + 1 - cf.val ∧
          Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      (∀ j, 0 < j → j < span χ.D →
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (j * χ.ω.period.toNat) χ.ω.width =
          padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
            (1 * χ.ω.period.toNat) χ.ω.width) ∧
      ∀ (σ : Bool) (j t' : ℕ), j + t' ≤ span χ.D →
        ∀ a b : Fin (χ.ω.width + 1),
          a.val + max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
          (padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              ((j + t') * χ.ω.period.toNat) χ.ω.width -
            padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ)
              (j * χ.ω.period.toNat) χ.ω.width) a b = 0 := by
  have hct1 := ct.isLt
  have hcf1 := cf.isLt
  obtain ⟨hA, hB, hC⟩ := tts_split_source_window_increments hχ hW hHH hI hph ht0 hF hNF hFTop hAE
    (L := χ.ω.width + 1 - ct.val) (L' := χ.ω.width + 1 - cf.val) (by omega) (by omega) hs₁ hs₂
  refine ⟨hA, hB, fun σ j t' hjt a b hab => hC σ j t' hjt a b ?_⟩
  have : max (χ.ω.width + 1 - ct.val - 1) (χ.ω.width + 1 - cf.val - 1) =
      max (χ.ω.width - cf.val) (χ.ω.width - ct.val) := by
    rw [max_comm]; congr 1 <;> omega
  rw [this]; exact hab

end SkewRestorationBash
