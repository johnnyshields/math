/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceIncrements

/-!
# One family of cuts for the forward and the turned increments

The turned interior board is the reflected forward interior board with rows and columns exchanged.
A square cut of the forward board before \(L_2\) is therefore a square cut of the turned board
before \(w+1-L_2\).  The increments of the all-east mixed (c) source then have the offset
\(\max(L_1-1,\,w-L_2)\) for two square cuts \(L_1,L_2\) of the zero board: the length of the first
component and the length of the last component, read from the forward flags alone.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Reflection of the positions carries the prefix before \(w+1-L\) to the suffix from \(L\). -/
theorem card_filter_rev_lt {w : ℕ} (P : Fin (w + 1) → Prop) [DecidablePred P] (L : ℕ) :
    (Finset.univ.filter (fun x : Fin (w + 1) => x.val < w + 1 - L ∧ P (Fin.rev x))).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ P x)).card := by
  refine Finset.card_bij (fun x _ => Fin.rev x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have := Fin.val_rev x
    refine ⟨by omega, hx.2⟩
  · intro x _ y _ h
    exact Fin.rev_injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨Fin.rev y, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev]
    have := Fin.val_rev y
    exact ⟨by omega, hy.2⟩

/-- Equal totals and equal prefix counts give equal suffix counts. -/
theorem suffix_counts_of_prefix {w : ℕ} (R C : Fin (w + 1) → Prop) [DecidablePred R]
    [DecidablePred C] (L : ℕ)
    (htot : (Finset.univ.filter R).card = (Finset.univ.filter C).card)
    (hp : (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x)).card) :
    (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ R x)).card =
      (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ C x)).card := by
  have hR := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter R)
    (fun x : Fin (w + 1) => x.val < L)
  have hC := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter C)
    (fun x : Fin (w + 1) => x.val < L)
  have e1 : (Finset.univ.filter R).filter (fun x : Fin (w + 1) => x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ R x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have e2 : (Finset.univ.filter R).filter (fun x : Fin (w + 1) => ¬ x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ R x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact and_comm
  have e3 : (Finset.univ.filter C).filter (fun x : Fin (w + 1) => x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => x.val < L ∧ C x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  have e4 : (Finset.univ.filter C).filter (fun x : Fin (w + 1) => ¬ x.val < L) =
      Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ C x) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; exact and_comm
  rw [e1, e2] at hR
  rw [e3, e4] at hC
  omega

/-- **The turned cut from the forward cut.**  A cut of the forward interior zero board before
\(L_2\) is a cut of the turned interior board before \(w+1-L_2\): the turned words are the
reflected forward words with rows and columns exchanged. -/
theorem mixed_c_turned_split_of_forward {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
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
    have P := mixed_c_source_pin_words_eq hχ hW hc hI hph (j := M - 1) (j' := 1) (by omega)
      (by omega) (by omega) (by omega) hbitC (w - x.val) (by omega)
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
theorem mixed_c_source_window_increments_of_cuts {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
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
  have hsplit' := mixed_c_turned_split_of_forward hχ hW hc hI hph hF hNF hFTop hAE hL₂ hs₂
  set w := χ.ω.width with hw'
  have key := mixed_c_source_window_increments hχ hW hc hI hph hF hNF hFTop hAE hL₁
    (L' := w + 1 - L₂) (by omega) hs₁ hsplit'
  refine ⟨key.1, key.2.1, fun σ j t' hjt a b hab => key.2.2 σ j t' hjt a b ?_⟩
  have : max (L₁ - 1) (w + 1 - L₂ - 1) = max (L₁ - 1) (w - L₂) := by
    congr 1; omega
  rw [this]; exact hab

/-- **The interior flags at an all-east pin are the flags of the zero board of the mark.**  The
rows are \((R\setminus\{s\})\cup\{t\}\), the columns are \(C\). -/
theorem mixed_c_source_pin_flags {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit : ordinarySourceLiveBit χ.D j = false) {k : ℕ} (hk : k ≤ χ.ω.width) :
    (Xw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔
        ((k : ℤ) ≠ s ∧ ((k : ℤ) = t ∨ Xw χ.ω.W k = 1))) ∧
      (Yw F ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔ Yw χ.ω.W k = 1) := by
  have hD := hχ.1.1
  have hX : Xw χ.D (j : ℤ) = 0 := by
    have a := Xw_bit hD (by positivity : (0 : ℤ) ≤ j) (by exact_mod_cast hjM.le)
    unfold ordinarySourceLiveBit at hbit
    rcases a with a | a
    · exact a
    · simp [a] at hbit
  have hY : Yw χ.D (j : ℤ) = 0 := by rw [ribbon_Yw_eq_Xw hD hI hj hjM, hX]
  obtain ⟨h1, h2⟩ := mixed_c_source_pin_words hχ hW hc hph hjM.le hk
  rw [h2, h1, hX, hY]
  refine ⟨?_, Iff.rfl⟩
  by_cases hs : (k : ℤ) = s
  · rw [ite_eq_left hs]
    simp [hs]
  · by_cases ht : (k : ℤ) = t
    · rw [ite_eq_right hs, ite_eq_left ht]
      simp only [sub_zero, true_iff]
      exact ⟨hs, Or.inl ht⟩
    · rw [ite_eq_right hs, ite_eq_right ht]
      simp [hs, ht]

/-- **The source windows along the grid with two cuts of the mark.**  Writing the cuts as equal
prefix counts of the flags of the zero board \((R\setminus\{s\})\cup\{t\}, C\) of the mark
\(W\), the increments of the all-east mixed (c) source have the offset
\(\max(L_1-1,\,w-L_2)\). -/
theorem mixed_c_source_window_increments_of_mark_cuts {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    {L₁ L₂ : ℕ} (hL₁ : 0 < L₁) (hL₂ : L₂ ≤ χ.ω.width)
    (hm₁ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₁ ∧ ((x.val : ℤ) ≠ s ∧ ((x.val : ℤ) = t ∨ Xw χ.ω.W x.val = 1)))).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₁ ∧ Yw χ.ω.W x.val = 1)).card)
    (hm₂ : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ ((x.val : ℤ) ≠ s ∧ ((x.val : ℤ) = t ∨ Xw χ.ω.W x.val = 1)))).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L₂ ∧ Yw χ.ω.W x.val = 1)).card) :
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
  obtain ⟨hM, hw, hwp, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hfl : ∀ x : Fin (χ.ω.width + 1), _ :=
    fun x => mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) (k := x.val) (by omega)
  have conv : ∀ L : ℕ,
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ ((x.val : ℤ) ≠ s ∧ ((x.val : ℤ) = t ∨ Xw χ.ω.W x.val = 1)))).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw χ.ω.W x.val = 1)).card →
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    intro L h
    have e1 : Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) =
        Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
          x.val < L ∧ ((x.val : ℤ) ≠ s ∧ ((x.val : ℤ) = t ∨ Xw χ.ω.W x.val = 1))) := by
      apply Finset.filter_congr
      intro x _
      rw [(hfl x).1]
    have e2 : Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) =
        Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧ Yw χ.ω.W x.val = 1) := by
      apply Finset.filter_congr
      intro x _
      rw [(hfl x).2]
    rw [e1, e2]; exact h
  exact mixed_c_source_window_increments_of_cuts hχ hW hc hI hph hF hNF hFTop hAE hL₁ hL₂
    (conv L₁ hm₁) (conv L₂ hm₂)

end SkewRestorationBash
