/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinChildCuts.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinFirstChild
import SkewRestorationClock.Strip.Band

/-!
# The cuts of the board of an occurrence

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "The cuts before `p` from each end hold in the parent and in the proper parts of
the children."

* `heightB_pred_of_bal`: `Bal (profRows P) (profCols P) t` is `H_P(t - 1) = 1`.
* `childBoard_isCut_of_height`: the board `LY` of an occurrence has the cut at `d` when the diagram of
  the occurrence has height one at `d - 1`.
* `Setting.child_isCut_p`: `IsCut LY p`, from `ParentCuts`: the words of the occurrence agree with
  those of the mate on `[0, p - 1]` (`uAgreeBelow_cell`), so `H_cell(p - 1) = H_mate(p - 1) = 1`.
* `Setting.child_isCut_wp1`: `IsCut LY (w + 1)` from `H_mate(w) = 1` (the cut of the mate at `w + 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Domino SkewRestorationClock.Strip Finset PowerSeries

open scoped Classical

variable {n n' : ℕ}

theorem card_below_eq_sum (S : Finset ℕ) (t : ℕ) :
    (below S t).card = ∑ i ∈ range t, if i ∈ S then 1 else 0 := by
  rw [show below S t = (range t).filter (· ∈ S) by
    ext x; simp [below, and_comm]]
  rw [Finset.card_filter]

/-- **`Bal` at `t` is height one at `t - 1`.** -/
theorem heightB_pred_of_bal (P : Profile n) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ Prof.span P)
    (hb : Bal (profRows P) (profCols P) t) : heightB P.cells (t - 1) = 1 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold heightB wordHeight
  rw [Finset.sum_range_succ']
  have hrows : (0 : ℕ) ∉ profRows P := fun h => by
    obtain ⟨j, hj⟩ := (mem_profRows_iff P 0).1 h
    exact not_rowAt_zero P ⟨j, hj⟩
  have hcols : (0 : ℕ) ∉ profCols P := fun h => by
    obtain ⟨j, hj⟩ := (mem_profCols_iff P 0).1 h
    exact not_colAt_zero P ⟨j, hj⟩
  have hb' := hb
  unfold Bal at hb'
  rw [card_below_eq_sum, card_below_eq_sum, Finset.sum_range_succ', Finset.sum_range_succ',
    if_neg hrows, if_neg hcols] at hb'
  have hY : ∀ i, i < t' → wordY P.cells (i + 1) = if (i + 1) ∈ profCols P then 1 else 0 := by
    intro i hi
    rw [wordY_cells_of_colAt P (by omega)]
    exact if_congr (mem_profCols_iff P _).symm rfl rfl
  have hX : ∀ i, i < t' → wordX P.cells (i + 1) = if (i + 1) ∈ profRows P then 1 else 0 := by
    intro i hi
    rw [wordX_cells_of_rowAt P (by omega) (by omega)]
    exact if_congr (mem_profRows_iff P _).symm rfl rfl
  rw [wordY_zero, wordX_zero]
  have : ∑ i ∈ range t', (wordY P.cells (i + 1) - wordX P.cells (i + 1)) = 0 := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [hY i (Finset.mem_range.1 hi), hX i (Finset.mem_range.1 hi)]]
    rw [Finset.sum_sub_distrib]
    have e1 : (∑ i ∈ range t', (if (i + 1) ∈ profCols P then (1 : ℤ) else 0)) =
        ((∑ i ∈ range t', if (i + 1) ∈ profCols P then 1 else 0 : ℕ) : ℤ) := by
      push_cast; rfl
    have e2 : (∑ i ∈ range t', (if (i + 1) ∈ profRows P then (1 : ℤ) else 0)) =
        ((∑ i ∈ range t', if (i + 1) ∈ profRows P then 1 else 0 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [e1, e2]
    have : (∑ i ∈ range t', if (i + 1) ∈ profRows P then 1 else 0 : ℕ) =
        ∑ i ∈ range t', if (i + 1) ∈ profCols P then 1 else 0 := by
      simpa using hb'
    rw [this]; ring
  rw [this]; ring

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The board of an occurrence has the cut at `d` when the occurrence has height one at
`d - 1`.** -/
theorem childBoard_isCut_of_height {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ}
    (hk : k < O.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (h : IsChildBoard O.mate k LY CY IY) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ s) (hh : heightB (compProfile (O.flags.comp k hk)).cells (d - 1) = 1) :
    IsCut LY d := by
  have hs := O.e_eq k hk
  have hsp := span_compProfile (O.flags.comp k hk)
  have hcut : IsCut (Prof.properPaddedInverse (compProfile (O.flags.comp k hk))) d :=
    isCut_properPadded_generic _ hd1 (by omega) hh
  have hLY := childBoard_eq_winInv O hk h
  have hw := winInv_eq_proper (O.flags.comp k hk)
    (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1))
    (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1))
    (O.flags.window_Qr_iff hk) (O.flags.window_Qc_iff hk)
  have key : ∀ (m : ℕ) (hm : Prof.span (compProfile (O.flags.comp k hk)) = m),
      IsCut (winInv m (O.a (k + 1))
        (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1))
        (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1))) d ↔
      IsCut (Prof.properPaddedInverse (compProfile (O.flags.comp k hk))) d := by
    intro m hm
    subst hm
    rw [hw]
  rw [← hLY]
  exact (key s (by omega)).2 hcut

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The cut of the board of an occurrence at `p`**, from `ParentCuts`. -/
theorem child_isCut_p (hI : S.InputsC) {k : ℕ} (hk : k < S.O₂.r) (hps : p ≤ s)
    (hpP : p ≤ Prof.span P₂) (hpc : S.ParentCuts)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard S.O₂.mate k LY CY IY) : IsCut LY p := by
  have hp0 := S.hp
  have hsp : Prof.span (compProfile (S.O₂.flags.comp k hk)) = s := by
    rw [span_compProfile]
    have := S.O₂.e_eq k hk
    omega
  have hE : EndSelAgree (compProfile (S.O₂.flags.comp k hk)) P₂ (p - 1) :=
    endSelAgree_of_uAgree (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (S.uAgreeBelow_cell hI hk)
  have h1 : heightB P₂.cells (p - 1) = 1 := heightB_pred_of_bal P₂ hp0 hpP hpc.2.2.1
  refine childBoard_isCut_of_height S.O₂ hk hY hp0 hps ?_
  rw [heightB_first_eq (B' := P₂.cells) (fun k' hk' => hE.words_first (by omega) (by omega) hk'), h1]

/-- **The cut of the board of an occurrence at `w + 1`**, from the cut of the mate at `w + 1`
(`H_mate(w) = 1`). -/
theorem child_isCut_wp1 (hI : S.InputsC) {k : ℕ} (hk : k < S.O₂.r) (hwp : w < p) (hps : p ≤ s)
    (hpP : p ≤ Prof.span P₂) (hH : heightB P₂.cells w = 1)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsChildBoard S.O₂.mate k LY CY IY) : IsCut LY (w + 1) := by
  have hp0 := S.hp
  have hsp : Prof.span (compProfile (S.O₂.flags.comp k hk)) = s := by
    rw [span_compProfile]
    have := S.O₂.e_eq k hk
    omega
  have hE : EndSelAgree (compProfile (S.O₂.flags.comp k hk)) P₂ (p - 1) :=
    endSelAgree_of_uAgree (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (S.uAgreeBelow_cell hI hk)
  refine childBoard_isCut_of_height S.O₂ hk hY (by omega) (by omega) ?_
  rw [Nat.add_sub_cancel,
    heightB_first_eq (B' := P₂.cells) (fun k' hk' => hE.words_first (by omega) (by omega)
      (by omega : k' ≤ p - 1)), hH]

end Setting

end SkewRestorationClock.Windows
