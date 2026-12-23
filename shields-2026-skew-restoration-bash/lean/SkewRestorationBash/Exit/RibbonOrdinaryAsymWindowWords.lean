/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymFlagWords
import SkewRestorationBash.Exit.RibbonOrdinaryAsymBetaRealize

/-!
# The window words are the words of the realized head

If the window board of `D` at `t` has the flag lists `r`, `c` (row and column positions relative
to `t`), and `U` is the beta board of those flags, then at every position `c' ≤ w` the closed
words of `D` at `t + c'` are the closed words of the realization of `U` at `c'`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)

private theorem bit_eq_of_iff {x y : ℤ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : x = 1 ↔ y = 1) : x = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

/-- The closed words of a window of `D` are those of the realized head of its flag board. -/
theorem window_words_eq_realized {n m w : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (D : Diagram) (hD : IsConnectedSkew D) (hN : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t + (w + 1) ≤ n + 1)
    (U : BetaDiagram (m + 1)) (hU : U.Connected) (σ : Fin (m + 1) ≃ s)
    (r c : s ↪ Fin (w + 1)) (bot : s) (hσb : σ 0 = bot) (hbot : c bot = 0)
    (htop : r (σ (Fin.last m)) = Fin.last w)
    (hUr : ∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ))
    (hUc : ∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ))
    (hrows : ∀ x : Fin (w + 1), x ∈ Set.range r ↔
      (⟨t + x.val, by omega⟩ : Fin (n + 1)) ∈ Set.range (wholeProperRows (cellProfile D).2 hN))
    (hcols : ∀ x : Fin (w + 1), x ∈ Set.range c ↔
      (⟨t + x.val, by omega⟩ : Fin (n + 1)) ∈ Set.range (wholeProperCols (cellProfile D).2 hN)) :
    ∀ k : ℕ, k ≤ w →
      Xw D ((t + k : ℕ) : ℤ) = Xw (betaRealize U hU) (k : ℤ) ∧
      Yw D ((t + k : ℕ) : ℤ) = Yw (betaRealize U hU) (k : ℤ) := by
  intro k hk
  have hV := betaRealize_connected U hU
  have hlast : U.col (Fin.last m) = 0 := by
    rw [hUc]
    have : (Fin.rev (Fin.last m) : Fin (m + 1)) = 0 := by simp
    rw [this, hσb, hbot]; rfl
  have hspanU : SkewCoframeRigidity.Coframe.span U = w := by
    unfold SkewCoframeRigidity.Coframe.span SkewCofactorIndependence.BetaDiagram.largestLabel
    rw [hUr, hlast]
    have : (Fin.rev (0 : Fin (m + 1)) : Fin (m + 1)) = Fin.last m := by simp
    rw [this, htop]
    simp
  have hspanV : SkewGluing.span (betaRealize U hU) = w := by
    rw [betaRealize_span, hspanU]
  have hspanD : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hN
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have hkV : (k : ℤ) ≤ (span (betaRealize U hU) : ℤ) := by rw [hspanV]; exact_mod_cast hk
  have nV := native_beta_words hV hk0 hkV
  have hkD0 : (0 : ℤ) ≤ ((t + k : ℕ) : ℤ) := by positivity
  have hkD : ((t + k : ℕ) : ℤ) ≤ (span D : ℤ) := by rw [hspanD]; exact_mod_cast (by omega)
  have nD := native_beta_words hD hkD0 hkD
  have xD := Xw_bit hD hkD0 hkD
  have xV := Xw_bit hV hk0 hkV
  have yD := Yw_bit hD hkD0 hkD
  have yV := Yw_bit hV hk0 hkV
  refine ⟨bit_eq_of_iff xD xV ?_, bit_eq_of_iff yD yV ?_⟩
  · have e1 := proper_row_mem_iff_Xw D hD hN (p := t + k) (by omega) (by omega) (by omega)
    have e2 := hrows ⟨k, by omega⟩
    rw [← e1, ← nV.1, betaRealize_mem_betaX]
    refine Iff.trans e2.symm ?_
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨Fin.rev (σ.symm a), ?_⟩
      rw [hUr, hlast]
      simp only [Fin.rev_rev, Equiv.apply_symm_apply, sub_zero]
      exact_mod_cast congrArg Fin.val ha
    · rintro ⟨i, hi⟩
      rw [hUr, hlast] at hi
      simp only [sub_zero] at hi
      exact ⟨σ (Fin.rev i), Fin.ext (by exact_mod_cast hi)⟩
  · have e1 := proper_col_mem_iff_Yw D hD hN (p := t + k) (by omega) (by omega) (by omega)
    have e2 := hcols ⟨k, by omega⟩
    rw [← e1, ← nV.2, betaRealize_mem_betaY]
    refine Iff.trans e2.symm ?_
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨Fin.rev (σ.symm a), ?_⟩
      rw [hUc, hlast]
      simp only [Fin.rev_rev, Equiv.apply_symm_apply, sub_zero]
      exact_mod_cast congrArg Fin.val ha
    · rintro ⟨i, hi⟩
      rw [hUc, hlast] at hi
      simp only [sub_zero] at hi
      exact ⟨σ (Fin.rev i), Fin.ext (by exact_mod_cast hi)⟩

end SkewRestorationBash
