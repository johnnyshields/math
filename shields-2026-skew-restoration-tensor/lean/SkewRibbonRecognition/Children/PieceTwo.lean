-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/PieceTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/PieceTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/PieceTwo.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.AdjDiffProps
import SkewRibbonRecognition.Children.CutoffRegroup
import SkewRibbonRecognition.Cofaces.PieceGeneric
import SkewRibbonRecognition.Children.PrefixLowLetters

/-!
# The `q = 2` cutoff piece in the prefix form of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:second-cutoffs`: over a field `E`
of characteristic `0`, the piece `pieceG` of order `2 + τ` on the neutralized array
`adjDiff κ M G C` equals twice
`-∑_D C(a,D)[z^{D+a-2}]f + ∑_{b=2}^{a-1} J_b [z^{a-1-b}] r`, with `J_b = jPrefix`, whenever the
data are the coefficients of the series `f` (through `z^{M-2}`) and `r` and `J_1 = 0`.

* `pieceG_two_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Polynomial SkewRibbonRecognition.Comparison

variable {E : Type*} [Field E] [CharZero E]

theorem pieceG_two_eq (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (A : ℤ → ℤ → E) (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j))
    (hR1 : ∀ p, p + 2 ≤ M → R1 2 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (2 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix A M (fun l => PowerSeries.coeff l Hs) 1 = 0) :
    pieceG M a τ (fun j k => A j k)
      (fun b => jacobiForm (fun j k : ℕ => A j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b) R1 R2 (2 + τ)
    = 2 * (-(∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
      + ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r) := by
  classical
  unfold pieceG
  rw [if_pos (by omega)]
  have e2 : 2 + τ - τ = 2 := by omega
  simp only [e2]
  -- the first sum
  set F : ℤ → E := fun n => if (2 : ℤ) ≤ n then R1 2 (n - 2).toNat else 0 with hF
  have hfirst : (∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k * (((if k < a then 1 else 0) -
        (if M < j + a then 1 else 0)) * (-(if ((2 : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
          R1 2 (((j : ℤ) + a - k - (2 : ℕ)).toNat) else 0))))
      = -(2 * ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a)) := by
    rw [← cutoff_regroup A M a F hneg hAM hrow0 hcolM hanti, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF]
    have : ((2 : ℕ) : ℤ) = 2 := rfl
    rw [this]
    have e : (j : ℤ) + a - k - 2 = (j : ℤ) + a - k - 2 := rfl
    split_ifs <;> ring
  have hD : ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a) =
      ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
        (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hD : (M : ℤ) < D + a
    · rw [keyedPrefix_eq_zero_of_gt A M a D (by omega) hD]; simp
    · simp only [hF]
      by_cases h2 : (2 : ℤ) ≤ D + a
      · rw [if_pos h2, if_pos (by omega)]
        congr 1
        exact hR1 _ (by omega)
      · rw [if_neg h2, if_neg (by omega)]
  -- the second sum
  have hjac : ∀ b, 1 ≤ b → jacobiForm (fun j k : ℕ => A j k)
      (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b =
      2 * jPrefix A M (fun l => PowerSeries.coeff l Hs) b := fun b hb =>
    jacobiForm_eq_two_jPrefix A M b hb (fun l => PowerSeries.coeff l Hs) hneg hAM hrow0 hcolM hanti
  have hsecond : ∑ m ∈ range (a + 1), (if 2 + τ ≤ m then R2 (2 + τ) (m - (2 + τ)) else 0) *
        jacobiForm (fun j k : ℕ => A j k)
          (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M (a - m + 1 + τ)
      = 2 * ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r := by
    set S := (range (a + 1)).filter (fun m => 2 + τ ≤ m) with hS
    have h1 : ∑ m ∈ range (a + 1), (if 2 + τ ≤ m then R2 (2 + τ) (m - (2 + τ)) else 0) *
        jacobiForm (fun j k : ℕ => A j k)
          (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M (a - m + 1 + τ)
        = ∑ m ∈ S, (PowerSeries.coeff (m - (2 + τ)) r) *
            (2 * jPrefix A M (fun l => PowerSeries.coeff l Hs) (a - m + 1 + τ)) := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      by_cases h : 2 + τ ≤ m
      · rw [if_pos h, if_pos h, hR2 _ (by omega), hjac _ (by omega)]
      · rw [if_neg h, if_neg h, zero_mul]
    have h2 : ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
        PowerSeries.coeff (a - 1 - b) r =
        ∑ b ∈ Icc (1 + τ) (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
        PowerSeries.coeff (a - 1 - b) r := by
      refine Finset.sum_subset ?_ ?_
      · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro b hb hb'
        simp only [Finset.mem_Icc] at hb hb'
        have : b = 1 := by omega
        subst this
        rw [hJ1, zero_mul]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_nbij' (fun m => a - m + 1 + τ) (fun b => a + 1 + τ - b) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
      omega
    · intro b hb
      simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hb ⊢
      omega
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      omega
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hm
      have e1 : m - (2 + τ) = a - 1 - (a - m + 1 + τ) := by omega
      rw [e1]; ring
  rw [hfirst, hD, hsecond]
  ring

/-- A vanishing `q = 2 + τ` piece is the prefix-form identity. -/
theorem prefix_of_piece_zero (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (A : ℤ → ℤ → E) (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j))
    (hR1 : ∀ p, p + 2 ≤ M → R1 2 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (2 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix A M (fun l => PowerSeries.coeff l Hs) 1 = 0) (arr : ℕ → ℕ → E) (jac : ℕ → E)
    (harr : arr = fun j k : ℕ => A j k)
    (hjac : jac = fun b => jacobiForm (fun j k : ℕ => A j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b)
    (h0 : pieceG M a τ arr jac R1 R2 (2 + τ) = 0) :
    -(∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
      + ∑ b ∈ Icc 2 (a - 1), jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r = 0 := by
  subst harr hjac
  rw [pieceG_two_eq M a τ hτ ha haM A Hs f r R1 R2 hneg hAM hrow0 hcolM hanti hR1 hR2 hJ1] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

/-- The same for the neutralized array `adjDiff κ M g c`. -/
theorem prefix_of_piece_zero_adjDiff (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (κ : E) (g c : ℕ → E) (hg : g M = 0) (hc : c M = 0)
    (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hR1 : ∀ p, p + 2 ≤ M → R1 2 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (2 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix (adjDiff κ M g c) M (fun l => PowerSeries.coeff l Hs) 1 = 0)
    (arr : ℕ → ℕ → E) (jac : ℕ → E)
    (harr : arr = fun j k : ℕ => adjDiff κ M g c j k)
    (hjac : jac = fun b => jacobiForm (fun j k : ℕ => adjDiff κ M g c j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b)
    (h0 : pieceG M a τ arr jac R1 R2 (2 + τ) = 0) :
    -(∑ D ∈ boxDist (M : ℤ), keyedPrefix (adjDiff κ M g c) (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 2 then PowerSeries.coeff (D + a - 2).toNat f else 0))
      + ∑ b ∈ Icc 2 (a - 1), jPrefix (adjDiff κ M g c) M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - 1 - b) r = 0 :=
  prefix_of_piece_zero M a τ hτ ha haM (adjDiff κ M g c) Hs f r R1 R2
    (fun j k h1 => adjDiff_neg κ M g c j k h1) (fun j k h1 => adjDiff_big κ M g c j k h1)
    (fun k => adjDiff_row0 κ M g c hg hc k) (fun j => adjDiff_colM κ M g c hg hc j)
    (fun j k h1 h2 h3 h4 => adjDiff_anti κ M g c j k h1 h2 h3 h4) hR1 hR2 hJ1 arr jac harr hjac h0

end SkewRibbonRecognition
