/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndLoss.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndAssemble
import SkewRestorationClock.Ribbon.HeadStarts
import SkewRestorationClock.Ribbon.TerminalCopy

/-!
# The loss path from the reflection of the two readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`): "Reflection reverses the edge as well as the
positions, so the last-edge change at `l < c` is `-z^-_{c-l} = z^+_{c-l}` by opposition off the first
row.  At `c` the change is `-z^-_0`."

`unique_end_loss_refl`: indicators `nP i l`, `nM i l` of the two readings on the heads `0 ≤ i ≤ M`.
With `eq:sign-path` on the first and the interior edges of the plus reading, the reflection
`nM i l = nP (M - i) (c - l)` of the heads (`l ≤ c`, `c = w - d`), the opposition of the changes of the
two readings off the first coordinate and the complementary indicators at `0`, the last edge satisfies
`eq:sign-path` too, and with the terminal copy and the total drop every indicator of the plus reading
is constant along every edge except at `c` on the last edge.

`unique_end_loss_starts` states the same for the start sets of a board: `nInd i l` is the indicator of
`i p + l ∈ startsColor e s`, the terminal copy and the total drop are `TerminalCopy`, `TotalDrop`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

theorem unique_end_loss_refl (w c M : ℕ) (hM : 2 ≤ M) (hc : c < w + 1) (nP nM : ℕ → ℕ → ℤ)
    (hindP : ∀ i l, nP i l = 0 ∨ nP i l = 1) (hfit : ∀ i, i ≤ M → ∀ l, c < l → l ≤ w → nP i l = 0)
    (hfirst : SignPath (range (w + 1)) (fun l => nP 1 l - nP 0 l) (2 * nP 1 0 - 1))
    (hz0 : (nP 1 0 - nP 0 0) ^ 2 = (2 * nP 1 0 - 1) * (nP 1 0 - nP 0 0))
    (hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath (range (w + 1)) (fun l => nP (i + 1) l - nP i l) (2 * nP 1 0 - 1))
    (hrefl : ∀ i, i ≤ M → ∀ l, l ≤ c → nM i l = nP (M - i) (c - l))
    (hopp : ∀ k, 1 ≤ k → k ≤ w → nM 1 k - nM 0 k = -(nP 1 k - nP 0 k))
    (hcomp : nM 1 0 = 1 - nP 1 0)
    (hn00 : nP 0 0 = 0) (hterm : nP 0 c = 1 ∧ nP M c = 0)
    (hret : (∀ i, 1 ≤ i → i < M → nP i 0 = 0) → ∀ i, 1 ≤ i → i < M → nP i c = 1)
    (htot : ∑ l ∈ range (w + 1), nP M l + 1 = ∑ l ∈ range (w + 1), nP 0 l) :
    ∀ i < M, ∀ l ∈ range (w + 1), ¬ (i = M - 1 ∧ l = c) → nP (i + 1) l = nP i l := by
  have hsub : range (c + 1) ⊆ range (w + 1) := Finset.range_subset_range.mpr (by omega)
  have hz : SignPath (range (c + 1)) (fun l => nP 1 l - nP 0 l) (2 * nP 1 0 - 1) := by
    unfold SignPath at *
    beta_reduce at hfirst ⊢
    have hzero : ∀ l ∈ range (w + 1), l ∉ range (c + 1) → nP 1 l - nP 0 l = 0 := fun l hlw hl => by
      have := hfit 1 (by omega) l (by simp at hl; omega) (by simp at hlw; omega)
      have := hfit 0 (by omega) l (by simp at hl; omega) (by simp at hlw; omega)
      omega
    rw [← Finset.sum_subset hsub (fun l hl hn => by rw [hzero l hl hn]; norm_num),
      ← Finset.sum_subset hsub (fun l hl hn => by rw [hzero l hl hn])] at hfirst
    exact hfirst
  have hlast := last_edge_sign_path c w hc (fun l => nP 1 l - nP 0 l)
    (fun l => nP M l - nP (M - 1) l) (2 * nP 1 0 - 1) (nP 1 0) (hindP 1 0) rfl hz hz0
    (by
      intro l hl
      have e0 := hrefl 0 (by omega) (c - l) (by omega)
      have e1 := hrefl 1 (by omega) (c - l) (by omega)
      have h1 : c - (c - l) = l := by omega
      rw [h1] at e0 e1
      have := hopp (c - l) (by omega) (by omega)
      simp only [Nat.sub_zero] at e0
      show nP M l - nP (M - 1) l = nP 1 (c - l) - nP 0 (c - l)
      omega)
    (by
      have e0 := hrefl 0 (by omega) 0 (by omega)
      have e1 := hrefl 1 (by omega) 0 (by omega)
      simp only [Nat.sub_zero] at e0 e1
      have h2 := hterm.2
      show nP M c - nP (M - 1) c = nP 1 0 - 1
      omega)
    (fun l hl hlw => by
      have := hfit M le_rfl l hl hlw
      have := hfit (M - 1) (by omega) l hl hlw
      show nP M l - nP (M - 1) l = 0
      omega)
  exact unique_end_loss (range (w + 1)) nP M hM (Finset.mem_range.mpr (Nat.succ_pos w))
    (Finset.mem_range.mpr hc) (fun i l => hindP i l) hfirst hint hlast
    hn00 (by omega) hret htot

open Classical in
/-- The indicator that `i p + l` is a start. -/
noncomputable def startInd (SC : Finset ℕ) (p i l : ℕ) : ℤ := if i * p + l ∈ SC then 1 else 0

theorem startInd_zero_or_one (SC : Finset ℕ) (p i l : ℕ) :
    startInd SC p i l = 0 ∨ startInd SC p i l = 1 := by
  unfold startInd; split_ifs <;> simp

open Classical in
theorem sum_startInd (SC : Finset ℕ) (p i w : ℕ) :
    ∑ l ∈ range (w + 1), startInd SC p i l =
      ((SC.filter fun x => i * p ≤ x ∧ x < i * p + (w + 1)).card : ℤ) := by
  unfold startInd
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun l _ => i * p + l) (fun l hl => ?_) (fun l _ l' _ h => by omega)
    (fun x hx => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢
    exact ⟨hl.2, by omega, by omega⟩
  · simp only [Finset.mem_filter] at hx
    refine ⟨x - i * p, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have h1 : i * p + (x - i * p) = x := by omega
    rw [h1]
    exact ⟨by omega, hx.1⟩

open SkewGluing SkewRestorationClock.Ribbon in
/-- **The loss path for the start sets of a board.**  `e` is the increasing weak pairing of the plus
reading of the mate, `turnPair e` that of the opposite reading; the heads are the windows
`[i p, i p + w]`, `0 ≤ i ≤ M`, `m = M p + w`; `σ` is the span of the color of the prime `s` and
`c = w - σ`.  Given `eq:sign-path` on the first and interior edges (`hfirst`, `hz0`, `hint`, from
`first_edge_sign_path` and `interior_edge_sign_path` through `ofWindow_start`), the opposition of the
changes of the two readings off the first coordinate and the complementary indicators at `0`, the
terminal copy (`TerminalCopy`) and the total drop (`TotalDrop`): every start indicator of the plus
reading is constant along every edge except at `c` on the last edge. -/
theorem unique_end_loss_starts {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda} {σ : ℕ}
    (hs : Prime s) (hCS : ColorSpan s σ) (p M w : ℕ) (hM : 2 ≤ M) (hm : m = M * p + w)
    (hσ : σ ≤ w)
    (hcut : ∀ i, i ≤ M → ∀ c : C, ((c : Fin (m + 1)) : ℕ) < (M - i) * p →
      ((e c : Fin (m + 1)) : ℕ) < (M - i) * p)
    (hfit : ∀ i, i ≤ M → ∀ l, w - σ < l → l ≤ w → i * p + l ∉ startsColor e s)
    (hfirst : SignPath (range (w + 1))
      (fun l => startInd (startsColor e s) p 1 l - startInd (startsColor e s) p 0 l)
      (2 * startInd (startsColor e s) p 1 0 - 1))
    (hz0 : (startInd (startsColor e s) p 1 0 - startInd (startsColor e s) p 0 0) ^ 2 =
      (2 * startInd (startsColor e s) p 1 0 - 1) *
        (startInd (startsColor e s) p 1 0 - startInd (startsColor e s) p 0 0))
    (hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath (range (w + 1))
        (fun l => startInd (startsColor e s) p (i + 1) l - startInd (startsColor e s) p i l)
        (2 * startInd (startsColor e s) p 1 0 - 1))
    (hopp : ∀ k, 1 ≤ k → k ≤ w →
      startInd (startsColor (turnPair e) s) p 1 k - startInd (startsColor (turnPair e) s) p 0 k =
        -(startInd (startsColor e s) p 1 k - startInd (startsColor e s) p 0 k))
    (hcomp : startInd (startsColor (turnPair e) s) p 1 0 =
      1 - startInd (startsColor e s) p 1 0)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hlastI : Fin.last m ∉ I) (hown : w - σ ∈ startsColor e s)
    (hcompl : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s → i * p ∈ startsColor (turnPair e) s)
    (htot : TotalDrop e s p M w) :
    ∀ i < M, ∀ l ∈ range (w + 1), ¬ (i = M - 1 ∧ l = w - σ) →
      startInd (startsColor e s) p (i + 1) l = startInd (startsColor e s) p i l := by
  classical
  refine unique_end_loss_refl w (w - σ) M hM (by omega) (startInd (startsColor e s) p)
    (startInd (startsColor (turnPair e) s) p) (fun i l => startInd_zero_or_one _ p i l)
    (fun i hi l hl hlw => ?_) hfirst hz0 hint (fun i hi l hl => ?_) hopp hcomp ?_ ?_ ?_ ?_
  · unfold startInd; rw [if_neg (hfit i hi l hl hlw)]
  · have := turn_indicator he hweak hs hCS (i := i) (j := M - i) (p := p) (w := w)
      (by rw [hm]; have : i * p + (M - i) * p = M * p := by rw [← add_mul]; congr 1; omega
          omega) hσ (hcut i hi) (l := l) (by omega)
    unfold startInd
    have h2 : l ≤ w - σ ∧ (M - i) * p + (w - σ - l) ∈ startsColor e s ↔
        (M - i) * p + (w - σ - l) ∈ startsColor e s := ⟨fun h => h.2, fun h => ⟨hl, h⟩⟩
    by_cases hh : (M - i) * p + (w - σ - l) ∈ startsColor e s
    · rw [if_pos (this.mpr (h2.mpr hh)), if_pos hh]
    · rw [if_neg (fun h' => hh (h2.mp (this.mp h'))), if_neg hh]
  · unfold startInd; rw [if_neg (by simpa using zero_notMem_startsColor s h0C)]
  · refine ⟨?_, ?_⟩
    · unfold startInd; rw [if_pos (by simpa using hown)]
    · unfold startInd
      rw [if_neg (terminal_copy_lost he hweak hs hCS (by omega) hm (by simpa using hcut 0 (by omega))
        hlastI)]
  · intro hz
    have hzero : ∀ i, 1 ≤ i → i < M → i * p ∉ startsColor e s := fun i hi1 hiM h => by
      have := hz i hi1 hiM
      unfold startInd at this
      rw [if_pos (by simpa using h)] at this
      exact one_ne_zero this
    intro i hi1 hiM
    have := terminal_copy_retained he hweak hs hCS (c := w - σ) (by omega) hm
      (fun i hi c' hc' => by
        have := hcut (M - i) (by omega) c' (by rwa [show M - (M - i) = i by omega])
        rwa [show M - (M - i) = i by omega] at this) hzero hcompl i hi1 hiM
    unfold startInd; rw [if_pos this]
  · rw [sum_startInd, sum_startInd]
    have := htot
    unfold TotalDrop at this
    simp only [zero_mul, zero_add, zero_le, true_and] at this ⊢
    exact_mod_cast this

end SkewRestorationClock.Operators
