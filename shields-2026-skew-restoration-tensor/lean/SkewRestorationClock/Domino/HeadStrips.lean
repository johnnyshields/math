/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/HeadStrips.lean (neutral strip)
import SkewRestorationClock.Domino.HeadWords
import SkewRestorationClock.Domino.HeadDef

/-!
# The head data of the strips built from words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Signed levels on the two actual copies»
(`lem:lift-horizon`): "On the last head their support lists are contained in the neutral ones."

For the strips `DominoStrip.ofWords` and `DominoStripOut.ofWords` of a profile of span `2p + w`,
`HeadData w` follows from the word comparison of the last band with block `1` (`head_word_facts`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset

variable {p w : ℕ}

theorem cnt_filter_eq (hw : w < p) (Pr : ℕ → Prop) [DecidablePred Pr]
    [DecidablePred fun i : Fin p => Pr i] :
    cnt (Finset.univ.filter fun i : Fin p => Pr i) w =
      ((Finset.range (w + 1)).filter Pr).card := by
  unfold cnt
  refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.1⟩
  · intro a _ b _ h
    exact Fin.ext h
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨⟨n, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hn.2, by change n ≤ w; omega⟩

theorem headData_inp_ofWords {n : ℕ} (P : Profile n) (hp : 0 < p)
    (hm : 2 * p ≤ Prof.span P) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (s : Fin p)
    (hL : IsPaddedInverse (phaseMat p jtSeries) L (neutralC P p) (neutralI P p))
    (hY : ∀ k, k < 2 * p → wordY P.cells k = 1 → k ≠ 0 →
      wordY P.cells (p + k % p) = 1 ∨ k = s)
    (hX : ∀ i : Fin p, wordX P.cells (p + i) = 1 → wordX P.cells i = 1)
    (hs : wordY P.cells (p + s) ≠ 1) (hz : wordY P.cells p = 1 ∨ (s : ℕ) = 0)
    (hw : w < p) (hspan : Prof.span P = 2 * p + w)
    (hyh : ∀ c, c ≤ w → wordY P.cells (2 * p + c) = 1 → wordY P.cells (p + c) = 1)
    (hxh : ∀ i, i < w → wordX P.cells (p + i) = 1 → wordX P.cells (2 * p + i) = 1)
    (hc : ((Finset.range (w + 1)).filter fun i => wordX P.cells (p + i) = 1).card =
      ((Finset.range (w + 1)).filter fun c => wordY P.cells (p + c) = 1).card) :
    HeadData w (.inp (DominoStrip.ofWords P hp hm L s hL hY hX hs hz)) := by
  refine ⟨by change 2 * p + w ≤ Prof.span P; omega, ?_, ?_, ?_⟩
  · intro k hk1 hk2 hkC
    obtain ⟨hy, hne⟩ := (mem_properCol_iff P k).mp hkC
    have hkm : (k : ℕ) % p = (k : ℕ) - 2 * p := by
      have : (k : ℕ) = ((k : ℕ) - 2 * p) + p * 2 := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have := hyh ((k : ℕ) - 2 * p) (by omega) (by rw [show 2 * p + ((k : ℕ) - 2 * p) = k by omega]; exact hy)
    have hmem : (⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ neutralC P p := by
      simp only [neutralC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hkm]; exact this
    exact ⟨_, hmem, rfl⟩
  · intro i hi hiw
    have hi' : wordX P.cells (p + i) = 1 := by
      have : i ∈ neutralI P p := hi
      simpa [neutralI] using this
    refine ⟨⟨2 * p + i, by change 2 * p + (i : ℕ) < Prof.span P + 1; omega⟩,
      (mem_properRow_iff P _).mpr ⟨hxh i hiw hi', ?_⟩, rfl⟩
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last] at this
    omega
  · change cnt (neutralI P p) w = cnt (neutralC P p) w
    unfold neutralI neutralC
    rw [cnt_filter_eq hw (fun i => wordX P.cells (p + i) = 1),
      cnt_filter_eq hw (fun i => wordY P.cells (p + i) = 1)]
    exact hc

theorem headData_out_ofWords {n : ℕ} (P : Profile n) (hp : 0 < p)
    (hm : 2 * p ≤ Prof.span P) (L : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (r : Fin p)
    (hL : IsPaddedInverse (phaseMat p jtSeries) L (neutralC P p) (neutralI P p))
    (hY : ∀ k, k < 2 * p → wordY P.cells k = 1 → k ≠ 0 → wordY P.cells (p + k % p) = 1)
    (hX : ∀ i : Fin p, wordX P.cells (p + i) = 1 → i ≠ r → wordX P.cells i = 1)
    (hz : wordY P.cells p = 1)
    (hw : w < p) (hspan : Prof.span P = 2 * p + w)
    (hyh : ∀ c, c ≤ w → wordY P.cells (2 * p + c) = 1 → wordY P.cells (p + c) = 1)
    (hxh : ∀ i, i < w → wordX P.cells (p + i) = 1 → wordX P.cells (2 * p + i) = 1)
    (hc : ((Finset.range (w + 1)).filter fun i => wordX P.cells (p + i) = 1).card =
      ((Finset.range (w + 1)).filter fun c => wordY P.cells (p + c) = 1).card) :
    HeadData w (.out (DominoStripOut.ofWords P hp hm L r hL hY hX hz)) := by
  refine ⟨by change 2 * p + w ≤ Prof.span P; omega, ?_, ?_, ?_⟩
  · intro k hk1 hk2 hkC
    obtain ⟨hy, hne⟩ := (mem_properCol_iff P k).mp hkC
    have hkm : (k : ℕ) % p = (k : ℕ) - 2 * p := by
      have : (k : ℕ) = ((k : ℕ) - 2 * p) + p * 2 := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have := hyh ((k : ℕ) - 2 * p) (by omega) (by rw [show 2 * p + ((k : ℕ) - 2 * p) = k by omega]; exact hy)
    have hmem : (⟨(k : ℕ) % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ neutralC P p := by
      simp only [neutralC, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hkm]; exact this
    exact ⟨_, hmem, rfl⟩
  · intro i hi hiw
    have hi' : wordX P.cells (p + i) = 1 := by
      have : i ∈ neutralI P p := hi
      simpa [neutralI] using this
    refine ⟨⟨2 * p + i, by change 2 * p + (i : ℕ) < Prof.span P + 1; omega⟩,
      (mem_properRow_iff P _).mpr ⟨hxh i hiw hi', ?_⟩, rfl⟩
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_last] at this
    omega
  · change cnt (neutralI P p) w = cnt (neutralC P p) w
    unfold neutralI neutralC
    rw [cnt_filter_eq hw (fun i => wordX P.cells (p + i) = 1),
      cnt_filter_eq hw (fun i => wordY P.cells (p + i) = 1)]
    exact hc

end SkewRestorationClock.Domino
