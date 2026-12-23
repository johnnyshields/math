/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedPositiveBirth
import SkewRestorationBash.PlacedPrimeStart
import SkewRestorationBash.Exit.RibbonOrdinaryAsymOneTail

/-!
# Placed primes bound the birth starts from above

If a strictly increasing list of birth starts has at least `i` entries at most `m`, its `i`-th start
is at most `m`.  With `placed_starts_card_le`, at least `i` positions in `[1, m]` carrying a placed
copy of the selected prime in a connected whole therefore give `mixedBirthAt starts i ≤ m`.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The `i`-th start is at most `m` when `i` starts are at most `m`.** -/
theorem mixedBirthAt_le_of_count {xs : List ℤ} (hs : MixedBirthStartsStrict xs) {i : ℕ}
    (hi1 : 1 ≤ i) (hil : i ≤ xs.length) {m : ℤ}
    (hcount : i ≤ (xs.filter fun x => decide (x ≤ m)).length) : mixedBirthAt xs i ≤ m := by
  by_contra hlt
  push Not at hlt
  have hdrop : (xs.drop (i - 1)).countP (fun x => decide (x ≤ m)) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop]
    have hal : i - 1 + a < xs.length := by
      have := ha
      simp only [List.length_drop] at this
      omega
    have hge : i ≤ i - 1 + a + 1 := by omega
    have h1 : mixedBirthAt xs i ≤ mixedBirthAt xs (i - 1 + a + 1) := by
      rcases hge.lt_or_eq with h | h
      · exact (hs h (by omega)).le
      · exact le_of_eq (congrArg (mixedBirthAt xs) h)
    have h2 : mixedBirthAt xs (i - 1 + a + 1) = xs[i - 1 + a] := by
      change xs.getD (i - 1 + a) 0 = _
      rw [List.getD_eq_getElem _ _ hal]
    simp only [decide_eq_true_eq, not_le]
    omega
  have hsplit : (xs.take (i - 1) ++ xs.drop (i - 1)).countP (fun x => decide (x ≤ m)) =
      (xs.take (i - 1)).countP (fun x => decide (x ≤ m)) +
        (xs.drop (i - 1)).countP (fun x => decide (x ≤ m)) := List.countP_append
  rw [List.take_append_drop, hdrop, add_zero] at hsplit
  have h3 : (xs.take (i - 1)).countP (fun x => decide (x ≤ m)) ≤ (xs.take (i - 1)).length :=
    List.countP_le_length
  have h4 : (xs.take (i - 1)).length ≤ i - 1 := by simp
  have hcount' : i ≤ xs.countP (fun x => decide (x ≤ m)) := by
    rw [← List.countP_eq_length_filter] at hcount; exact hcount
  rw [hsplit] at hcount'
  omega

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

open Classical in
/-- The number of positive positions `k ≤ m` that carry a placed private copy of `π` in a reading. -/
noncomputable def placedCount {N : ℕ} (R : NoTailRead N) (π : Lambda) (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter fun k => ∃ (hk : k < N + 1) (j : Fin (N + 1)), 0 < k ∧
    OrdinaryPlacedPrivatePrime R ⟨k, hk⟩ j π).card

/-- **The excess split is impossible, from placed primes.**  `x` positions carrying a placed copy of the
selected prime in the reflected reading, `y` in the other, with `i + j` more than the source's cap and
private multiplicity and the sum of the two bounds below the source cutoff `p + w - B`.  The source
lists are those of `MixedSourceBirthWindows`. -/
theorem balanced_excess_false_of_placed {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {N : ℕ} (hNH : span H = N + 1)
    {p w B : ℤ} (W : MixedSourceBirthWindows p w B) (hw : 0 ≤ w) (hp : w < p) (hB : 0 < B)
    (hMinus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate F)).2) = W.minus)
    (hPlus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2) = W.plus)
    {i j x y : ℕ} (hi1 : 1 ≤ i)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j)
    (hpm : i ≤ placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur D hD.1) x)
    (hpp : j = 0 ∨ j ≤ placedCount (oneTailOriginalRead H hH hNH false)
      (CornerGluing.cellSchur D hD.1) y)
    (hxy : (x : ℤ) + y < p + w - B) (hdN : x + y < SkewGluing.span F) : False := by
  classical
  have hHr : SkewGluing.IsConnectedSkew (SkewGluing.rotate H) := isConnectedSkew_rotate hH
  have hcm := placed_starts_card_le (oneTailOriginalRead H hH hNH true) hHr (hD := hD) x
  have hcp := placed_starts_card_le (oneTailOriginalRead H hH hNH false) hH (hD := hD) y
  let Lm := selectedNativeBirthStarts (hD := hD)
    (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)
  let Lp := selectedNativeBirthStarts (hD := hD)
    (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile H).2)
  have hfm : (Lm.filter fun a => decide (a ≤ (x : ℤ))).length ≤ Lm.length := List.length_filter_le _ _
  have hfp : (Lp.filter fun a => decide (a ≤ (y : ℤ))).length ≤ Lp.length := List.length_filter_le _ _
  have hpm' : i ≤ (Lm.filter fun a => decide (a ≤ (x : ℤ))).length := hpm.trans hcm
  have hi : i ≤ Lm.length := hpm'.trans hfm
  have hxm : mixedBirthAt Lm i ≤ (x : ℤ) :=
    mixedBirthAt_le_of_count (selected_native_birth_starts_strict _) hi1 hi hpm'
  have hym : j ≤ Lp.length ∧ mixedBirthAt Lp j ≤ (y : ℤ) := by
    rcases hpp with h0 | hc
    · subst h0
      exact ⟨Nat.zero_le _, by simp [mixedBirthAt]⟩
    · by_cases hj0 : j = 0
      · subst hj0
        exact ⟨Nat.zero_le _, by simp [mixedBirthAt]⟩
      · have hc' : j ≤ (Lp.filter fun a => decide (a ≤ (y : ℤ))).length := hc.trans hcp
        exact ⟨hc'.trans hfp, mixedBirthAt_le_of_count (selected_native_birth_starts_strict _)
          (Nat.pos_of_ne_zero hj0) (hc'.trans hfp) hc'⟩
  refine mixed_positive_excess_split_false c hF hH hwhole W hw hp hB hMinus hPlus hi hym.1 hover
    (d := x + y) ?_ ?_ hdN
  · exact (add_le_add hxm hym.2).trans (by push_cast; exact le_rfl)
  · exact_mod_cast hxy

end SkewRestorationBash
