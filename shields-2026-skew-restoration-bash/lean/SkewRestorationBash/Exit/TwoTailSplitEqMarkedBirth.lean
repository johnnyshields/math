/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.MixedCalibratedPositiveBirth
import SkewRestorationBash.BirthCount

/-!
# The marked-window excess split is impossible below the marked cutoff

The counting core of the product birth for the marked windows.  The source lists of a prime of span
`b` in the two readings below the cutoff `C = w - b` consist of the starts in the lead blocks of the
two true caps, the starts in the middle block, which the half-turn exchanges between the readings,
and starts that lie beyond the cutoff.  An excessive split of the mate starts, exceeding the lead
counts and the middle count `n` of the source, is then impossible at a degree below `C`.

`MarkedSourceLists` records exactly this structure.  It is turned into a
`MixedSourceBirthWindows (C + 1) 0 1` with the lead lists as caps, the middle list as the private
list and empty head lists, so that the proved engine `mixed_positive_excess_split_false` applies
unchanged: its cutoff `p + w - B` is `C` and its three lengths are the two lead counts and the
middle count.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- **The source lists of a prime of span `b` below the marked cutoff `C = w - b`.**  The minus list
is the lead starts, the middle starts and starts beyond `C`; the plus list is the lead starts, the
reflection about `C` of the minus middle starts (the half-turn exchanges the middle starts of the
two readings), and starts beyond `C`. -/
structure MarkedSourceLists (C : ℤ) (minus plus : List ℤ) where
  leadMinus : List ℤ
  leadPlus : List ℤ
  midMinus : List ℤ
  restMinus : List ℤ
  restPlus : List ℤ
  minus_eq : minus = leadMinus ++ (midMinus ++ restMinus)
  plus_eq : plus = leadPlus ++ (mixedBirthReflect C midMinus ++ restPlus)
  mid_sorted : midMinus.Pairwise (· ≤ ·)
  lead_minus_nonneg : ∀ a ∈ leadMinus, 0 ≤ a
  lead_plus_nonneg : ∀ a ∈ leadPlus, 0 ≤ a
  mid_seats : ∀ a ∈ midMinus, 0 ≤ a ∧ a < C
  rest_minus_bound : ∀ a ∈ restMinus, C + 1 ≤ a
  rest_plus_bound : ∀ a ∈ restPlus, C + 1 ≤ a

/-- The marked source lists as birth windows with cutoff `C`: lead lists as caps, middle list as the
private list, empty heads. -/
def MarkedSourceLists.toWindows {C : ℤ} {minus plus : List ℤ} (L : MarkedSourceLists C minus plus) :
    MixedSourceBirthWindows (C + 1) 0 1 where
  capMinus := L.leadMinus
  capPlus := L.leadPlus
  privateMinus := L.midMinus
  headMinus := []
  headPlus := []
  laterMinus := L.restMinus
  laterPlus := L.restPlus
  private_sorted := L.mid_sorted
  head_minus_sorted := List.Pairwise.nil
  head_plus_sorted := List.Pairwise.nil
  cap_minus_suffix := Or.inr ⟨L.leadMinus, by simp⟩
  cap_plus_suffix := Or.inr ⟨L.leadPlus, by simp⟩
  cap_minus_nonneg := L.lead_minus_nonneg
  cap_plus_nonneg := L.lead_plus_nonneg
  private_seats := fun a ha => ⟨(L.mid_seats a ha).1, by have := (L.mid_seats a ha).2; omega⟩
  head_minus_seats := fun a ha => by simp at ha
  head_plus_seats := fun a ha => by simp at ha
  later_minus_bound := fun a ha => by have := L.rest_minus_bound a ha; omega
  later_plus_bound := fun a ha => by have := L.rest_plus_bound a ha; omega

theorem MarkedSourceLists.minus_windows {C : ℤ} {minus plus : List ℤ}
    (L : MarkedSourceLists C minus plus) : L.toWindows.minus = minus := by
  simp [MarkedSourceLists.toWindows, MixedSourceBirthWindows.minus, mixedBirthReflect, L.minus_eq]

theorem MarkedSourceLists.plus_windows {C : ℤ} {minus plus : List ℤ}
    (L : MarkedSourceLists C minus plus) : L.toWindows.plus = plus := by
  simp [MarkedSourceLists.toWindows, MixedSourceBirthWindows.plus, mixedBirthReflect, L.plus_eq]

/-- **The marked-window excess split is impossible below the marked cutoff.**  Source lists
`L` of the prime `D` below `C`; mate starts `i`, `j` in the two readings, in excess of the two lead
counts and the middle count of the source, with total degree below `C`, are impossible. -/
theorem marked_excess_split_false {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {C : ℤ} (hC : 0 ≤ C) {minus plus : List ℤ} (L : MarkedSourceLists C minus plus)
    (hMinus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate F)).2) = minus)
    (hPlus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2) = plus)
    {i j d : ℕ}
    (hi : i ≤ (selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)).length)
    (hj : j ≤ (selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile H).2)).length)
    (hover : L.leadMinus.length + L.leadPlus.length + L.midMinus.length < i + j)
    (hdeg : mixedBirthAt (selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate H)).2)) i +
      mixedBirthAt (selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile H).2)) j ≤ (d : ℤ))
    (hbelow : (d : ℤ) < C) (hdN : d < SkewGluing.span F) : False :=
  mixed_positive_excess_split_false c hF hH hwhole (p := C + 1) (w := 0) (B := 1) L.toWindows
    le_rfl (by omega) one_pos (hMinus.trans L.minus_windows.symm) (hPlus.trans L.plus_windows.symm)
    hi hj hover hdeg (by omega) hdN

/-- **The marked-window excess split is impossible, from placed primes.**  `x` positions carrying a
placed copy of the prime in the reflected reading of the mate and `y` in the other, with the two
lead counts and the middle count of the source exceeded by `i + j`, and `x + y` below the marked
cutoff `C`.  This is the form in which the mate-side extraction delivers its data. -/
theorem marked_excess_false_of_placed {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    {F H : SkewGluing.Diagram} (hF : SkewGluing.IsConnectedSkew F)
    (hH : SkewGluing.IsConnectedSkew H) (hwhole : SkewGluing.cellSchur F = SkewGluing.cellSchur H)
    {N : ℕ} (hNH : SkewGluing.span H = N + 1)
    {C : ℤ} (hC : 0 ≤ C) {minus plus : List ℤ} (L : MarkedSourceLists C minus plus)
    (hMinus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile (SkewGluing.rotate F)).2) = minus)
    (hPlus : selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (SkewGluing.cellProfile F).2) = plus)
    {i j x y : ℕ} (hi1 : 1 ≤ i)
    (hover : L.leadMinus.length + L.leadPlus.length + L.midMinus.length < i + j)
    (hpm : i ≤ placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur D hD.1) x)
    (hpp : j = 0 ∨ j ≤ placedCount (oneTailOriginalRead H hH hNH false)
      (CornerGluing.cellSchur D hD.1) y)
    (hxy : (x : ℤ) + y < C) (hdN : x + y < SkewGluing.span F) : False :=
  balanced_excess_false_of_placed c hF hH hwhole hNH (p := C + 1) (w := 0) (B := 1) L.toWindows
    le_rfl (by omega) one_pos (hMinus.trans L.minus_windows.symm) (hPlus.trans L.plus_windows.symm)
    hi1 hover hpm hpp (by omega) hdN

end SkewRestorationBash
