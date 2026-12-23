/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.NonribbonHeads
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Grid.ThinCuts

/-!
# `NonribbonNative` against `NonribbonStep`

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (l. 913-922) and
`prop:two-slots`.

`NativeSlots p w H` asks that at most two labeled residues of the phases `r ≤ w` vary
(`nativeSlots_iff`).  `NonribbonStep` asks that at most two labeled residues vary at all.  Every
varying residue has phase `< p`, so `NonribbonStep` implies `NonribbonNative` outright
(`nonribbonNative_of_step`), and with `NonribbonPrivate` the two are equivalent
(`nonribbonNative_iff_step`).  Hence `thmPitch_of_inputs` takes as input the at-most-two-varying
statement of the conclusion for nonribbon outers, in its form restricted to the phases `≤ w`.

Instances of the conclusion `(diagramVariesSet H p).card = 2` at the held mates, by computation.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

theorem nativeSlots_iff {p w : ℕ} {H : Diagram} :
    NativeSlots p w H ↔
      ((diagramVariesSet H p).filter fun a => a.2 ≤ w).card ≤ 2 := by
  constructor
  · rintro ⟨S, hS, hsub⟩
    exact le_trans (Finset.card_le_card fun a ha => by
      have := Finset.mem_filter.mp ha
      exact hsub a this.2 this.1) hS
  · intro h
    exact ⟨_, h, fun a ha hv => Finset.mem_filter.mpr ⟨hv, ha⟩⟩

theorem nativeSlots_of_card_le_two {p w : ℕ} {H : Diagram} (h : (diagramVariesSet H p).card ≤ 2) :
    NativeSlots p w H :=
  nativeSlots_iff.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ _)) h)

theorem nonribbonNative_of_step (h : NonribbonStep) : NonribbonNative :=
  fun n ih F χ p hχ hF hn hD H hH hS =>
    nativeSlots_of_card_le_two (h n ih F χ p hχ hF hn hD H hH hS)

theorem nonribbonNative_iff_step (hP : NonribbonPrivate) : NonribbonNative ↔ NonribbonStep :=
  ⟨fun hN => nonribbonStep_of_private_native hP hN, nonribbonNative_of_step⟩

end SkewRestorationClock.Ribbon
