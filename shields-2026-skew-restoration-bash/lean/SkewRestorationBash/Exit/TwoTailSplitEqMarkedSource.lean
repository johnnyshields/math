/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitEqMarkedBirth
import SkewRestorationBash.SourceStartLists

/-!
# The source lists of a span-`b` prime below the marked cutoff

`MarkedSourceLists (w - b)` for the native birth start lists of the two readings of the source,
from the private window structure `W : MixedSourceBirthWindows p w b` of those lists
(`SourceStartLists.windows`) and one further fact about the two cap lists, `MarkedCapSplit`:

* the cap list of the minus reading is the lead starts followed by the middle starts, and the
  middle starts lie below the cutoff `w - b`;
* the cap list of the plus reading is its lead starts followed by the reflection about `w - b` of
  the middle starts of the minus reading.

Everything beyond the caps is above the cutoff: the private starts are at least `w`, their
reflections and the reflections of the head starts are at least `w + 1`, and the later starts are at
least `p + w`.  So the rest lists need no hypothesis.

Sorry-free.
-/

namespace SkewRestorationBash

/-- **The split of the two cap lists into lead and middle starts** (`hlead_mid`).  Paper:
`rs:equal-end-middle`, "Local cuts, not whole cap multiplicity, earn both end calibrations": the
cuts before `B + 1` and `c` are real square cuts and "the middle actual flag array is unchanged by
both contacts", so no component of the prime crosses them; the terminal end block is one connected
component of an end prime of span `B > b`, so it holds no component of the prime; and "the two
source middle sequences in their true own readings are complete reflections about `w`", so the
middle starts of the plus reading are the reflection of those of the minus reading about `w - b`.
Checked at the flag level at the literal entrances of `scripts/check_same_prime_branches.py` with a
nonempty middle block: in the five entrances with `|J| = 2` the flags of the two caps in `J` are
exchanged between rows and columns and reflected, `R_t ∩ J = w - (C_f ∩ J)` and
`C_t ∩ J = w - (R_f ∩ J)`. -/
def MarkedCapSplit {p w b : ℤ} (W : MixedSourceBirthWindows p w b) : Prop :=
  ∃ leadM midM leadP : List ℤ, W.capMinus = leadM ++ midM ∧
    W.capPlus = leadP ++ mixedBirthReflect (w - b) midM ∧ ∀ a ∈ midM, a < w - b

private theorem mem_reflect {E a : ℤ} {xs : List ℤ} (h : a ∈ mixedBirthReflect E xs) :
    ∃ x ∈ xs, a = E - x := by
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  exact ⟨x, List.mem_reverse.mp hx, he.symm⟩

/-- **The marked source lists from the window structure and the cap split.** -/
noncomputable def markedSourceLists_of_windows {p w b : ℤ} (hb : 1 ≤ b) (hbw : b ≤ w)
    (hwp : w < p) (W : MixedSourceBirthWindows p w b) (hsplit : MarkedCapSplit W)
    {minus plus : List ℤ} (hMinus : W.minus = minus) (hPlus : W.plus = plus)
    (hsorted : minus.Pairwise (· ≤ ·)) :
    MarkedSourceLists (w - b) minus plus := by
  classical
  let ex := hsplit.choose_spec
  let leadM := hsplit.choose
  let midM := ex.choose
  let leadP := ex.choose_spec.choose
  have hs := ex.choose_spec.choose_spec
  have hcm : W.capMinus = leadM ++ midM := hs.1
  have hcp : W.capPlus = leadP ++ mixedBirthReflect (w - b) midM := hs.2.1
  have hmidlt : ∀ a ∈ midM, a < w - b := hs.2.2
  refine
    { leadMinus := leadM
      leadPlus := leadP
      midMinus := midM
      restMinus := W.privateMinus ++ (mixedBirthReflect (p + w - b) W.headPlus ++ W.laterMinus)
      restPlus := mixedBirthReflect (p + w - b) W.privateMinus ++
        (mixedBirthReflect (p + w - b) W.headMinus ++ W.laterPlus)
      minus_eq := ?_
      plus_eq := ?_
      mid_sorted := ?_
      lead_minus_nonneg := ?_
      lead_plus_nonneg := ?_
      mid_seats := ?_
      rest_minus_bound := ?_
      rest_plus_bound := ?_ }
  · rw [← hMinus]
    simp only [MixedSourceBirthWindows.minus, hcm, List.append_assoc]
  · rw [← hPlus]
    simp only [MixedSourceBirthWindows.plus, hcp, List.append_assoc]
  · have hsub : midM.Sublist minus := by
      rw [← hMinus]
      simp only [MixedSourceBirthWindows.minus, hcm, List.append_assoc]
      exact (List.sublist_append_left midM _).trans (List.sublist_append_right leadM _)
    exact hsorted.sublist hsub
  · intro a ha
    exact W.cap_minus_nonneg a (by rw [hcm]; exact List.mem_append_left _ ha)
  · intro a ha
    exact W.cap_plus_nonneg a (by rw [hcp]; exact List.mem_append_left _ ha)
  · intro a ha
    exact ⟨W.cap_minus_nonneg a (by rw [hcm]; exact List.mem_append_right _ ha), hmidlt a ha⟩
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · have := (W.private_seats a ha).1; omega
    · obtain ⟨x, hx, he⟩ := mem_reflect ha
      have := W.head_plus_seats x hx; omega
    · have := W.later_minus_bound a ha; omega
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ha | ha | ha
    · obtain ⟨x, hx, he⟩ := mem_reflect ha
      have := (W.private_seats x hx).2; omega
    · obtain ⟨x, hx, he⟩ := mem_reflect ha
      have := W.head_minus_seats x hx; omega
    · have := W.later_plus_bound a ha; omega

/-- **The cap split on the start lists** (`hlead_mid` for the lists of the two readings): the cap
parts of the two lists, those starts below `w + 1`, split as in `MarkedCapSplit`. -/
def MarkedCapSplitLists (w b : ℤ) (Lm Lp : List ℤ) : Prop :=
  ∃ leadM midM leadP : List ℤ, Lm.filter (fun x => decide (x < w + 1)) = leadM ++ midM ∧
    Lp.filter (fun x => decide (x < w + 1)) = leadP ++ mixedBirthReflect (w - b) midM ∧
    ∀ a ∈ midM, a < w - b

/-- **The marked source lists of a source whose start lists have the window structure.** -/
theorem nonempty_markedSourceLists {p w b : ℤ} {Lm Lp : List ℤ} (h : SourceStartLists p w b Lm Lp)
    (hb : 1 ≤ b) (hbw : b ≤ w) (hs : MarkedCapSplitLists w b Lm Lp) :
    Nonempty (MarkedSourceLists (w - b) Lm Lp) := by
  obtain ⟨W, hWm, hWp, hcm, hcp, -⟩ := h.windows
  obtain ⟨leadM, midM, leadP, h1, h2, h3⟩ := hs
  have hsplit : MarkedCapSplit W := ⟨leadM, midM, leadP, by rw [hcm]; exact h1,
    by rw [hcp]; exact h2, h3⟩
  exact ⟨markedSourceLists_of_windows hb hbw (by have := h.hwp; omega) W hsplit hWm.symm hWp.symm
    (h.sortedM.imp le_of_lt)⟩

end SkewRestorationBash
