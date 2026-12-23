/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NativePairSupport.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Between
import SkewRestorationClock.Compensation.Comp2NativeAlg
import SkewRestorationClock.Domino.PaddedTwist

/-!
# `lem:native-pair`: the support of a spanning head, between the caps

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "It is the support, not the regular part of the matrix, that we recover
from this residue.  Compare the full labeled supports \((Y,1-X)\), before deleting either extreme
seat in \eqref{eq:cap-table}.  The evaluated coframe puts the spanning head inside the initial
support of \(K\) in that read.  Turning the opposite inclusion back exchanges and complements the
labels, so the head contains the terminal support.  The two caps differ in exactly the two
descending slots.  The balanced head has \(w+1\) occupied seats, hence one of the two neutral
choices.  These literal flags determine its padded inverse and, with the given gauges, its
projection."

A head has flags `X = (rows, columns)`.  Its labeled support `(Y, 1 - X)` is the columns together
with the complement of the rows, so "inside the initial support" is `I.1 ⊆ X.1 ∧ X.2 ⊆ I.2`
(`InsideInitial`) and "contains the terminal support" is `X.1 ⊆ T.1 ∧ T.2 ⊆ X.2`
(`ContainsTerminal`); together they are `BetweenCaps I T X` (`betweenCaps_iff`).  The turn of a head
exchanges rows and columns and reverses them in `[0, w]` (`turnFlags`: the complement of the labels
in the labeled support), and the terminal cap of a read is the turn of the initial cap of the
opposite read (`hT`).

* `containsTerminal_iff_insideInitial_turn`: containing the terminal support is the opposite read's
  inclusion turned back.
* `betweenCaps_of_supports`: the two inclusions give `BetweenCaps`, hence
  `SpanningSupportBetween` for the slot caps.
* `neutral_of_supports`: with the balanced seats, the head is one of the two neutral choices.
* `padded_eq_of_flags`: a padded inverse is determined by its flags; `head_native_of_supports`: a
  balanced head with both inclusions has the padded inverse, and hence every gauged projection, of
  the neutral choice with the same flags.

The inclusions themselves (the evaluated coframe at the pole) are hypotheses.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries

/-- The head `X` lies inside the initial support. -/
def InsideInitial (I X : Finset ℕ × Finset ℕ) : Prop := I.1 ⊆ X.1 ∧ X.2 ⊆ I.2

/-- The head `X` contains the terminal support. -/
def ContainsTerminal (T X : Finset ℕ × Finset ℕ) : Prop := X.1 ⊆ T.1 ∧ T.2 ⊆ X.2

theorem betweenCaps_iff {I T X : Finset ℕ × Finset ℕ} :
    BetweenCaps I T X ↔ InsideInitial I X ∧ ContainsTerminal T X := by
  unfold BetweenCaps InsideInitial ContainsTerminal
  tauto

/-- **The turn of the flags of a head in `[0, w]`**: rows and columns exchange and reverse. -/
def turnFlags (w : ℕ) (X : Finset ℕ × Finset ℕ) : Finset ℕ × Finset ℕ :=
  (X.2.image (fun x => w - x), X.1.image (fun x => w - x))

/-- **Containing the terminal support is the turned inclusion of the opposite read.**  `T` is the
turn of the initial cap `I'` of the opposite read, all flags lie in `[0, w]`. -/
theorem containsTerminal_iff_insideInitial_turn {w : ℕ} {I' X : Finset ℕ × Finset ℕ}
    (hX : ∀ x ∈ X.1 ∪ X.2, x ≤ w) (hI : ∀ x ∈ I'.1 ∪ I'.2, x ≤ w) :
    ContainsTerminal (turnFlags w I') X ↔ InsideInitial I' (turnFlags w X) := by
  unfold ContainsTerminal InsideInitial turnFlags
  simp only [Finset.subset_iff, Finset.mem_image]
  have hX1 : ∀ x ∈ X.1, x ≤ w := fun x hx => hX x (Finset.mem_union_left _ hx)
  have hX2 : ∀ x ∈ X.2, x ≤ w := fun x hx => hX x (Finset.mem_union_right _ hx)
  have hI1 : ∀ x ∈ I'.1, x ≤ w := fun x hx => hI x (Finset.mem_union_left _ hx)
  have hI2 : ∀ x ∈ I'.2, x ≤ w := fun x hx => hI x (Finset.mem_union_right _ hx)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ⟨w - y, h2 ⟨y, hy, rfl⟩, ?_⟩, fun y ⟨x, hx, hxy⟩ => ?_⟩
    · have := hI1 y hy; omega
    · obtain ⟨z, hz, hzx⟩ := h1 hx
      have := hI2 z hz
      have := hX1 x hx
      have e : y = z := by omega
      rwa [e]
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ⟨w - x, h2 ⟨x, hx, rfl⟩, ?_⟩, fun y ⟨z, hz, hzy⟩ => ?_⟩
    · have := hX1 x hx; omega
    · obtain ⟨u, hu, hux⟩ := h1 hz
      have := hI1 z hz
      have := hX2 u hu
      have e : y = u := by omega
      rwa [e]

/-- **The two inclusions give `BetweenCaps`.**  `hin`: the head lies inside the initial support in
this read; `hout`: the turned head lies inside the initial support of the opposite read;
`hT`: the terminal cap is the turn of that initial cap. -/
theorem betweenCaps_of_supports {w : ℕ} {I T I' X : Finset ℕ × Finset ℕ}
    (hX : ∀ x ∈ X.1 ∪ X.2, x ≤ w) (hI : ∀ x ∈ I'.1 ∪ I'.2, x ≤ w)
    (hT : T = turnFlags w I') (hin : InsideInitial I X)
    (hout : InsideInitial I' (turnFlags w X)) : BetweenCaps I T X :=
  betweenCaps_iff.mpr ⟨hin, hT ▸ (containsTerminal_iff_insideInitial_turn hX hI).mpr hout⟩

/-- **A balanced spanning head between the caps is a neutral choice** (the two inclusions as
hypotheses). -/
theorem neutral_of_supports {w : ℕ} {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    {I' X : Finset ℕ × Finset ℕ}
    (hbase : IsBase cs s t R C) (hbal : R.card = C.card)
    (hX : ∀ x ∈ X.1 ∪ X.2, x ≤ w) (hI : ∀ x ∈ I'.1 ∪ I'.2, x ≤ w)
    (hT : slotHead cs s t R C 1 0 = turnFlags w I')
    (hin : InsideInitial (slotHead cs s t R C 0 1) X)
    (hout : InsideInitial I' (turnFlags w X)) (hXb : X.1.card = X.2.card) :
    X = slotHead cs s t R C 0 0 ∨ X = slotHead cs s t R C 1 1 :=
  between_balanced_neutral hbase hbal (betweenCaps_of_supports hX hI hT hin hout) hXb

section Padded

variable {K : Type*} [Field K] {n : ℕ}

/-- **A padded inverse is determined by its flags.** -/
theorem padded_eq_of_flags {M L L' : Matrix (Fin n) (Fin n) K} {C I C' I' : Finset (Fin n)}
    (hL : IsPaddedInverse M L C I) (hL' : IsPaddedInverse M L' C' I')
    (hI : I.image Fin.val = I'.image Fin.val) (hC : C.image Fin.val = C'.image Fin.val) :
    L = L' := by
  have e1 : I = I' := Finset.image_injective Fin.val_injective hI
  have e2 : C = C' := Finset.image_injective Fin.val_injective hC
  subst e1; subst e2
  exact hL.unique hL'

end Padded

section Head

variable {K : Type*} [Field K] [CharZero K] {w : ℕ}

/-- **A balanced spanning head with both inclusions is native**: its flags are those of one of the
two neutral choices, so its padded inverse is that of any padded inverse of `mulMat w H` with those
flags, and every gauged head agrees with the gauged head of that padded inverse. -/
theorem head_native_of_supports {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    {I' : Finset ℕ × Finset ℕ} {H : K⟦X⟧}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {Cs Is : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w H) L Cs Is)
    (hbase : IsBase cs s t R C) (hbal : R.card = C.card)
    (hX : ∀ x ∈ (Is.image Fin.val) ∪ (Cs.image Fin.val), x ≤ w)
    (hI : ∀ x ∈ I'.1 ∪ I'.2, x ≤ w)
    (hT : slotHead cs s t R C 1 0 = turnFlags w I')
    (hin : InsideInitial (slotHead cs s t R C 0 1) (Is.image Fin.val, Cs.image Fin.val))
    (hout : InsideInitial I' (turnFlags w (Is.image Fin.val, Cs.image Fin.val))) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ (Is.image Fin.val, Cs.image Fin.val) = slotHead cs s t R C e e ∧
      ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w H) Ln Cn In →
        In.image Fin.val = (slotHead cs s t R C e e).1 →
        Cn.image Fin.val = (slotHead cs s t R C e e).2 →
        L = Ln ∧ ∀ a : K⟦X⟧, gaugedHead H a L = gaugedHead H a Ln := by
  have hcard : (Is.image Fin.val).card = (Cs.image Fin.val).card := by
    rw [Finset.card_image_of_injective _ Fin.val_injective,
      Finset.card_image_of_injective _ Fin.val_injective]
    exact Domino.IsPaddedInverse.card_eq hL
  have hn := neutral_of_supports (w := w) hbase hbal hX hI hT hin hout hcard
  have key : ∀ e : ℤ, (Is.image Fin.val, Cs.image Fin.val) = slotHead cs s t R C e e →
      ∀ (Ln : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (Cn In : Finset (Fin (w + 1))),
        IsPaddedInverse (mulMat w H) Ln Cn In →
        In.image Fin.val = (slotHead cs s t R C e e).1 →
        Cn.image Fin.val = (slotHead cs s t R C e e).2 →
        L = Ln ∧ ∀ a : K⟦X⟧, gaugedHead H a L = gaugedHead H a Ln := by
    intro e hXe Ln Cn In hLn h1 h2
    have hL2 : L = Ln := by
      refine padded_eq_of_flags hL hLn ?_ ?_
      · rw [h1, ← hXe]
      · rw [h2, ← hXe]
    exact ⟨hL2, fun a => by rw [hL2]⟩
  rcases hn with h0 | h1
  · exact ⟨0, Or.inl rfl, h0, key 0 h0⟩
  · exact ⟨1, Or.inr rfl, h1, key 1 h1⟩

end Head

/-- The hypotheses are met by the neutral choice at the case-`a` flags `R = {1, 3}`, `C = {2, 3}`,
`s = 1`, `t = 2`, `w = 3`, with the opposite-read initial cap `I' = ({0}, {0, 2})`. -/
theorem support_instance :
    InsideInitial (slotHead .a 1 2 {1, 3} {2, 3} 0 1) (slotHead .a 1 2 {1, 3} {2, 3} 1 1) ∧
      InsideInitial ({0}, {0, 2}) (turnFlags 3 (slotHead .a 1 2 {1, 3} {2, 3} 1 1)) ∧
      slotHead .a 1 2 {1, 3} {2, 3} 1 0 = turnFlags 3 ({0}, {0, 2}) := by
  have h := capTable_HH (s := 1) (t := 2) (R := {1, 3}) (C := {2, 3}) (by simp) (by simp)
  obtain ⟨h01, h00, h11, h10⟩ := h
  rw [h01, h11, h10]
  refine ⟨?_, ?_, ?_⟩
  · unfold InsideInitial; decide
  · unfold InsideInitial turnFlags; decide
  · unfold turnFlags; decide

end SkewRestorationClock.Compensation
