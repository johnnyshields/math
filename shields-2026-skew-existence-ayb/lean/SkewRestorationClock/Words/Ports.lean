/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Ports.lean (the cited two-slot proposition)
import SkewGluing.Decoder
import SkewRestorationClock.Words.Decode

/-!
# The variable slots of a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `eq:ports`).

For a legal marked inner `ω` of pitch `p`, width `w` and phases `(s, t)` (those of the middle
tails; `(0, 0)` for the empty mark), and a connected outer `A` of span `M`, the composite
`P = A ∘_ω E` has span `M p + w`, and for every `0 ≤ j ≤ M`:

* `compose_ports_words`: the two variable slots of the block `j` read the outer words
  `x_j = X_A(j)`, `y_j = Y_A(j)` as in the table `eq:ports`: HH (case a) `X_s = x_j`,
  `Y_t = y_j`; VV (case b) `X_t = 1 - y_j`, `Y_s = 1 - x_j`; HV (case c) `X_s = x_j`,
  `X_t = 1 - y_j`; VH (case d) `Y_t = y_j`, `Y_s = 1 - x_j`; the empty mark is case a at
  phases `(0, 0)`.  The variable positions are those of `portSlots`
  (`portSlots_eq_holes`).
* `fixed_slots_delta`: the sum of `Y - X` over the fixed slots of a full period, the window of
  the block `1 ≤ j ≤ M`, is `Δ = portDelta ω.case`, which is `0, 0, 1, -1` for HH, VV, HV, VH.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The equations of the table `eq:ports` for the attachment case `cs`, the words `(X, Y)` of the
composite at the block `j` of a mark of period `p` and phases `(s, t)`, and the outer bits
`(x, y)`. -/
def PortEquations (cs : AttachCase) (X Y : ℕ → ℤ) (p s t j : ℕ) (x y : ℤ) : Prop :=
  match cs with
  | .a => X (j * p + s) = x ∧ Y (j * p + t) = y
  | .b => X (j * p + t) = 1 - y ∧ Y (j * p + s) = 1 - x
  | .c => X (j * p + s) = x ∧ X (j * p + t) = 1 - y
  | .d => Y (j * p + t) = y ∧ Y (j * p + s) = 1 - x

/-- The column `Δ` of the table `eq:ports`. -/
def portDelta : AttachCase → ℤ
  | .a => 0
  | .b => 0
  | .c => 1
  | .d => -1

theorem portDelta_eq (cs : AttachCase) : portDelta cs = - caseCharge cs := by cases cs <;> rfl

/-- The variable positions of the table, as labeled residues, are the holes of the gluing
development: `(Y, r)` for `r ∈ holesA`, `(X, r)` for `r ∈ holesB`. -/
theorem portSlots_eq_holes (cs : AttachCase) (s t : ℕ) :
    portSlots cs s t = (holesB cs s t).image (fun r => (Label.X, r.toNat)) ∪
      (holesA cs s t).image (fun r => (Label.Y, r.toNat)) := by
  cases cs <;> ext ⟨ℓ, r⟩ <;> simp [portSlots, holesA, holesB]
  all_goals tauto

variable {ω : MarkedInner} {A : Diagram} {p : ℕ}

/-- **`eq:ports`.**  The variable slots of the block `j` of the composite read the outer words. -/
theorem compose_ports_words (hω : ω.IsLegal) (hp : ω.period = p) {s t : ℕ}
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) {j : ℕ} (hj : j ≤ span A) :
    PortEquations ω.case (wordX (ω.compose A)) (wordY (ω.compose A)) p s t j
      (wordX A j) (wordY A j) := by
  have hC := hω.isConnectedSkew_compose hA
  have hspan := MarkedInner.span_compose hA hω
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, -, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hsp : span (ω.compose A) = span A * p + ω.width := by
    have : (span (ω.compose A) : ℤ) = span A * p + ω.width := by rw [← hp]; exact hspan
    exact_mod_cast this
  have hwZ : (ω.widthZ : ℤ) = (ω.width : ℤ) := rfl
  have hjp : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have hbs : j * p + s ≤ span (ω.compose A) := by
    have : (s : ℤ) ≤ ω.width := by rw [← hwZ]; exact hs1
    have : s ≤ ω.width := by exact_mod_cast this
    omega
  have hbt : j * p + t ≤ span (ω.compose A) := by
    have : (t : ℤ) ≤ ω.width := by rw [← hwZ]; exact ht1
    have : t ≤ ω.width := by exact_mod_cast this
    omega
  have key := MarkedInner.IsLegal.compose_ports hω (s := (s : ℤ)) (t := (t : ℤ)) hph hA
    (j : ℤ) (by positivity) (by exact_mod_cast hj)
  rw [hp] at key
  unfold PortEquations
  have e1 : ((j : ℤ) * p + s : ℤ) = ((j * p + s : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((j : ℤ) * p + t : ℤ) = ((j * p + t : ℕ) : ℤ) := by push_cast; ring
  have hjA := (Xw_eq_wordX hA hj).symm
  have hjA' := (Yw_eq_wordY hA hj).symm
  cases hc : ω.case
  all_goals simp only [hc, portDecode, e1, e2, Prod.mk.injEq] at key ⊢
  all_goals simp only [Xw_eq_wordX hC hbs, Xw_eq_wordX hC hbt, Yw_eq_wordY hC hbs,
    Yw_eq_wordY hC hbt, ← hjA, ← hjA'] at key
  all_goals exact ⟨by omega, by omega⟩

/-- **The column `Δ` of `eq:ports`.**  In the window `[(j - 1) f + a + 1, j f + a]` of the block
`1 ≤ j ≤ M` (one full period, `f = p`, `a = w`) the sum of `Y - X` over the fixed slots, those
whose residue is not a variable slot, is `Δ`: `0` for HH and VV, `1` for HV, `-1` for VH, and `0`
for the empty overlap. -/
theorem fixed_slots_delta (hω : ω.IsLegal) (hf : 2 ≤ ω.period) {s t : ℤ}
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) {j : ℤ} (hj1 : 1 ≤ j)
    (hjm : j ≤ (span A : ℤ)) :
    ∑ i ∈ Finset.Icc (blkLo ω.period ω.widthZ j) (j * ω.period + ω.widthZ),
      ((if i % ω.period ∈ holesA ω.case s t then 0 else Yw (ω.compose A) i) -
        (if i % ω.period ∈ holesB ω.case s t then 0 else Xw (ω.compose A) i)) =
      portDelta ω.case := by
  obtain ⟨-, hsA, hsB, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hf0 : 0 < ω.period := by omega
  have hb := blkLo_bounds (f := ω.period) (a := ω.widthZ) (j := j) (by omega) hf0 hwp hw0
  have hblk := blk_sum (ω.compose A) (f := ω.period) (a := ω.widthZ) (j := j) (by omega) hf0 hw0
  rw [MarkedInner.blk_compose hω hf hA (by omega) hjm] at hblk
  have hmodr : ∀ r : ℤ, 0 ≤ r → r ≤ ω.widthZ → (j * ω.period + r) % ω.period = r := by
    intro r h1 h2
    rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 (by omega)]
  have hsplit : ∀ i, Yw (ω.compose A) i - Xw (ω.compose A) i =
      ((if i % ω.period ∈ holesA ω.case s t then 0 else Yw (ω.compose A) i) -
        (if i % ω.period ∈ holesB ω.case s t then 0 else Xw (ω.compose A) i)) +
      (if i % ω.period ∈ holesA ω.case s t then Yw (ω.compose A) i else 0) -
      (if i % ω.period ∈ holesB ω.case s t then Xw (ω.compose A) i else 0) := by
    intro i; split_ifs <;> ring
  have sA := sum_block (g := fun i => if i % ω.period ∈ holesA ω.case s t then
      Yw (ω.compose A) i else 0) (f := ω.period) (a := ω.widthZ) (j := j) hsA hwp hb.1 hb.2.1
    (fun i _ _ h => by simp only [h, ↓reduceIte]) hf0
  have sB := sum_block (g := fun i => if i % ω.period ∈ holesB ω.case s t then
      Xw (ω.compose A) i else 0) (f := ω.period) (a := ω.widthZ) (j := j) hsB hwp hb.1 hb.2.1
    (fun i _ _ h => by simp only [h, ↓reduceIte]) hf0
  have sA' : ∑ r ∈ holesA ω.case s t, (if (j * ω.period + r) % ω.period ∈ holesA ω.case s t then
      Yw (ω.compose A) (j * ω.period + r) else 0) =
      ∑ r ∈ holesA ω.case s t, Yw (ω.compose A) (j * ω.period + r) :=
    Finset.sum_congr rfl fun r hr => by
      have := hsA r hr
      simp only [hmodr r this.1 this.2, hr, ↓reduceIte]
  have sB' : ∑ r ∈ holesB ω.case s t, (if (j * ω.period + r) % ω.period ∈ holesB ω.case s t then
      Xw (ω.compose A) (j * ω.period + r) else 0) =
      ∑ r ∈ holesB ω.case s t, Xw (ω.compose A) (j * ω.period + r) :=
    Finset.sum_congr rfl fun r hr => by
      have := hsB r hr
      simp only [hmodr r this.1 this.2, hr, ↓reduceIte]
  have hvs := varSum_eq ω.case s t ω.period (ω.compose A) j hmix
  have hpd := MarkedInner.IsLegal.compose_ports hω hph hA j (by omega) hjm
  rw [hpd] at hvs
  unfold varSum at hvs
  simp only [hsplit] at hblk
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sA, sB, sA', sB'] at hblk
  rw [portDelta_eq]
  simp only at hvs
  linarith

/-! ## Non-vacuity

The domino with the marked inner of the chart figure (pitch `3`, width `2`) satisfies the
hypotheses of `compose_ports_words` and `fixed_slots_delta`. -/

example : ∃ s t : ℕ, (chartFigureInner.HasPhases s t) ∧
    ∀ j : ℕ, j ≤ span domino →
      PortEquations chartFigureInner.case
        (wordX (MarkedInner.compose domino chartFigureInner))
        (wordY (MarkedInner.compose domino chartFigureInner)) 3 s t j (wordX domino j)
        (wordY domino j) := by
  have hleg : chartFigureInner.IsLegal := by decide
  have hD : IsConnectedSkew domino := by decide +kernel
  have hper : chartFigureInner.period = (3 : ℕ) := by decide +kernel
  obtain ⟨s, t, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hleg
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hleg hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact ⟨s', t', hph, fun j hj => compose_ports_words hleg hper hph hD hj⟩

end SkewRestorationClock.Words
