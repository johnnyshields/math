/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Chronological.Hop
import SkewParityWord.Compound.Forward

/-!
# Chronological departure colors

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Chronological departure colors»
(`thm:chronological-periods`): for a positive integer `d`, each hop of the particle model is
colored by its departure slot modulo `2d`, and `colorCount d F w` is the number
`C_D^{(d)}(w)` of complete histories of the target of `F` whose chronological word of colors is
`w`.

* `colorCount_one`: for `d = 1` the two colors are the parities of the departure slot,
  and `colorCount` is the parity-word character `FlagPair.C`.
* `colorCount_le`: coloring refines the parity word, so a colored count never exceeds
  the count of the underlying parity word.
* `exists_colorCount_pos`: a target is reached by some colored word.

Sorry-free.
-/

namespace SkewCoframeRigidity.Chronological

open SkewParityWord Finset

/-- The class of slots whose departure residue modulo `2d` is the color `c`. -/
def colorClass (d : ℕ) (c : Fin (2 * d)) : SlotClass := fun s ↦ decide (s % (2 * d) = c.1)

/-- `C_D^{(d)}(w)`: the number of complete histories from the ground state to the target of `F`
whose chronological word of departure colors modulo `2d` is `w`. -/
def colorCount {N r : ℕ} (d : ℕ) (F : FlagPair N r) (w : List (Fin (2 * d))) : ℕ :=
  histCountB (w.map (colorClass d)) (ground N) F.target

/-- The parity letter of a color: even residues record `O`, odd residues `E`. -/
def letterOfColor (d : ℕ) (c : Fin (2 * d)) : Letter := if c.1 % 2 = 0 then Letter.O else Letter.E

/-- The color of a parity letter for `d = 1`. -/
def colorOfLetter : Letter → Fin (2 * 1)
  | Letter.O => 0
  | Letter.E => 1

/-- Every color class lies in the parity class of its residue. -/
theorem colorClass_le_letterClass (d : ℕ) (c : Fin (2 * d)) (s : ℕ)
    (h : colorClass d c s = true) : letterClass (letterOfColor d c) s = true := by
  simp only [colorClass, decide_eq_true_eq] at h
  simp only [letterClass, letterOfColor, letterOf]
  have h2 : s % 2 = c.1 % 2 := by
    rw [← h]
    exact (Nat.mod_mod_of_dvd s (Dvd.intro d rfl)).symm
  split_ifs <;> simp_all

/-- Enlarging every class along a list of classes enlarges the history count, for words mapped
through two class assignments. -/
theorem histCountB_map_mono {ι : Type*} (u v : ι → SlotClass)
    (huv : ∀ i s, u i s = true → v i s = true) (w : List ι) (S T : Finset ℕ) :
    histCountB (w.map u) S T ≤ histCountB (w.map v) S T :=
  histCountB_mono (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
    (List.forall₂_same.2 fun i _ s hs ↦ huv i s hs))) S T

variable {N r : ℕ}

/-- Coloring refines the parity word: a colored count is at most the count of its parity
word. -/
theorem colorCount_le (d : ℕ) (F : FlagPair N r) (w : List (Fin (2 * d))) :
    colorCount d F w ≤ F.C (w.map (letterOfColor d)) := by
  unfold colorCount FlagPair.C
  rw [← histCountB_letter, List.map_map]
  exact histCountB_map_mono (colorClass d) (letterClass ∘ letterOfColor d)
    (fun i s h ↦ colorClass_le_letterClass d i s h) w _ _

/-- For `d = 1` the two colors are the parities of the departure slot: the colored count of a
word of colors is the parity-word character of the word of the corresponding letters. -/
theorem colorCount_one (F : FlagPair N r) (w : List Letter) :
    colorCount 1 F (w.map colorOfLetter) = F.C w := by
  unfold colorCount FlagPair.C
  rw [← histCountB_letter, List.map_map]
  congr 2
  funext c
  funext s
  cases c <;> simp [colorClass, colorOfLetter, letterClass, letterOf]

theorem colorOfLetter_letterOfColor (c : Fin (2 * 1)) :
    colorOfLetter (letterOfColor 1 c) = c := by
  obtain ⟨c, hc⟩ := c
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-- For `d = 1` equality of all colored counts is equality of all parity-word counts: the two
departure residues give the original parity words. -/
theorem colorCount_one_iff (F F' : FlagPair N r) :
    (∀ w, colorCount 1 F w = colorCount 1 F' w) ↔ ∀ w, F.C w = F'.C w := by
  constructor
  · intro h w
    rw [← colorCount_one, ← colorCount_one, h]
  · intro h w
    have hw : w = (w.map (letterOfColor 1)).map colorOfLetter := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id w]
      congr 1
      funext c
      exact (colorOfLetter_letterOfColor c).symm
    rw [hw, colorCount_one, colorCount_one, h]

/-- Any parity history can be colored: if a parity word reaches `T` from `S`, some word of colors
does. -/
theorem exists_color_word {d : ℕ} (hd : 0 < d) (w : List Letter) (S T : Finset ℕ)
    (h : 0 < histCount w S T) : ∃ v : List (Fin (2 * d)),
      0 < histCountB (v.map (colorClass d)) S T := by
  induction w generalizing S with
  | nil => exact ⟨[], by simpa [histCountB, histCount] using h⟩
  | cons c w ih =>
    simp only [histCount] at h
    obtain ⟨s, hs, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    obtain ⟨v, hv⟩ := ih (hop S s) (Nat.pos_of_ne_zero hpos)
    have hs' := (Finset.mem_filter.1 hs).1
    refine ⟨(⟨s % (2 * d), Nat.mod_lt _ (by omega)⟩ : Fin (2 * d)) :: v, ?_⟩
    simp only [List.map_cons, histCountB]
    refine lt_of_lt_of_le hv (Finset.single_le_sum (f := fun s ↦ histCountB (v.map (colorClass d))
      (hop S s) T) (fun _ _ ↦ Nat.zero_le _) (a := s) ?_)
    simp [hs', colorClass]

/-- A target is reached by some colored word. -/
theorem exists_colorCount_pos {d : ℕ} (hd : 0 < d) (F : FlagPair N r) :
    ∃ w, 0 < colorCount d F w := by
  obtain ⟨w, hw⟩ := F.exists_hist
  exact exists_color_word hd w _ _ hw

end SkewCoframeRigidity.Chronological
