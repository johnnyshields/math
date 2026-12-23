/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ExamplesCompute
import SkewRibbonCuts.Buffer

/-!
# The worked examples

Formalizes the examples of `shields-2026-skew-ribbon-cuts.tex`: `ex:turn`, `ex:seat`, `ex:pitch`,
`ex:clips`.  Each is a computation on concrete words (`wordCuts`, a word of length `n - 1` has
weight `n`), decided by the kernel (`decide +kernel`) with the births and classes of
`SkewRibbonCuts.ExamplesCompute`; the statements about inventories are `G` or `mult` of the words,
and those about `prop:lift` are `LiftHyp`, `LiftIII`, `LiftI` of `SkewRibbonCuts.Lift`.

* `ex:turn`: `101111, 111101` are half-turns, reversal preserves the gap lengths and moves the four
  of `(1, 4, 2)` from start `1` to `2`; the births are `2, 5`; `H_3` has the parity classes, `H_5`,
  `H_6` are connected; `(2, 1, 4)` is an image of `(1, 4, 2)` for the classes.
* `ex:seat`: the inventory counts at `{2, 2, 5, 6}` are two and one, so the ribbons are not
  Schur-equivalent; the samples, the birth data and the windows of the insertion `(6, 2, 2)`.
* `ex:pitch`: equal inventories, switches `6, 12`, births `2, 3` at spacing `3`, greatest full inner
  weight `3`; at spacing `6` the samples are turns with connected terminal graph, the internal words
  differ, and condition (i) of `prop:lift` fails.
* `ex:clips`: `prop:lift` applies with `d = 2` (samples with the single birth `3`, common inner
  weight `6`); the clips of `W_2(1)` agree and differ from `W_5(0)`, `W_5(5)`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

namespace Examples

/-! ### `ex:turn` -/

/-- The word `101111`. -/
def turnP : Finset ℕ := wordCuts [1, 0, 1, 1, 1, 1]

/-- The word `111101`. -/
def turnQ : Finset ℕ := wordCuts [1, 1, 1, 1, 0, 1]

lemma turnP_eq : turnP = {1, 3, 4, 5, 6} := by decide
lemma turnQ_eq : turnQ = {1, 2, 3, 4, 6} := by decide

theorem turn_halfturns : IsCutSet 7 turnP ∧ IsCutSet 7 turnQ ∧ revCuts 7 turnP = turnQ ∧
    revCuts 7 turnQ = turnP := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Reversing a coarsening is a bijection of the coarsenings of `101111` onto those of `111101`
preserving the multiset of gap lengths. -/
theorem turn_reversal :
    Set.BijOn (revCuts 7) {T | T ⊆ turnP} {T | T ⊆ turnQ} ∧
      ∀ T ⊆ turnP, gaps 7 (revCuts 7 T) = gaps 7 T := by
  have hP : IsCutSet 7 turnP := turn_halfturns.1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro T hT
    rw [← turn_halfturns.2.2.1]
    exact image_subset_image hT
  · intro T hT T' hT' h
    have h1 : IsCutSet 7 T := fun x hx => hP (hT hx)
    have h2 : IsCutSet 7 T' := fun x hx => hP (hT' hx)
    rw [← revCuts_revCuts h1, h, revCuts_revCuts h2]
  · intro T' hT'
    have hQ : IsCutSet 7 turnQ := turn_halfturns.2.1
    have h2 : IsCutSet 7 T' := fun x hx => hQ (hT' hx)
    refine ⟨revCuts 7 T', ?_, revCuts_revCuts h2⟩
    show revCuts 7 T' ⊆ turnP
    rw [← turn_halfturns.2.2.2]
    exact image_subset_image hT'
  · intro T hT
    exact gaps_revCuts 7 T fun x hx => hP (hT hx)

/-- The reversal sends the coarsening `(1, 4, 2)` to `(2, 4, 1)`, moving the four from start `1` to
start `2`. -/
theorem turn_reversal_141 :
    ({1, 5} : Finset ℕ) ⊆ turnP ∧ gaps 7 {1, 5} = {1, 4, 2} ∧ IsGap 7 {1, 5} 1 4 ∧
    revCuts 7 {1, 5} = {2, 6} ∧ ({2, 6} : Finset ℕ) ⊆ turnQ ∧ gaps 7 {2, 6} = {2, 4, 1} ∧
    IsGap 7 {2, 6} 2 4 := by
  refine ⟨?_, by decide, by decide, by decide, ?_, by decide, by decide⟩
  · rw [turnP_eq]; decide
  · rw [turnQ_eq]; decide

/-- The births of `101111, 111101` are `2` and `5`. -/
theorem turn_births : births turnP turnQ 6 = {2, 5} := by
  rw [births_eq_birthsC]
  decide +kernel

/-- `H_3` has the two parity classes. -/
theorem turn_H3 : ∀ a ≤ 3, ∀ b ≤ 3, finest turnP turnQ 3 a b ↔ a % 2 = b % 2 := by
  have h : ∀ a ≤ 3, ∀ b ≤ 3, (b ∈ reachC (birthsC turnP turnQ 3) 3 a ↔ a % 2 = b % 2) := by
    decide +kernel
  intro a ha b hb
  rw [finest_iff_birthsC turnP turnQ ha]
  exact h a ha b hb

/-- `H_5` and `H_6` are connected. -/
theorem turn_H5_H6_connected :
    (∀ a ≤ 5, ∀ b ≤ 5, finest turnP turnQ 5 a b) ∧ (∀ a ≤ 6, ∀ b ≤ 6, finest turnP turnQ 6 a b) := by
  have h5 : ∀ a ≤ 5, ∀ b ≤ 5, b ∈ reachC (birthsC turnP turnQ 5) 5 a := by decide +kernel
  have h6 : ∀ a ≤ 6, ∀ b ≤ 6, b ∈ reachC (birthsC turnP turnQ 6) 6 a := by decide +kernel
  exact ⟨fun a ha b hb => (finest_iff_birthsC turnP turnQ ha b).2 (h5 a ha b hb),
    fun a ha b hb => (finest_iff_birthsC turnP turnQ ha b).2 (h6 a ha b hb)⟩

/-- `(2, 1, 4)` is a possible image of `(1, 4, 2)`: the lengths correspond, the four moves from
start `1` to start `3` in the same class of `H_3`, and the one and the two move within `H_6`, `H_5`
(connected).  The reversal `(2, 4, 1)` puts the four at start `2`, in the other class of `H_3`. -/
theorem turn_image_214 :
    ({2, 3} : Finset ℕ) ⊆ turnQ ∧ gaps 7 {2, 3} = {2, 1, 4} ∧
    IsGap 7 {1, 5} 0 1 ∧ IsGap 7 {1, 5} 1 4 ∧ IsGap 7 {1, 5} 5 2 ∧
    IsGap 7 {2, 3} 2 1 ∧ IsGap 7 {2, 3} 3 4 ∧ IsGap 7 {2, 3} 0 2 ∧
    finest turnP turnQ (7 - 4) 1 3 ∧ finest turnP turnQ (7 - 2) 5 0 ∧
    finest turnP turnQ (7 - 1) 0 2 ∧ ¬ finest turnP turnQ (7 - 4) 1 2 := by
  have h3 := turn_H3
  have h56 := turn_H5_H6_connected
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (h3 1 (by omega) 3 (by omega)).2 (by omega), h56.1 5 (by omega) 0 (by omega),
    h56.2 0 (by omega) 2 (by omega), fun h => ?_⟩
  · rw [turnQ_eq]; decide
  · have := (h3 1 (by omega) 2 (by omega)).1 h
    omega

/-! ### `ex:seat` -/

/-- The word `11001100001010`. -/
def seatF : Finset ℕ := wordCuts [1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 0]

/-- The word `11000100011010`. -/
def seatG : Finset ℕ := wordCuts [1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0]

/-- `F, G` are `10 ∘ 1000` and `01 ∘ 1000` with the bits at `2` and `13` set. -/
theorem seat_words :
    seatF = {1, 2, 5, 6, 11, 13} ∧ seatG = {1, 2, 6, 10, 11, 13} ∧
    seatF = compCuts 3 (wordCuts [1, 0]) 5 (wordCuts [1, 0, 0, 0]) ∪ {2, 13} ∧
    seatG = compCuts 3 (wordCuts [0, 1]) 5 (wordCuts [1, 0, 0, 0]) ∪ {2, 13} ∧
    IsCutSet 15 seatF ∧ IsCutSet 15 seatG := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The whole inventory counts at `{2, 2, 5, 6}` are two and one. -/
theorem seat_counts : mult 15 seatF {2, 2, 5, 6} = 2 ∧ mult 15 seatG {2, 2, 5, 6} = 1 := by
  constructor <;> decide +kernel

/-- `F` and `G` are not Schur-equivalent. -/
theorem seat_not_equivalent : G 15 seatF ≠ G 15 seatG := by
  intro h
  have := mult_eq_of_G_eq (by norm_num) seat_words.2.2.2.2.1 seat_words.2.2.2.2.2 h {2, 2, 5, 6}
  rw [seat_counts.1, seat_counts.2] at this
  omega

/-- The interleaving `(6, 5, 2, 2)` fits both ribbons, `(5, 6, 2, 2)` only `F`. -/
theorem seat_interleavings :
    gaps 15 {6, 11, 13} = {2, 2, 5, 6} ∧ ({6, 11, 13} : Finset ℕ) ⊆ seatF ∧
      ({6, 11, 13} : Finset ℕ) ⊆ seatG ∧
    gaps 15 {5, 11, 13} = {2, 2, 5, 6} ∧ ({5, 11, 13} : Finset ℕ) ⊆ seatF ∧
      ¬ ({5, 11, 13} : Finset ℕ) ⊆ seatG := by
  rw [seat_words.1, seat_words.2.1]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The samples at spacing `5` are the turns `10`, `01`, and `1` is the first birth with
`M_1 = {1}`, `ε_1 = 1`. -/
theorem seat_samples :
    sampleCuts 5 3 seatF = {1} ∧ sampleCuts 5 3 seatG = {2} ∧ revCuts 3 {1} = {2} ∧
    1 ∈ births ({1} : Finset ℕ) {2} 1 ∧
    birthData ({1} : Finset ℕ) {2} 1 = ({1}, 1) := by
  have hb : 1 ∈ births ({1} : Finset ℕ) {2} 1 := by
    rw [births_eq_birthsC]; decide +kernel
  refine ⟨?_, ?_, by decide, hb, ?_⟩
  · rw [seat_words.1]; decide
  · rw [seat_words.2.1]; decide
  · rw [birthData_a hb (by decide)]
    simp

/-- The insertion `(6, 2, 2)`: in the terminal window of `F` (start `5`) the stops `11` and `13` are
cuts; in the initial window of `G` (start `0`) the stops are `6` and `8`, and `8` is not a cut.
Neither other order of `{2, 2, 6}` has both of its stops among the cuts of either window. -/
theorem seat_insertion :
    ({11, 13} : Finset ℕ) ⊆ seatF ∧ 6 ∈ seatG ∧ 8 ∉ seatG ∧
    ¬ ({7, 13} : Finset ℕ) ⊆ seatF ∧ ¬ ({7, 9} : Finset ℕ) ⊆ seatF ∧
    ¬ ({2, 8} : Finset ℕ) ⊆ seatG ∧ ¬ ({2, 4} : Finset ℕ) ⊆ seatG := by
  rw [seat_words.1, seat_words.2.1]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ### `ex:pitch` -/

/-- `01100 ∘ 01`. -/
def pitchF : Finset ℕ := compCuts 6 (wordCuts [0, 1, 1, 0, 0]) 3 (wordCuts [0, 1])

/-- `00110 ∘ 01`. -/
def pitchG : Finset ℕ := compCuts 6 (wordCuts [0, 0, 1, 1, 0]) 3 (wordCuts [0, 1])

theorem pitch_words : pitchF = {2, 5, 6, 8, 9, 11, 14, 17} ∧ pitchG = {2, 5, 8, 9, 11, 12, 14, 17} ∧
    IsCutSet 18 pitchF ∧ IsCutSet 18 pitchG ∧
    revCuts 6 (wordCuts [0, 1, 1, 0, 0]) = wordCuts [0, 0, 1, 1, 0] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The two ribbons have equal inventories. -/
theorem pitch_inventories : G 18 pitchF = G 18 pitchG := by
  apply G_eq_of_gaps
  rw [pitch_words.1, pitch_words.2.1]
  decide +kernel

/-- The switches are `6` and `12`. -/
theorem pitch_switches :
    (Finset.Ioo 0 18).filter (fun i => ¬ (i ∈ pitchF ↔ i ∈ pitchG)) = {6, 12} := by
  rw [pitch_words.1, pitch_words.2.1]
  decide

/-- At spacing `3` the samples have births `2` and `3`; the bit at `3` differs from the bit at `1`. -/
theorem pitch_spacing3_births :
    sampleCuts 3 6 pitchF = {2, 3} ∧ sampleCuts 3 6 pitchG = {3, 4} ∧
    births ({2, 3} : Finset ℕ) {3, 4} 5 = {2, 3} ∧ 3 ∈ sampleCuts 3 6 pitchF ∧
      1 ∉ sampleCuts 3 6 pitchF := by
  have h1 : sampleCuts 3 6 pitchF = {2, 3} := by rw [pitch_words.1]; decide
  have h2 : sampleCuts 3 6 pitchG = {3, 4} := by rw [pitch_words.2.1]; decide
  refine ⟨h1, h2, ?_, by rw [h1]; decide, by rw [h1]; decide⟩
  rw [births_eq_birthsC]
  decide +kernel

lemma pitch_liftHyp3 : LiftHyp 3 6 pitchF pitchG where
  hd := by norm_num
  hn := by norm_num
  hF := pitch_words.2.2.1
  hH := pitch_words.2.2.2.1
  agree := by
    have h : ∀ x < 3 * 6, 0 < x → ¬ 3 ∣ x → (x ∈ pitchF ↔ x ∈ pitchG) := by
      rw [pitch_words.1, pitch_words.2.1]
      decide
    exact fun x hx0 hx1 hnd => h x hx1 hx0 hnd
  inv := by
    have h1 := pitch_spacing3_births.1
    have h2 := pitch_spacing3_births.2.1
    rw [h1, h2]
    apply G_eq_of_gaps
    decide +kernel

/-- The greatest full inner weight is `3`. -/
theorem pitch_inner_weight : commonInnerWeight 18 pitchF pitchG = 3 := by
  have hI := pitch_liftHyp3
  have h1 := pitch_spacing3_births.1
  have h2 := pitch_spacing3_births.2.1
  have hconn : ∀ a ≤ 5, ∀ b ≤ 5, b ∈ reachC (birthsC {2, 3} {3, 4} 5) 5 a := by decide +kernel
  have h3 : LiftIII 3 6 pitchF pitchG := by
    intro a b ha hb hab
    have hZ : ∀ a ≤ 5, ∀ b ≤ 5, internalWord 3 pitchF a = internalWord 3 pitchF b := by
      rw [pitch_words.1]; decide
    exact hZ a ha b hb
  have := commonInnerWeight_lift hI h3
  have hD : commonInnerWeight 6 (sampleCuts 3 6 pitchF) (sampleCuts 3 6 pitchG) = 1 := by
    refine commonInnerWeight_eq_of hI.pos 1 (by norm_num) (by norm_num) ?_ (fun k hk hk' => by omega)
    rw [h1, h2, finest_iff_birthsC _ _ (Nat.zero_le _)]
    exact hconn 0 (by norm_num) 1 (by norm_num)
  rw [hD] at this
  simpa using this

/-- At spacing `6` the samples are the turns `10`, `01` with a connected terminal graph, and the three
internal words are `01001`, `01101`, `01001`. -/
theorem pitch_spacing6 :
    sampleCuts 6 3 pitchF = {1} ∧ sampleCuts 6 3 pitchG = {2} ∧ revCuts 3 {1} = {2} ∧
    births ({1} : Finset ℕ) {2} 2 = {1} ∧
    (∀ a ≤ 2, ∀ b ≤ 2, finest ({1} : Finset ℕ) {2} 2 a b) ∧
    internalWord 6 pitchF 0 = [false, true, false, false, true] ∧
    internalWord 6 pitchF 1 = [false, true, true, false, true] ∧
    internalWord 6 pitchF 2 = [false, true, false, false, true] := by
  have hb : births ({1} : Finset ℕ) {2} 2 = {1} := by
    rw [births_eq_birthsC]; decide +kernel
  refine ⟨?_, ?_, by decide, hb, ?_, ?_, ?_, ?_⟩
  · rw [pitch_words.1]; decide
  · rw [pitch_words.2.1]; decide
  · have h : ∀ a ≤ 2, ∀ b ≤ 2, b ∈ reachC (birthsC {1} {2} 2) 2 a := by decide +kernel
    exact fun a ha b hb => (finest_iff_birthsC _ _ ha b).2 (h a ha b hb)
  all_goals rw [pitch_words.1]; decide

lemma pitch_liftHyp6 : LiftHyp 6 3 pitchF pitchG where
  hd := by norm_num
  hn := by norm_num
  hF := pitch_words.2.2.1
  hH := pitch_words.2.2.2.1
  agree := by
    have h : ∀ x < 6 * 3, 0 < x → ¬ 6 ∣ x → (x ∈ pitchF ↔ x ∈ pitchG) := by
      rw [pitch_words.1, pitch_words.2.1]
      decide
    exact fun x hx0 hx1 hnd => h x hx1 hx0 hnd
  inv := by
    rw [pitch_spacing6.1, pitch_spacing6.2.1]
    apply G_eq_of_gaps
    decide +kernel

/-- The inventories are equal, but condition (i) of `prop:lift` fails at spacing `6`. -/
theorem pitch_lift_fails_spacing6 : G 18 pitchF = G 18 pitchG ∧ ¬ LiftI 6 3 pitchF pitchG := by
  refine ⟨pitch_inventories, fun h => ?_⟩
  have hII := ((lift_equivalent pitch_liftHyp6).1).1 h
  have hmem : 1 ∈ births (sampleCuts 6 3 pitchF) (sampleCuts 6 3 pitchG) (3 - 1) := by
    rw [pitch_spacing6.1, pitch_spacing6.2.1]
    have := pitch_spacing6.2.2.2.1
    rw [this]; decide
  have := hII 1 hmem 0 (by norm_num)
  have hne : internalWord 6 pitchF 0 ≠ internalWord 6 pitchF (0 + 1) := by
    rw [pitch_spacing6.2.2.2.2.2.1, show (0 + 1 : ℕ) = 1 from rfl, pitch_spacing6.2.2.2.2.2.2.1]
    decide
  exact hne this

/-! ### `ex:clips` -/

/-- `110 ∘ 01011`. -/
def clipsF : Finset ℕ := compCuts 4 (wordCuts [1, 1, 0]) 6 (wordCuts [0, 1, 0, 1, 1])

/-- `011 ∘ 01011`. -/
def clipsG : Finset ℕ := compCuts 4 (wordCuts [0, 1, 1]) 6 (wordCuts [0, 1, 0, 1, 1])

/-- The window `W_t(a) = (Z_a, …, Z_{a + n - t - 1})` of the internal words at spacing `d`. -/
def windowList (d n : ℕ) (F : Finset ℕ) (t a : ℕ) : List (List Bool) :=
  (List.range (n - t)).map fun i => internalWord d F (a + i)

theorem clips_words :
    clipsF = {2, 4, 5, 6, 8, 10, 11, 12, 14, 16, 17, 20, 22, 23} ∧
    clipsG = {2, 4, 5, 8, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23} ∧
    IsCutSet 24 clipsF ∧ IsCutSet 24 clipsG ∧
    revCuts 4 (wordCuts [1, 1, 0]) = wordCuts [0, 1, 1] ∧
    sampleCuts 2 12 clipsF = {1, 2, 3, 4, 5, 6, 7, 8, 10, 11} ∧
    sampleCuts 2 12 clipsG = {1, 2, 4, 5, 6, 7, 8, 9, 10, 11} ∧
    revCuts 12 (sampleCuts 2 12 clipsF) = sampleCuts 2 12 clipsG := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma clips_liftHyp : LiftHyp 2 12 clipsF clipsG where
  hd := by norm_num
  hn := by norm_num
  hF := clips_words.2.2.1
  hH := clips_words.2.2.2.1
  agree := by
    have h : ∀ x < 2 * 12, 0 < x → ¬ 2 ∣ x → (x ∈ clipsF ↔ x ∈ clipsG) := by
      rw [clips_words.1, clips_words.2.1]
      decide
    exact fun x hx0 hx1 hnd => h x hx1 hx0 hnd
  inv := by
    rw [← clips_words.2.2.2.2.2.2.2]
    exact (G_revCuts 12 _ (sampleCuts_isCutSet 2 12 clipsF)).symm

/-- The samples have the single birth `3`; the terminal graph has the classes of the residues modulo
`3`; `Z` is constant on them; and the common inner weight is `6`.  The outer words are turns, so
`prop:lift` applies. -/
theorem clips_lift :
    births (sampleCuts 2 12 clipsF) (sampleCuts 2 12 clipsG) 11 = {3} ∧
    LiftIII 2 12 clipsF clipsG ∧ commonInnerWeight 24 clipsF clipsG = 6 := by
  have hI := clips_liftHyp
  have h1 := clips_words.2.2.2.2.2.1
  have h2 := clips_words.2.2.2.2.2.2.1
  have hb : births (sampleCuts 2 12 clipsF) (sampleCuts 2 12 clipsG) 11 = {3} := by
    rw [h1, h2, births_eq_birthsC]; decide +kernel
  have h3 : LiftIII 2 12 clipsF clipsG := by
    intro a b ha hb' hab
    have hab' : b ∈ reachC (birthsC (sampleCuts 2 12 clipsF) (sampleCuts 2 12 clipsG) 11) 11 a :=
      (reach_iff_reachC _ ha b).1 (by rwa [births_eq_birthsC] at hab)
    rw [h1, h2] at hab'
    have hZ : ∀ a ≤ 11, ∀ b ≤ 11, b ∈ reachC (birthsC {1, 2, 3, 4, 5, 6, 7, 8, 10, 11}
        {1, 2, 4, 5, 6, 7, 8, 9, 10, 11} 11) 11 a →
        internalWord 2 clipsF a = internalWord 2 clipsF b := by
      rw [clips_words.1]; decide +kernel
    exact hZ a ha b hb' hab'
  refine ⟨hb, h3, ?_⟩
  have := commonInnerWeight_lift hI h3
  have hD : commonInnerWeight 12 (sampleCuts 2 12 clipsF) (sampleCuts 2 12 clipsG) = 3 := by
    refine commonInnerWeight_eq_of hI.pos 3 (by norm_num) (by norm_num) ?_ ?_
    · rw [h1, h2, finest_iff_birthsC _ _ (Nat.zero_le _)]
      decide +kernel
    · intro k hk hk'
      rw [h1, h2, finest_iff_birthsC _ _ (Nat.zero_le _)]
      have : ∀ k < 3, 0 < k → k ∉ reachC (birthsC {1, 2, 3, 4, 5, 6, 7, 8, 10, 11}
          {1, 2, 4, 5, 6, 7, 8, 9, 10, 11} (12 - 1)) (12 - 1) 0 := by decide +kernel
      exact this k hk' hk
  rw [hD] at this
  simpa using this

/-- Two prefixes `(1), (3)` on `P` and `(1)` on `Q` give `a = 1`, `h = 3`, `c = 1`, total `5`; the
clips of `W_2(1)` at offsets `0` and `3` agree, and their word `0100100` differs from both
`W_5(0) = 0010010` and `W_5(5) = 1001001`. -/
theorem clips_windows :
    1 ∈ sampleCuts 2 12 clipsF ∧ 3 ∈ sampleCuts 2 12 clipsF ∧ 1 ∈ sampleCuts 2 12 clipsG ∧
    (windowList 2 12 clipsF 2 1).take 7 = windowList 2 12 clipsF 5 1 ∧
    (windowList 2 12 clipsF 2 1).drop 3 = windowList 2 12 clipsF 5 4 ∧
    windowList 2 12 clipsF 5 1 = windowList 2 12 clipsF 5 4 ∧
    (windowList 2 12 clipsF 5 0).flatten = [false, false, true, false, false, true, false] ∧
    (windowList 2 12 clipsF 5 5).flatten = [true, false, false, true, false, false, true] ∧
    (windowList 2 12 clipsF 5 1).flatten = [false, true, false, false, true, false, false] ∧
    windowList 2 12 clipsF 5 1 ≠ windowList 2 12 clipsF 5 0 ∧
    windowList 2 12 clipsF 5 1 ≠ windowList 2 12 clipsF 5 5 := by
  rw [clips_words.2.2.2.2.2.1, clips_words.2.2.2.2.2.2.1]
  have hF := clips_words.1
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hF]; unfold windowList; decide)


/-! ### `lem:buffer` on `ex:turn` -/

lemma turn_G : G 7 turnP = G 7 turnQ := by
  rw [← turn_halfturns.2.2.1]
  exact (G_revCuts 7 turnP turn_halfturns.1).symm

/-- `lem:buffer` for `101111, 111101`: at the birth `t = 2` the exterior is `M_2 = {2}` with
`ε_2 = -1`; the contexts of `P` and `Q` are in bijection after removing one context on each side,
and the context `({5}, 0)` of `P` (a gap of length 5 at start `0`, the other gap `2`) is in the
component of `0` and the removed context of `Q` is in the component of `2`.  At `t = 3` and
`M = {1, 2}` the contexts are in bijection, and `({1, 5}, 1)` (the four at start `1`) is one. -/
theorem turn_buffer :
    birthData turnP turnQ 2 = ({2}, -1) ∧
    (∃ x₀ ∈ Buffer.ctxSet 7 turnP 2 {2}, ∃ y₀ ∈ Buffer.ctxSet 7 turnQ 2 {2},
      (∃ B : ((Buffer.ctxSet 7 turnP 2 {2}).erase x₀) ≃ ((Buffer.ctxSet 7 turnQ 2 {2}).erase y₀),
        ∀ x, Reach (births turnP turnQ 1) 2 x.1.2 (B x).1.2) ∧
      Reach (births turnP turnQ 1) 2 0 x₀.2 ∧ Reach (births turnP turnQ 1) 2 2 y₀.2) ∧
    (∃ B : Buffer.ctxSet 7 turnP 3 {1, 2} ≃ Buffer.ctxSet 7 turnQ 3 {1, 2},
      ∀ x, finest turnP turnQ 3 x.1.2 (B x).1.2) ∧
    (({1, 5} : Finset ℕ), 1) ∈ Buffer.ctxSet 7 turnP 3 {1, 2} := by
  have hb : 2 ∈ births turnP turnQ 2 := by
    rw [births_eq_birthsC]; decide +kernel
  have hd : birthData turnP turnQ 2 = ({2}, -1) := by
    rw [birthData_a hb (by rw [turnP_eq, turnQ_eq]; decide), turnP_eq, turnQ_eq]
    simp
  refine ⟨hd, ?_, Buffer.buffer_bijection turn_halfturns.1 turn_halfturns.2.1 turn_G (by norm_num) _, ?_⟩
  · obtain ⟨x₀, hx₀, y₀, hy₀, hB, h⟩ := Buffer.buffer_birth turn_halfturns.1 turn_halfturns.2.1
      turn_G hb (by norm_num)
    rw [hd] at hx₀ hy₀ hB h
    refine ⟨x₀, hx₀, y₀, hy₀, hB, ?_⟩
    rcases h with ⟨h, _⟩ | ⟨_, h1, h2⟩
    · exact absurd h (by norm_num)
    · exact ⟨h1, h2⟩
  · rw [Buffer.mem_ctxSet, turnP_eq]
    exact ⟨by decide, by decide, by decide, by decide⟩

end Examples

end SkewRibbonCuts
