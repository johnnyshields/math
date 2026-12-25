/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OneShort.NoDropRawShorterLists

/-! Reversing the actual box coordinate in both directions, off the current step. -/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewGluing
  SkewRestorationClock SkewRestorationClock.Words

/-- The off-step test on an arbitrary integer representative. -/
theorem offset_integer_off_grid_iff {b d : ℕ} (db : d ∣ b) (t : ℤ) :
    ZMod.castHom db (ZMod d) (t : ZMod b) ≠ 0 ↔ ¬(d : ℤ) ∣ t := by
  have e : ZMod.castHom db (ZMod d) (t : ZMod b) = (t : ZMod d) := by simp
  rw [e]
  exact not_congr (ZMod.intCast_zmod_eq_zero_iff_dvd t d)

/-- If the selected cyclic profile reads the same integer profile at the reversed coordinate
`m-i` on every admissible representative, a current-step period of one is exactly a period of
the other.  Both implications retain the exceptional grade `u=H` off the current step. -/
theorem reversed_profile_shift_iff {b d E H : ℕ} [NeZero b] (db : d ∣ b) (dE : d ∣ E)
    {m : ℤ} (dm : (d : ℤ) ∣ m) {F : ℕ → ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (read : ∀ u, 0 < u → u < d → ∀ i : ℤ, (u = H → ¬(d : ℤ) ∣ i) →
      Fu u (i : ZMod b) = F u (m - i)) :
    (∀ u, 0 < u → u < d → ∀ r : ZMod b,
      (u = H → ZMod.castHom db (ZMod d) r ≠ 0) → Fu u (r + E) = Fu u r) ↔
    (∀ u, 0 < u → u < d → ∀ t : ℤ, (u = H → ¬(d : ℤ) ∣ t) →
      F u (t + E) = F u t) := by
  have de : (d : ℤ) ∣ (E : ℤ) := by exact_mod_cast dE
  have off_reverse : ∀ t : ℤ, ¬(d : ℤ) ∣ t → ¬(d : ℤ) ∣ m - t := by
    intro t off v
    apply off
    have z := dm.sub v
    rwa [sub_sub_cancel] at z
  have off_add : ∀ t : ℤ, ¬(d : ℤ) ∣ t → ¬(d : ℤ) ∣ t + E := by
    intro t off v
    apply off
    have z := v.sub de
    rwa [add_sub_cancel_right] at z
  constructor
  · intro cyclic u u0 ud t off
    let i : ℤ := m - t - E
    have oi : u = H → ¬(d : ℤ) ∣ i := fun uh dv => by
      apply off uh
      have z := (dm.sub dv).sub de
      dsimp [i] at z
      convert z using 1
      ring_nf
    have oi' : u = H → ¬(d : ℤ) ∣ i + E := fun uh => off_add i (oi uh)
    have guard : u = H → ZMod.castHom db (ZMod d) (i : ZMod b) ≠ 0 :=
      fun uh => (offset_integer_off_grid_iff db i).2 (oi uh)
    have p := cyclic u u0 ud (i : ZMod b) guard
    have c : ((i : ZMod b) + (E : ZMod b)) = ((i + E : ℤ) : ZMod b) := by push_cast; rfl
    rw [c, read u u0 ud (i + E) oi', read u u0 ud i oi] at p
    dsimp [i] at p
    convert p.symm using 1
    all_goals ring_nf
  · intro integer u u0 ud r off
    let i : ℤ := r.val
    have oi : u = H → ¬(d : ℤ) ∣ i := fun uh => by
      have castR : (((r.val : ℕ) : ℤ) : ZMod b) = r := by simp
      have n : ¬(d : ℤ) ∣ (r.val : ℤ) :=
        (offset_integer_off_grid_iff db _).1 (by simpa only [castR] using off uh)
      intro v
      apply n
      simpa only [i] using v
    have oi' : u = H → ¬(d : ℤ) ∣ i + E := fun uh => off_add i (oi uh)
    have ot : u = H → ¬(d : ℤ) ∣ m - (i + E) := fun uh => off_reverse _ (oi' uh)
    have p := integer u u0 ud (m - (i + E)) ot
    have read0 := read u u0 ud i oi
    have read1 := read u u0 ud (i + E) oi'
    have r0 : (i : ZMod b) = r := by simp only [i, Int.cast_natCast, ZMod.natCast_zmod_val]
    have r1 : ((i + E : ℤ) : ZMod b) = r + E := by push_cast; rw [r0]
    rw [r0] at read0
    rw [r1] at read1
    rw [read1, read0]
    convert p.symm using 1
    all_goals ring_nf

/-- Integer least-shift certificates at divisors of the eventual cyclic step. -/
inductive IntegerOffsetGrowth (F : ℕ → ℤ → HField) (H d b : ℕ) : ℕ → Prop
  | base : IntegerOffsetGrowth F H d b d
  | step {D E : ℕ} (prev : IntegerOffsetGrowth F H d b D) (DE : D ∣ E) (Eb : E ∣ b)
      (keeps : ∀ u, 0 < u → u < D → ∀ t : ℤ, (u = H → ¬(D : ℤ) ∣ t) →
        F u (t + E) = F u t)
      (least : ∀ E', D ∣ E' → E' ∣ b →
        (∀ u, 0 < u → u < D → ∀ t : ℤ, (u = H → ¬(D : ℤ) ∣ t) →
          F u (t + E') = F u t) → E ∣ E') :
      IntegerOffsetGrowth F H d b E

/-- The positive integer chain exported by the actual stable-period induction converts to the
natural divisibility chain used by the cyclic reader, without changing its endpoint. -/
theorem stable_period_chain_to_integer {b d H : ℕ} {F : ℕ → ℤ → HField}
    (chain : FullDiagonal.StablePeriodChain F H d b) :
    IntegerOffsetGrowth F H d b b := by
  have aux : ∀ g : ℤ, FullDiagonal.StablePeriodChain F H d g → g ∣ (b : ℤ) →
      ∃ r : ℕ, (r : ℤ) = g ∧ IntegerOffsetGrowth F H d b r := by
    intro g ch
    induction ch with
    | base =>
      intro gb
      exact ⟨d, rfl, IntegerOffsetGrowth.base⟩
    | @step D E prev E0 DE keeps least ih =>
      intro Eb
      obtain ⟨r, rD, prevNat⟩ := ih (DE.trans Eb)
      let s := E.toNat
      have sE : (s : ℤ) = E := Int.toNat_of_nonneg E0.le
      have rs : r ∣ s := by
        have z : (r : ℤ) ∣ (s : ℤ) := by rw [rD, sE]; exact DE
        exact_mod_cast z
      have sb : s ∣ b := by
        have z : (s : ℤ) ∣ (b : ℤ) := by rw [sE]; exact Eb
        exact_mod_cast z
      refine ⟨s, sE, IntegerOffsetGrowth.step prevNat rs sb ?_ ?_⟩
      · intro u u0 ur t off
        have uD : (u : ℤ) < D := by rw [← rD]; exact_mod_cast ur
        have offD : (u : ℤ) = (H : ℤ) → ¬D ∣ t := by
          intro e div
          have uh : u = H := by exact_mod_cast e
          exact off uh (by simpa only [← rD] using div)
        have eq := keeps u u0 uD t offD
        simpa only [sE] using eq
      · intro v rv vb per
        have Dv : D ∣ (v : ℤ) := by
          rw [← rD]
          exact_mod_cast rv
        have perZ : ∀ u : ℕ, 0 < u → (u : ℤ) < D → ∀ t : ℤ,
            ((u : ℤ) = (H : ℤ) → ¬D ∣ t) → F u (t + v) = F u t := by
          intro u u0 uD t off
          have ur : u < r := by rw [← rD] at uD; exact_mod_cast uD
          apply per u u0 ur t
          intro eq div
          have eqZ : (u : ℤ) = (H : ℤ) := by exact_mod_cast eq
          apply off eqZ
          simpa only [← rD] using div
        have ev : E ∣ (v : ℤ) := least v Dv perZ
        have : (s : ℤ) ∣ (v : ℤ) := by rw [sE]; exact ev
        exact_mod_cast this
  obtain ⟨r, rEq, result⟩ := aux b chain dvd_rfl
  have rb : r = b := by exact_mod_cast rEq
  simpa only [rb] using result

/-- An integer certificate transfers to `OffsetGrowth` on the same cyclic profile, provided
the actual selected profile has been identified with the reversed integer profile at every
admissible representative.  The read hypothesis is an explicit unproduced interface here. -/
theorem integer_growth_to_selected_profile {b d H D : ℕ} [NeZero b] (db : d ∣ b)
    {m : ℤ} (bm : (b : ℤ) ∣ m) {F : ℕ → ℤ → HField} {Fu : ℕ → ZMod b → HField}
    (read : ∀ D, D ∣ b → ∀ u, 0 < u → u < D → ∀ i : ℤ,
      (u = H → ¬(D : ℤ) ∣ i) → Fu u (i : ZMod b) = F u (m - i))
    (growth : IntegerOffsetGrowth F H d b D) :
    D ∣ b ∧ OffsetGrowth Fu H d D := by
  induction growth with
  | base => exact ⟨db, OffsetGrowth.base⟩
  | @step D E prev DE Eb keeps least ih =>
    have dB : (D : ℤ) ∣ (b : ℤ) := by exact_mod_cast ih.1
    have dm : (D : ℤ) ∣ m := dB.trans bm
    have currentRead := read D ih.1
    refine ⟨Eb, OffsetGrowth.step ih.2 DE Eb ?_ ?_⟩
    · exact (reversed_profile_shift_iff ih.1 DE dm currentRead).2 keeps
    · intro E' DE' E'b shifts
      have intShifts := (reversed_profile_shift_iff ih.1 DE' dm currentRead).1 shifts
      exact least E' DE' E'b intShifts

end SkewExistenceAyb.OneShort
