/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.TranslatesEnds
import SkewExistenceAyb.ClosingInternal.Joint
import Batteries.Tactic.OpenPrivate

/-!
# A joint witness for the inputs of the comparisons without the boundary contacts

`translateEndInputs_joint` and `endInputs_joint`: `TranslateEndInputs` and `EndInputs` hold with
a step `5 → 10`, nonzero lists and distinct windows `99` and `109`.  The difference vanishes near
the windows.  Here `c = 0`, so the branch `c < D` is the one tested: the comparisons with the
initial head are not asked.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words Finset

open private upper ribbon_data ribbon_domains from SkewExistenceAyb.ClosingInternal.Joint

set_option maxRecDepth 4000 in
/-- **All the inputs of the comparisons of two translates, without the opening row or the closing
column, hold together**, with a step of the growth, nonzero lists and distinct windows. -/
theorem translateEndInputs_joint :
    ∃ (F G : Diagram) (h : Coequal F G 300)
      (hreach : ∀ i j, i + j + 0 < 300 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      TranslateEndInputs h hreach 10 0 5 1 1 99 Q ∧ IsSucc 0 0 Q 5 10 ∧ Q 1 2 ≠ Q 1 7 := by
  obtain ⟨F, RF, RG, h, hr, Q, lists, succ, ne, letters, reads, reads', CF⟩ :=
    ribbon_data 300 (by omega) (by decide)
  have nested : NestedUpper h 10 0 5 (atPos Q) := by
    intro D _ y T _ yl _ moved
    have vanish : ∀ x, x + T ≤ 300 → cI h x (x + T) = 0 := fun x le =>
      cM_eq_zero_of_cut h.left h.span_left (c := x) (i := x) (j := x + T)
        (RF.cut x (by omega)) le_rfl (by omega) le
    exact absurd ((vanish y (by omega)).trans (vanish (y + 10) (by omega)).symm) moved
  have zero : ∀ i j : ℤ, -80 ≤ i → i ≤ 100 → i - 20 ≤ j →
      winDiff h h hr hr 99 (99 + 1 * 10) i j = 0 := by
    intro i j lo hi ij
    unfold winDiff
    by_cases up : i < j
    · rw [upper h hr RF.cut _ _ (by omega), upper h hr RF.cut _ _ (by omega), sub_self]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, ((99 : ℕ) : ℤ) + 1 + i = x := ⟨(100 + i).toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, ((99 : ℕ) : ℤ) + 1 + j = y := ⟨(100 + j).toNat, by omega⟩
    have hx' : (((99 + 1 * 10 : ℕ)) : ℤ) + 1 + i = (x + 10 : ℕ) := by omega
    have hy' : (((99 + 1 * 10 : ℕ)) : ℤ) + 1 + j = (y + 10 : ℕ) := by omega
    have at_ : ∀ x y : ℕ, y ≤ x → x ≤ 300 →
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kappa RF RG x (x - y) := by
      intro x y yx xl
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((300 : ℕ) - (y : ℤ)) = _
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show (((300 : ℕ) : ℤ) - (y : ℤ)).toNat = 300 - (x - (x - y)) by omega]
      exact CF x (x - y) (by omega) xl
    rw [hx, hy, hx', hy', at_ x y (by omega) (by omega), at_ (x + 10) (y + 10) (by omega)
      (by omega), show x + 10 - (y + 10) = x - y by omega, sub_eq_zero]
    refine kappa_periodic RF RG ?_ (by omega) (by omega) (by omega) (by omega)
    push_cast
    rw [show (10 : ZMod 10) = 0 by decide, add_zero]
  have zeroT : ∀ i j : ℤ, -80 ≤ 10 - j → 10 - j ≤ 100 → (10 - j) - 20 ≤ 10 - i →
      turned (0 + 1 * 10) (winDiff h h hr hr 99 (99 + 1 * 10)) i j = 0 :=
    fun i j a b c => zero _ _ a b c
  have collar : ∀ i : ℤ, Near 10 1 i → -80 ≤ i ∧ i < 90 := by
    intro i hi
    unfold Near at hi
    omega
  refine ⟨F, _, h, hr, Q, ⟨lists, by omega, .succ .base succ, letters, by decide, nested,
    by omega, by omega, fun i j ni r ne' => ?_, fun i j ni hin _ ne' => ?_,
    fun D D' hD _ ltD _ => ?_⟩, succ, ne⟩
  · have := collar i ni
    exact absurd (zero i j (by omega) (by omega) (by omega)) ne'
  · have := collar i ni
    have := hin.1
    exact absurd (zero i j (by omega) (by omega) (by omega)) ne'
  obtain ⟨d5, d10⟩ := hD.dvd (show 5 ∣ 10 by decide)
  have D5 : D = 5 := by
    obtain ⟨k, hk⟩ := d5
    have : k = 1 := by
      have := Nat.pos_of_dvd_of_pos d10 (by omega)
      omega
    omega
  subst D5
  refine ⟨ribbon_domains 300 (by decide) h hr Q 99 (99 + 1 * 10) _ RF.cut reads (by omega)
      (by omega) (by omega) (by omega),
    ribbon_domains 300 (by decide) h.rot (reach_rot hr) _ _ _ _ RG.cut reads' (by omega)
      (by omega) (by omega) (by omega),
    fun u hu u0 z => ?_, fun u hu u0 z => ?_, fun le => by omega,
    fun _ => ⟨fun i j ni i0 iD lo hi => ?_, fun i j ni i0 iD lo hi => ?_⟩,
    fun i j ni _ p q => ?_, fun i j ni _ p q => ?_⟩
  · have z' : ((u : ℕ) : ZMod 10) = 0 := by simpa using z
    rw [ZMod.natCast_eq_zero_iff] at z'
    have := Nat.le_of_dvd u0 z'
    omega
  · have z' : ((u : ℕ) : ZMod 10) = 0 := by simpa using z
    rw [ZMod.natCast_eq_zero_iff] at z'
    have := Nat.le_of_dvd u0 z'
    omega
  · have := collar i ni
    exact zero _ _ (by omega) (by omega) (by omega)
  · have := collar i ni
    exact zeroT _ _ (by omega) (by omega) (by omega)
  · have := collar i ni
    exact zero _ _ (by omega) (by omega) (by omega)
  · have := collar i ni
    exact zeroT _ _ (by omega) (by omega) (by omega)

/-- **All of `EndInputs` holds together**, with a step of the growth and nonzero lists. -/
theorem endInputs_joint :
    ∃ (F G : Diagram) (h : Coequal F G 300)
      (hreach : ∀ i j, i + j + 0 < 300 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      EndInputs h h hreach hreach 10 0 5 1 99 (99 + 1 * 10) Q ∧ IsSucc 0 0 Q 5 10
        ∧ Q 1 2 ≠ Q 1 7 := by
  obtain ⟨F, G, h, hr, Q, I, succ, ne⟩ := translateEndInputs_joint
  exact ⟨F, G, h, hr, Q, endInputs_of_translates I, succ, ne⟩

end SkewExistenceAyb.ClosingInternal
