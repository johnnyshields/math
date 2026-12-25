/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingInternal.BoundaryJoin
import SkewExistenceAyb.ClosingInternal.EndsWitnessTwo

/-!
# A joint witness for the inputs with `BoundaryResidues` and `CrossingSpan`

`translateCrossInputs_joint`: `TranslateCrossInputs` holds with `b = 10`, `c = 2`, `d = 5`, the
step `5 → 10`, nonzero lists and distinct windows `199` and `209`.  The individual entries are
periodic up to both ends, so the differences vanish near the windows and `BoundaryResidues` and
`CrossingSpan` hold with nothing to test.
-/

namespace SkewExistenceAyb.ClosingInternal

open SkewExistenceAyb SkewExistenceAyb.Placements SkewExistenceAyb.Slab SkewGluing
  SkewRestorationClock.Words SkewExistenceAyb.LastColumn Finset

open private upper from SkewExistenceAyb.ClosingInternal.Joint
open private ribbon_two domains_two from SkewExistenceAyb.ClosingInternal.EndsWitnessTwo

set_option maxRecDepth 4000 in
/-- **All the inputs with `BoundaryResidues` and `CrossingSpan` hold together.** -/
theorem translateCrossInputs_joint :
    ∃ (F G : Diagram) (h : Coequal F G 402)
      (hreach : ∀ i j, i + j + 0 < 402 → SkewExistenceAyb.ent h.xM i j = 0)
      (Q : ℕ → ZMod 10 → HField),
      TranslateCrossInputs h hreach 10 2 5 1 1 199 Q ∧ IsSucc 2 0 Q 5 10 ∧ Q 1 2 ≠ Q 1 7 := by
  obtain ⟨F, RF, RG, h, hr, RF2, Q, lists, succ, ne, letters, reads, reads', CF, CG, free, free'⟩ :=
    ribbon_two 402 (by omega) (by decide)
  have nested : NestedUpper h 10 2 5 (atPos Q) := by
    intro D _ y T _ yl _ moved
    have vanish : ∀ x, x + T ≤ 402 → 0 < T → cI h x (x + T) = 0 := fun x le T0 =>
      cM_eq_zero_of_cut h.left h.span_left (c := x) (i := x) (j := x + T)
        (RF.cut x (by omega)) le_rfl (by omega) le
    have T0 : 0 < T := by omega
    exact absurd ((vanish y (by omega) T0).trans (vanish (y + 10) (by omega) T0).symm) moved
  have zero : ∀ i j : ℤ, -150 ≤ i → i ≤ 170 → i - 20 ≤ j →
      winDiff h h hr hr 199 (199 + 1 * 10) i j = 0 := by
    intro i j lo hi ij
    unfold winDiff
    by_cases up : i < j
    · rw [upper h hr RF.cut _ _ (by omega), upper h hr RF.cut _ _ (by omega), sub_self]
    obtain ⟨x, hx⟩ : ∃ x : ℕ, ((199 : ℕ) : ℤ) + 1 + i = x := ⟨(200 + i).toNat, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℕ, ((199 : ℕ) : ℤ) + 1 + j = y := ⟨(200 + j).toNat, by omega⟩
    have hx' : (((199 + 1 * 10 : ℕ)) : ℤ) + 1 + i = (x + 10 : ℕ) := by omega
    have hy' : (((199 + 1 * 10 : ℕ)) : ℤ) + 1 + j = (y + 10 : ℕ) := by omega
    have at_ : ∀ x y : ℕ, y ≤ x → x ≤ 402 →
        (h.board 0 hr).ent (x : ℕ) (y : ℕ) = kappa RF RG x (x - y) := by
      intro x y yx xl
      change cint (SkewExistenceAyb.ent (cM h.left h.span_left)) _ ((402 : ℕ) - (y : ℤ)) = _
      unfold cint
      rw [ite_eq_left (by omega), Int.toNat_natCast,
        show (((402 : ℕ) : ℤ) - (y : ℤ)).toNat = 402 - (x - (x - y)) by omega]
      exact CF x (x - y) (by omega) xl
    rw [hx, hy, hx', hy', at_ x y (by omega) (by omega), at_ (x + 10) (y + 10) (by omega)
      (by omega), show x + 10 - (y + 10) = x - y by omega, sub_eq_zero]
    refine kappa_periodic RF RG ?_ (by omega) (by omega) (by omega) (by omega)
    push_cast
    rw [show (10 : ZMod 10) = 0 by decide, add_zero]
  have zeroT : ∀ i j : ℤ, -150 ≤ 12 - j → 12 - j ≤ 170 → (12 - j) - 20 ≤ 12 - i →
      turned (2 + 1 * 10) (winDiff h h hr hr 199 (199 + 1 * 10)) i j = 0 :=
    fun i j a b c => zero _ _ a b c
  have collar : ∀ i : ℤ, Near 10 1 i → -80 ≤ i ∧ i < 90 := by
    intro i hi
    unfold Near at hi
    omega
  have head : ∀ z : ℤ, IsHead 10 1 z → -80 ≤ z ∧ z < 90 := by
    intro z hz
    have a := hz.2.1
    have b := hz.2.2
    omega
  have RGc : ∀ y < 402, IsCut (SkewGluing.rotate F) y := RG.cut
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
  refine ⟨domains_two 402 (by decide) h hr Q 199 (199 + 1 * 10) _ RF.cut reads (by omega)
      (by omega) (by omega) (by omega),
    domains_two 402 (by decide) h.rot (reach_rot hr) _ _ _ _ RGc reads' (by omega)
      (by omega) (by omega) (by omega),
    fun u hu _ _ => free u hu, fun u hu _ _ => free' u hu,
    fun le => by omega, fun _ => ⟨by omega,
      domains_two 402 (by decide) h hr Q _ _ _ RF.cut reads (by omega) (by omega) (by omega)
        (by omega),
      domains_two 402 (by decide) h.rot (reach_rot hr) _ _ _ _ RGc reads' (by omega)
        (by omega) (by omega) (by omega), ?_, ?_, ?_⟩⟩
  · intro Δ which z hz k g u _ kD uk g1 gD ne'
    have := head z hz
    refine absurd ?_ ne'
    rcases which with rfl | rfl
    · exact zero _ _ (by omega) (by omega) (by omega)
    · exact zeroT _ _ (by omega) (by omega) (by omega)
  · intro z hz α β _ aD bc ne'
    have := head z hz
    exact absurd (zero _ _ (by omega) (by omega) (by omega)) ne'
  · intro z hz α β _ aD bc ne'
    have := head z hz
    exact absurd (zeroT _ _ (by omega) (by omega) (by omega)) ne'

end SkewExistenceAyb.ClosingInternal
