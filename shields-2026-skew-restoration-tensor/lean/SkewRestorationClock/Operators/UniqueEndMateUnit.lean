/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/UniqueEndMateUnit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.UniqueEndMateAll
import SkewRestorationClock.Operators.UniqueEndUnitHint
import SkewRestorationClock.Ribbon.Homog.UnitDrop

/-!
# The loss path of the actual mate at span zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `d = 0`).

`unique_end_loss_mate_unit` is `unique_end_loss_starts_unit` with `hcut`, `hfirst`, `hz0`, `hint`,
`hopp`, `hcomp`, `hcompl` and `TotalDrop` derived on the actual boards, as `unique_end_loss_mate` for
`d > 0`.  The inputs left are the board families (cuts, stationary source blocks, `InclAt`, variations),
`hrow` (every positive block opening at the local position `0` of a head is a unit), `hsrc0` (the top
signature, a unit, occurs once in the pair), `hsrcShape`, `hown`, `huniq`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog PowerSeries Matrix
  Finset

/-- **The single loss on the actual mate at span zero** (the unit color). -/
theorem unique_end_loss_mate_unit {m : ℕ} {CF IF CH IH : Finset (Fin (m + 1))}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (eF : CF ≃ IF) (eH : CH ≃ IH)
    (heF : ∀ c d : CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (heH : ∀ c d : CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eH c : Fin (m + 1)) : ℕ) < ((eH d : Fin (m + 1)) : ℕ))
    (hwH : ∀ c : CH, ((c : Fin (m + 1)) : ℕ) ≤ ((eH c : Fin (m + 1)) : ℕ))
    {w M p : ℕ} (hmM : m = M * p + w) (hM : 2 ≤ M)
    (cF1 : IsCut LF (w + 1)) (cF1' : IsCut (antiT LF) (w + 1))
    (cH1 : IsCut LH (w + 1)) (cH1' : IsCut (antiT LH) (w + 1)) (cHM : IsCut LH (M * p))
    (hsrcShape : ∀ {qf qf' : ℕ} {x x' : ℕ → ℕ}, Enum (startsColor eF 1) qf x →
      Enum (startsColor (turnPair eF) 1) qf' x' → x 0 = 0 → x' 0 = 0 →
      ∃ m₀ : ℕ, m₀ + 1 ≤ qf ∧ x (m₀ + 1) = w ∧
        (∀ j, 1 ≤ j → j ≤ m₀ → x' j + x (m₀ + 1 - j) = w) ∧
        (∀ j, m₀ < j → j ≤ qf' → w < x' j) ∧
        ((startsColor eF 1).filter fun t => t < w + 1).card = m₀ + 1 ∧
        ((startsColor (turnPair eF) 1).filter fun t => t < w + 1).card = m₀)
    (hown : w ∈ startsColor eH 1) (huniq : w ∉ startsColor (turnPair eH) 1)
    (hp1 : 1 ≤ p) (hpm : p ≤ m)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (cutsH : ∀ t, (∃ j, j ≤ M ∧ t = j * p) → IsCut LH t ∧ IsCut LH (t + (w + 1)))
    (cutsK : ∀ t, (∃ j, j ≤ M ∧ t = j * p) → IsCut (antiT LH) t ∧ IsCut (antiT LH) (t + (w + 1)))
    (cutsF : ∀ t, (∃ j, j ≤ M ∧ t = j * p) → IsCut LF t ∧ IsCut LF (t + (w + 1)))
    (cutsG : ∀ t, (∃ j, j ≤ M ∧ t = j * p) → IsCut (antiT LF) t ∧ IsCut (antiT LF) (t + (w + 1)))
    (hstat : ∀ t, (∃ j, 1 ≤ j ∧ j + 1 < M ∧ t = j * p) →
      blk (projOp m LF jtSeries) (t + p) (t + p) (w + 1) = blk (projOp m LF jtSeries) t t (w + 1) ∧
        blk (projOp m (antiT LF) jtSeries) (t + p) (t + p) (w + 1) =
          blk (projOp m (antiT LF) jtSeries) t t (w + 1))
    (hincl : ∀ t, (∃ j, 1 ≤ j ∧ j < M ∧ t = j * p) → ∀ hws : t + (w + 1) ≤ m + 1,
      InclAt CF IF t w hws)
    (hrow : ∀ t, (∃ j, 1 ≤ j ∧ j < M ∧ t = j * p) → ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      blk LH t t (w + 1) 0 y = 0 ∧ blk (antiT LH) t t (w + 1) 0 y = 0 ∧
        blk LF t t (w + 1) 0 y = 0 ∧ blk (antiT LF) t t (w + 1) 0 y = 0)
    (hsrc0 : ∀ j, 1 ≤ j → j < M →
      startInd (startsColor eF 1) p j 0 + startInd (startsColor (turnPair eF) 1) p j 0 = 1) :
    ∀ i < M, ∀ l ∈ Finset.range (w + 1), ¬ (i = M - 1 ∧ l = w) →
      startInd (startsColor eH 1) p (i + 1) l = startInd (startsColor eH 1) p i l := by
  classical
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hwin0 : ∀ j, j ≤ M → j * p + (w + 1) ≤ m + 1 := by
    intro j hj
    have := Nat.mul_le_mul_right p hj
    omega
  have hwin1 : ∀ j, j + 1 ≤ M → j * p + p + (w + 1) ≤ m + 1 := by
    intro j hj
    have := Nat.mul_le_mul_right p hj
    rw [Nat.succ_mul] at this
    omega
  have hpos : ∀ j, 1 ≤ j → 1 ≤ j * p := fun j hj => Nat.mul_pos hj hp1
  have hmul : ∀ j, (j + 1) * p = j * p + p := fun j => by ring
  have I1 : ∃ j, 1 ≤ j ∧ j < M ∧ p = j * p := ⟨1, le_rfl, by omega, (one_mul p).symm⟩
  have sumInt : ∀ j, 1 ≤ j → j < M →
      startInd (startsColor eH 1) p j 0 + startInd (startsColor (turnPair eH) 1) p j 0 = 1 := by
    intro j h1 h2
    have hj : ∃ j', j' ≤ M ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
    have hj' : ∃ j', 1 ≤ j' ∧ j' < M ∧ j * p = j' * p := ⟨j, h1, h2, rfl⟩
    exact start_sum_one_unit heH hwH hH h0H hlastH heF hwF hF h0F hlastF hχ (hwin0 j h2.le)
      (hpos j h1) (cutsH _ hj).1 (cutsH _ hj).2 (cutsK _ hj).1 (cutsK _ hj).2 (cutsF _ hj).1
      (cutsF _ hj).2 (cutsG _ hj).1 (cutsG _ hj).2 cH1 cH1' cF1 cF1' hvar
      (fun y hy => (hrow _ hj' y hy).1) (fun y hy => (hrow _ hj' y hy).2.1)
      (fun y hy => (hrow _ hj' y hy).2.2.1) (fun y hy => (hrow _ hj' y hy).2.2.2) (hsrc0 j h1 h2)
  have hcomp := hcomp_of_sum eH 1 p (by simpa using sumInt 1 le_rfl (by omega))
  have hcompl := hcompl_of_sum eH 1 p sumInt
  have eh : ∀ t, (∃ j, 1 ≤ j ∧ j < M ∧ t = j * p) → ∀ hws : t + (w + 1) ≤ m + 1,
      (∀ j, blk (projOp m LH jtSeries) 0 0 (w + 1) 0 j = 0) ∧
        (∀ j, blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1) 0 j = 0) ∧
        ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
          (blk (projOp m LH jtSeries) t t (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) i j +
            (blk (projOp m (antiT LH) jtSeries) t t (w + 1) -
              blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) i j = 0 := by
    intro t ht hws
    obtain ⟨j, h1, h2, rfl⟩ := ht
    have hj : ∃ j', j' ≤ M ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := hincl _ ⟨j, h1, h2, rfl⟩ hws
    exact enter_hopp hF hH h0F h0H hlastF hlastH hχ hws (cutsF _ hj).1 (cutsF _ hj).2 cF1
      (cutsG _ hj).1 (cutsG _ hj).2 cF1' cH1 cH1' a1 a2 a3 a4
  have hv : ∀ t, (∃ j, 1 ≤ j ∧ j < M ∧ t = j * p) → ∀ hws : t + (w + 1) ≤ m + 1,
      (∀ x y : Fin (w + 1), x.val + 0 < y.val →
        (blk (projOp m LH jtSeries) t t (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1)) x y = 0) ∧
      ∀ x y : Fin (w + 1), x.val + 0 < y.val →
        (blk (projOp m (antiT LH) jtSeries) t t (w + 1) -
          blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1)) x y = 0 := by
    intro t ht hws
    obtain ⟨j, h1, h2, rfl⟩ := ht
    have hj : ∃ j', j' ≤ M ∧ j * p = j' * p := ⟨j, h2.le, rfl⟩
    have hj' : ∃ j', 1 ≤ j' ∧ j' < M ∧ j * p = j' * p := ⟨j, h1, h2, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := hincl _ hj' hws
    exact hvan_first_of_mate_nat heH hwH hH h0H hlastH hF h0F hlastF hχ hws (cutsF _ hj).1
      (cutsF _ hj).2 cF1 (cutsG _ hj).1 (cutsG _ hj).2 cF1' (cutsH _ hj).1 (cutsH _ hj).2 cH1
      (cutsK _ hj).1 (cutsK _ hj).2 cH1' a1 a2 a3 a4 (hpos j h1) hvar (Nat.zero_le w)
      (fun y hy => (hrow _ hj' y hy).1) (fun y hy => (hrow _ hj' y hy).2.1)
  have hwp : p + (w + 1) ≤ m + 1 := by
    have := hwin0 1 (by omega); simpa using this
  have cp : IsCut LH p ∧ IsCut LH (p + (w + 1)) := by
    have := cutsH (1 * p) ⟨1, by omega, rfl⟩; simpa using this
  have cpK : IsCut (antiT LH) p ∧ IsCut (antiT LH) (p + (w + 1)) := by
    have := cutsK (1 * p) ⟨1, by omega, rfl⟩; simpa using this
  have cpF : IsCut LF p ∧ IsCut LF (p + (w + 1)) := by
    have := cutsF (1 * p) ⟨1, by omega, rfl⟩; simpa using this
  have cpG : IsCut (antiT LF) p ∧ IsCut (antiT LF) (p + (w + 1)) := by
    have := cutsG (1 * p) ⟨1, by omega, rfl⟩; simpa using this
  obtain ⟨i1, i2, i3, i4⟩ := hincl p I1 hwp
  have hfirstZ := hfirst_unit_of_mate heH hwH hH h0H hlastH hF h0F hlastF hχ hwp cpF.1 cpF.2
    cF1 cpG.1 cpG.2 cF1' cp.1 cp.2 cH1 cpK.1 cpK.2 cH1' i1 i2 i3 i4 hp1 hvar
    (fun y hy => (hrow p I1 y hy).1) (fun y hy => (hrow p I1 y hy).2.1) hcomp
  have hvan1 := hv p I1 hwp
  have hopp := opp_startInd_unit heH hwH hH h0H hlastH hwp (by simpa using cH1) cp.1 cp.2
    (by simpa using cH1') cpK.1 cpK.2 hvan1.1 hvan1.2 (eh p I1 hwp).2.2
  have hint : ∀ i, 1 ≤ i → i + 1 < M →
      SignPath (Finset.range (w + 1))
        (fun l => startInd (startsColor eH 1) p (i + 1) l - startInd (startsColor eH 1) p i l)
        (2 * startInd (startsColor eH 1) p 1 0 - 1) := by
    intro i h1 h2
    have hA : ∃ j, 1 ≤ j ∧ j < M ∧ i * p = j * p := ⟨i, h1, by omega, rfl⟩
    have hB : ∃ j, 1 ≤ j ∧ j < M ∧ i * p + p = j * p := ⟨i + 1, by omega, h2, (hmul i).symm⟩
    have hA' : ∃ j, j ≤ M ∧ i * p = j * p := ⟨i, by omega, rfl⟩
    have hB' : ∃ j, j ≤ M ∧ i * p + p = j * p := ⟨i + 1, by omega, (hmul i).symm⟩
    have hw1 := hwin1 i (by omega)
    have vA := hv _ hA (hwin0 i (by omega))
    have vB := hv _ hB hw1
    have eA := (eh _ hA (hwin0 i (by omega))).2.2
    have eB := (eh _ hB hw1).2.2
    have st := hstat _ ⟨i, h1, h2, rfl⟩
    exact hint_unit_of_mate heH hwH hH h0H hlastH hF h0F hlastF hχ hw1 hwp
      ⟨cp.1, (cutsH _ hA').1, (cutsH _ hA').2, (cutsH _ hB').1, by
        have := (cutsH _ hB').2; simpa [add_assoc] using this⟩
      ⟨cpK.1, (cutsK _ hA').1, (cutsK _ hA').2, (cutsK _ hB').1, by
        have := (cutsK _ hB').2; simpa [add_assoc] using this⟩
      ⟨cpF.1, (cutsF _ hA').1, (cutsF _ hA').2, (cutsF _ hB').1, by
        have := (cutsF _ hB').2; simpa [add_assoc] using this⟩
      ⟨cpG.1, (cutsG _ hA').1, (cutsG _ hA').2, (cutsG _ hB').1, by
        have := (cutsG _ hB').2; simpa [add_assoc] using this⟩
      cp.2 cpK.2 cp.1 cpK.1 st.1 st.2 hp1 hpm hvar
      (fun x y h => by
        have a := vB.1 x y h; have b' := vA.1 x y h
        simp only [Matrix.sub_apply] at a b' ⊢
        linear_combination a - b')
      (fun x y h => by
        have a := vB.2 x y h; have b' := vA.2 x y h
        simp only [Matrix.sub_apply] at a b' ⊢
        linear_combination a - b')
      (fun x hx y => by
        have a := eB x hx y; have b' := eA x hx y
        simp only [Matrix.sub_apply, Matrix.add_apply] at a b' ⊢
        linear_combination a - b')
      (hopp0_of_sum eH 1 p (sumInt i h1 (by omega)) (sumInt (i + 1) (by omega) h2))
      (fun y hy => (hrow p I1 y hy).1) (fun y hy => (hrow p I1 y hy).2.1) hcomp
  have hcut := hcut_of_cuts heH hwH hH (M := M) (p := p) (fun j hj => (cutsH (j * p) ⟨j, hj, rfl⟩).1)
  obtain ⟨-, -, -, htot⟩ := mate_total_drop_unit hF hH h0F h0H hlastF hlastH hχ eF eH heF hwF heH hwH
    (c := w) (by omega) hmM cF1 cF1' cH1 cH1' cHM hsrcShape hown huniq
  exact unique_end_loss_starts_unit heH hwH p M w hM hmM hcut hfirstZ.1 hfirstZ.2 hint hopp hcomp
    h0H hlastH hown hcompl htot

end SkewRestorationClock.Operators
