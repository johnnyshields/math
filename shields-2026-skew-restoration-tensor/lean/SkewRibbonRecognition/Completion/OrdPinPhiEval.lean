-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinPhiEval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinPhiEval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinPhiEval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinPhiPos
import SkewRibbonRecognition.Completion.LineDeckOppAnti
import SkewRibbonRecognition.Cofaces.TwoCopyOrdinary

/-!
# The low positions of the antitranspose

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: for an ordinary finer `J`
with phases `(s, t)`, the low numerator positions of the antitranspose (the missing rows `k ≤ v` of
`J†`) are the present columns `k ≤ v` of `J`: the low denominator positions other than `t`, and
the normalized column `t` itself.  This is the position bookkeeping behind the coefficientwise
identity `P†(z) = (-1)^s G(-z) / R_0` under the coordinate homomorphism.

* `lowPPositions_anti`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

variable {L : LandingData}

theorem lowPPositions_anti (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) :
    lowPPositions (L.anti hW) = insert t (lowGPositions L t) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ :=
    ordWords hl hW hca hph
  have hE : (L.anti hW).μ.E = antitranspose L.μ.E := rfl
  have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
  have hY : ∀ y : ℤ, y ∈ betaY L.μ.E ↔ 0 ≤ y ∧ y < L.μ.period + L.μ.width ∧ Yw L.μ.E y = 1 :=
    fun y => by rw [mem_betaY_iff_Yw hJ, hsp]
  have htY : (t : ℤ) ∈ betaY L.μ.E := (hY _).2 ⟨by omega, by omega, hYt⟩
  ext k
  simp only [lowPPositions, lowGPositions, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, hE, hw]
  constructor
  · rintro ⟨hk, hkX⟩
    by_cases hkt : k = t
    · exact Or.inl hkt
    · refine Or.inr ⟨hk, hkt, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa using zero_mem_betaY L.μ.E
      · by_contra hkY
        apply hkX
        exact (betaX_antitranspose_iff hJ (by exact_mod_cast hk0)
          (by rw [hsp]; omega)).2 hkY
  · rintro (rfl | ⟨hk, hkt, hkY⟩)
    · refine ⟨by omega, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd h (by simpa using (fun h => (lt_irrefl 0 (betaX_pos h))))
      · exact ((betaX_antitranspose_iff hJ (by exact_mod_cast hk0)
          (by rw [hsp]; omega)).1 h) htY
    · refine ⟨hk, fun h => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact absurd h (by simpa using (fun h => (lt_irrefl 0 (betaX_pos h))))
      · exact ((betaX_antitranspose_iff hJ (by exact_mod_cast hk0)
          (by rw [hsp]; omega)).1 h) hkY

theorem lowGPositions_anti (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) :
    lowGPositions (L.anti hW) s = (lowPPositions L).erase s := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hl hW hca hph
  have hE : (L.anti hW).μ.E = antitranspose L.μ.E := rfl
  have hw : (L.anti hW).μ.width = L.μ.width := MarkedInner.width_anti L.μ
  ext k
  simp only [lowPPositions, lowGPositions, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
    hE, hw]
  constructor
  · rintro ⟨hk, hks, hkY⟩
    refine ⟨hks, hk, fun hkX => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd hkX (by simpa using (fun h => (lt_irrefl 0 (betaX_pos h))))
    · exact ((betaY_antitranspose_iff hJ (by exact_mod_cast hk0)
        (by rw [hsp]; omega)).1 hkY) hkX
  · rintro ⟨hks, hk, hkX⟩
    refine ⟨hk, hks, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using zero_mem_betaY (antitranspose L.μ.E)
    · exact (betaY_antitranspose_iff hJ (by exact_mod_cast hk0)
        (by rw [hsp]; omega)).2 hkX

open Polynomial in
/-- **The low numerator part of `P†` under `φ` is the low denominator part of `G`, reflected.**
For the coordinate map `phiGen`, the low part of `chartP (L.anti)` is
`(-1)^s / R_0 · (X^t + ∑_{k ∈ lowG} x_k X^k)(-X)`. -/
theorem phiGen_lowP_sum (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) :
    (∑ k ∈ lowPPositions (L.anti hW),
        C (phiGen hW s t (.inr (.inr (.inl (.inl k))))) * (X : (CoordField (LandingCoords L))[X]) ^ k)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((X ^ t + ∑ k ∈ lowGPositions L t,
            C (landingX L (.inr (.inr (.inl (.inr k))))) * X ^ k).comp (-X)) := by
  classical
  have hnt : t ∉ lowGPositions L t := by simp [lowGPositions]
  rw [lowPPositions_anti hW hca hph, Finset.sum_insert hnt, Polynomial.add_comp,
    Polynomial.sum_comp, mul_add, Finset.mul_sum]
  have hsq : ∀ n : ℕ, (-1 : CoordField (LandingCoords L)) ^ n * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow]; simp
  have hε : ∀ k : ℕ, (-1 : CoordField (LandingCoords L)) ^ (((k : ℤ) - s).natAbs) =
      (-1) ^ s * (-1) ^ k := fun k => by
    rcases le_total s k with h | h
    · have e1 : (((k : ℤ) - s).natAbs) = k - s := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, hsq, one_mul]
    · have e1 : (((k : ℤ) - s).natAbs) = s - k := by omega
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [e1, Nat.add_sub_cancel_left, pow_add, mul_right_comm, hsq, one_mul]
  have hc : ∀ n : ℕ, ((-X : (CoordField (LandingCoords L))[X]) ^ n) =
      C ((-1 : CoordField (LandingCoords L)) ^ n) * X ^ n := fun n => by
    rw [show (-X : (CoordField (LandingCoords L))[X]) = C (-1) * X by rw [map_neg, map_one]; ring, mul_pow, ← map_pow]
  congr 1
  · simp only [phiGen, if_true, Polynomial.C_mul, Polynomial.X_pow_comp, mul_pow, Polynomial.neg_comp]
    rw [hε t, hc t, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkt : k ≠ t := fun h => hnt (h ▸ hk)
    simp only [phiGen, if_neg hkt]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, hc k, hε k]
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2
    ring

end SkewRibbonRecognition.Comparison
