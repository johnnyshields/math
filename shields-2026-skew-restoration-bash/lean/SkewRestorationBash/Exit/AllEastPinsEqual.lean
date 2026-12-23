/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastRankSum
import SkewRestorationBash.Exit.FlagReconstructionNoTail
import SkewRestorationBash.OrdinaryBoardFlags

/-!
# Every interior pin of the all-east mate carries one word

If the bands of a reading agree on and above the diagonal at two interior pins, they agree
everywhere (flag reconstruction), their boards then have equal inverses, so equal flags, so equal
words.

The paper (`rs:interior-cap-separation`): "All internal true marked boards are literally the
stationary \(Z_-=U\) with its two actual contact flags deleted".

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)


/-- Normalizing by a unit is injective. -/
theorem normalizedInverse_injective {n : ℕ}
    (G : (Matrix (Fin n) (Fin n) CohField)ˣ) : Function.Injective (normalizedInverse G) := by
  intro P Q h
  have e : ∀ R : Matrix (Fin n) (Fin n) CohField,
      R = (↑G : Matrix (Fin n) (Fin n) CohField) * normalizedInverse G R *
        (↑G⁻¹ : Matrix (Fin n) (Fin n) CohField) := by
    intro R
    unfold normalizedInverse
    calc R = ((↑G : Matrix (Fin n) (Fin n) CohField) * (↑G⁻¹ : Matrix (Fin n) (Fin n) CohField)) *
          R * ((↑G : Matrix (Fin n) (Fin n) CohField) * (↑G⁻¹ : Matrix (Fin n) (Fin n) CohField)) :=
          by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e P, e Q, h]

/-- **The words of a read at two interior pins agree, from agreement of the bands on and above
the diagonal.** -/
theorem one_tail_pin_words_eq_of_upper {D : Diagram} (hD : IsConnectedSkew D) {N M p w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (cD : OrdinaryRibbonGridCuts D M p w) {j k : ℕ} (hj : 0 < j) (hjM : j < M) (hk : 0 < k)
    (hkM : k < M)
    (hup : ∀ x y : Fin (w + 1), x ≤ y →
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j x y =
        oneTailBand (⟨D, hT⟩ : NoTailRead N) p w k x y) :
    ∀ x : ℕ, x ≤ w →
      Xw D ((j * p + x : ℕ) : ℤ) = Xw D ((k * p + x : ℕ) : ℤ) ∧
        Yw D ((j * p + x : ℕ) : ℤ) = Yw D ((k * p + x : ℕ) : ℤ) := by
  classical
  have fitj : j * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have fitk : k * p + (w + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hbands : oneTailBand (⟨D, hT⟩ : NoTailRead N) p w j =
      oneTailBand (⟨D, hT⟩ : NoTailRead N) p w k :=
    oneTailBand_eq_of_upper (⟨D, hT⟩ : NoTailRead N) fitj fitk (cD.1 j hj hjM.le)
      (by simpa [Nat.add_assoc] using cD.2 j hjM) (cD.1 k hk hkM.le)
      (by simpa [Nat.add_assoc] using cD.2 k hkM) hup
  obtain ⟨hgj, Bj, -, hBj, -, hbj, -⟩ := read_boards hD hT hN hw cD hj hjM
  obtain ⟨hgk, Bk, -, hBk, -, hbk, -⟩ := read_boards hD hT hN hw cD hk hkM
  have hinv : Bj.physicalInverse = Bk.physicalInverse := by
    have h := hbj.symm.trans (hbands.trans hbk)
    have hG : toeplitzGaugeUnit (w + 1) hgj = toeplitzGaugeUnit (w + 1) hgk := rfl
    rw [hG] at h
    exact normalizedInverse_injective _ h
  obtain ⟨hr, hc⟩ := gapBoard_flags_of_inverse_eq Bj Bk hinv
  intro x hx
  have hxF : x < w + 1 := by omega
  have e1 : Xw D ((j * p + x : ℕ) : ℤ) = 1 ↔ Xw D ((k * p + x : ℕ) : ℤ) = 1 := by
    rw [← (hBj ⟨x, hxF⟩).1, ← (hBk ⟨x, hxF⟩).1, hr]
  have e2 : Yw D ((j * p + x : ℕ) : ℤ) = 1 ↔ Yw D ((k * p + x : ℕ) : ℤ) = 1 := by
    rw [← (hBj ⟨x, hxF⟩).2, ← (hBk ⟨x, hxF⟩).2, hc]
  have hsp : span D = N + 1 := by
    have h2 : (cellProfile D).2.xi 0 = (span D : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
    rw [h2] at hT
    exact_mod_cast hT
  have hjle : j * p + x ≤ span D := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hkle : k * p + x ≤ span D := by
    have := Nat.mul_le_mul_right p (show k + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have bX1 := Xw_bit hD (k := ((j * p + x : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hjle)
  have bX2 := Xw_bit hD (k := ((k * p + x : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hkle)
  have bY1 := Yw_bit hD (k := ((j * p + x : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hjle)
  have bY2 := Yw_bit hD (k := ((k * p + x : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hkle)
  constructor <;> omega

end SkewRestorationBash
