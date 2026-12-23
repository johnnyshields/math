/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrimeDomino.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.DominoSetup
import SkewRestorationClock.Domino.ColorFacts
import SkewRestorationClock.Domino.Colored

/-!
# The domino base at prime pitch

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `thm:prime`): "There is only one nonzero packet, so the two disjoint colors cannot
both occur.  Apply `lem:register` at the domino bases of `lem:probes`."

* `isRed_prime_iff`: at prime `p`, every off-diagonal position `(i, j)` is red for a matrix
  exactly when `(1, 0)` is.
* `prime_colors`: for strips satisfying the skew law (`SkewLawData`) at prime pitch, one of the
  two colors is empty.
* `innerSettled_domino_prime`: given `thm:pitch`, a charted pair of prime pitch with domino
  outers has settled inners (`lem:register`).
* `domino_base_prime`: the domino base `hDom` of `thmPrimeContained_of_probes`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

universe u

/-- Redness is invariant under translating the second index by `p`. -/
theorem isRed_add_p_right {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} {ζ : L}
    (hζp : ζ ^ p = 1) (D : Fin p → Fin p → K⟦X⟧) (i j : ℕ) :
    IsRed p ζ D i (j + p) ↔ IsRed p ζ D i j := by
  have h : ∀ b : ℕ, ζ ^ ((j + p) * b) = ζ ^ (j * b) := fun b => by
    calc ζ ^ ((j + p) * b) = ζ ^ (j * b) * (ζ ^ p) ^ b := by
          rw [← pow_mul, ← pow_add, add_mul, mul_comm p b]
      _ = ζ ^ (j * b) := by rw [hζp, one_pow, mul_one]
  unfold IsRed tCoeff
  simp only [h]

/-- At prime pitch every off-diagonal position of the transformed matrix is red exactly when the
position `(1, 0)` is: the nonzero residues form one packet. -/
theorem isRed_prime_iff {σ : Type*} {L : Type*} [Field L]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) L] {ζ : L} {p : ℕ} (hp : p.Prime)
    (hζ : IsPrimitiveRoot ζ p) (D : Fin p → Fin p → (FractionRing (MvPolynomial σ ℚ))⟦X⟧)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    IsRed p ζ D i j ↔ IsRed p ζ D 1 0 := by
  have hp0 : 0 < p := hp.pos
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hp0.ne'
  have hcop : ∀ u : ℕ, 0 < u → u < p → Nat.gcd u p = Nat.gcd 1 p := fun u h1 h2 => by
    rw [Nat.gcd_one_left]
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hd => absurd (Nat.le_of_dvd h1 hd) (by omega))))
  have base : ∀ u : ℕ, 0 < u → u < p → (IsRed p ζ D u 0 ↔ IsRed p ζ D 1 0) := by
    intro u hu hup
    simpa using isRed_iff_of_gcd (σ := σ) hp0 hζ D 0 (hcop u hu hup)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · -- `i < j`: shift both indices by `p - j`
    have h1 := isRed_shift_iff hζ0 D i j (p - j)
    have e1 : j + (p - j) = 0 + p := by omega
    rw [e1, isRed_add_p_right hζ.pow_eq_one] at h1
    rw [← h1]
    have e2 : i + (p - j) = i + p - j := by omega
    rw [e2]
    exact base _ (by omega) (by omega)
  · -- `j < i`: shift both indices by `j`
    have h1 := isRed_shift_iff hζ0 D (i - j) 0 j
    have e1 : i - j + j = i := by omega
    rw [e1, zero_add] at h1
    rw [h1]
    exact base _ (by omega) (by omega)


/-- **At prime pitch one of the two colors is empty.**  The colors are unions of packets
(`isRed_prime_iff`), they avoid the diagonal and are disjoint (`SkewLawData`); at prime pitch the
off-diagonal positions form a single packet. -/
theorem prime_colors {p w : ℕ} (hp : p.Prime) {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    {K' : Type u} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (h2 : (2 : K') ≠ 0) (hsk : SkewLawData ζ w S₁ S₂ S₃ S₄) :
    RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄ := by
  obtain ⟨-, hdiag, -, hdisj⟩ := hsk
  by_contra hcon
  simp only [RedEmpty, BlueEmpty, not_or, not_forall] at hcon
  obtain ⟨⟨i, j, hij⟩, ⟨i', j', hij'⟩⟩ := hcon
  have hp2 : 1 < p := hp.one_lt
  have hred : ∀ (Q : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (a b : Fin p),
      (∀ c : Fin p, OrdGe ((p : ℤ) + 1) (tSeries p ζ (fun x y => Q x y) c c)) →
      ¬ OrdGe 1 (tSeries p ζ (fun x y => Q x y) a b) →
      IsRed p ζ (fun x y => Q x y) 1 0 := by
    intro Q a b hd hne
    have hab : (a : ℕ) ≠ b := by
      intro e
      obtain rfl : a = b := Fin.ext e
      exact hne ((hd a).mono (by omega))
    have hr : IsRed p ζ (fun x y => Q x y) a b := by
      by_contra hn
      exact hne (ordGe_one_of_not_isRed _ _ _ hn)
    exact (isRed_prime_iff (σ := ℕ+) hp hζ _ a.2 b.2 hab).mp hr
  have hR := hred _ i j (fun c => (hdiag h2 c).1) hij
  have hB := hred _ i' j' (fun c => (hdiag h2 c).2) hij'
  have hd := hdisj h2 ⟨1, hp2⟩ ⟨0, by omega⟩
  exact red_blue_disjoint _ _ 1 0 hd ⟨hR, hB⟩


/-- The algebraic closure of the field of the letters has characteristic zero, hence a primitive
`p`-th root of unity and `p ≠ 0`, `2 ≠ 0`. -/
theorem algClosure_roots {p : ℕ} (hp : 0 < p) :
    (∃ ζ : AlgebraicClosure LambdaField, IsPrimitiveRoot ζ p) ∧
      (p : AlgebraicClosure LambdaField) ≠ 0 ∧ (2 : AlgebraicClosure LambdaField) ≠ 0 := by
  have hp' : NeZero p := ⟨hp.ne'⟩
  have hK : NeZero (p : AlgebraicClosure LambdaField) := ⟨Nat.cast_ne_zero.mpr hp.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure LambdaField) p
  exact ⟨⟨ζ, hζ⟩, hK.out, two_ne_zero⟩

/-- **`lem:register` at a prime-pitch domino base.**  Given `thm:pitch`, a charted pair of prime
pitch whose outers are dominoes has settled inners. -/
theorem innerSettled_domino_prime (hThm : ThmPitch) {p : ℕ} (hp : p.Prime) {χ χ' : Chart}
    (hpair : ChartedPair p χ χ') (hD : IsDominoOuter χ.D) (hD' : IsDominoOuter χ'.D) :
    SkewRestorationClock.InnerSettled χ χ' := by
  obtain ⟨hχ, hχ', hs⟩ := hpair
  obtain ⟨w, hp2, hw, hNF, hNH, hwid, hwid'⟩ := domino_numerics hχ hχ' hs hD hD'
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, (translate_zero).symm⟩
  have hFc := hχ.1.isConnectedSkew_parent_of hch
  have hHc := hχ'.1.isConnectedSkew_parent_of hch'
  have hVF := varies_le_two hThm hχ
  have hVH := varies_le_two hThm hχ'
  rcases rows_cases hFc hHc hs with ⟨r, PF, PH, hcF, hcH, hS⟩ | ⟨t, ht⟩
  · obtain ⟨S₁, S₂, S₃, S₄, hA⟩ := exists_actualStrips hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH
    obtain ⟨⟨ζ, hζ⟩, hpK, h2⟩ := algClosure_roots hp.pos
    have hsk := lem_skew_domino_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hA
      (AlgebraicClosure LambdaField) ζ hζ hpK
    rcases prime_colors hp hζ h2 hsk with h | h
    · exact lem_register_forward_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch hch'
        hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1 hζ hpK h
    · exact lem_register_forward_blue_of hFc hHc hp2 hw hNF hNH hVF hVH hcF hcH hS hχ.1 hχ'.1 hch
        hch' hχ.2 hχ'.2 hwid hwid' S₁ S₂ S₃ S₄ hA.1 hζ hpK h
  · exact innerSettled_of_translate hFc hHc hχ.1 hχ'.1 hch hch' hχ.2 hχ'.2 hwid hwid' hp2 hw hNF
      hNH ht

/-- **The domino base of `thm:prime`.**  Given `thm:pitch`, `lem:fixed-mark` and `lem:probes`, every
connected Schur mate of a proper legal chart of prime pitch lies in the prescribed marked fiber:
the domino base `hDom` of `thmPrimeContained_of_probes` holds at prime pitch. -/
theorem thmPrimeContained_of_pitch (hThm : ThmPitch) (hP : LemProbes) : ThmPrimeContained :=
  thmPrimeContained_of_probes hThm lemFixedMark hP
    (fun _ _ _ hp hpair hD hD' => innerSettled_domino_prime hThm hp hpair hD hD')

end SkewRestorationClock.Domino
