import SkewCoframeRigidity.Stationary.UnitCase.Scale

/-!
# Decoding products of entire native coframes

The normalized alphabet uses one as the unit letter. The established scale identity identifies
its coframes with the coherent ones without asserting that arbitrary specialization preserves
irreducibility. The common true span is a separate input to literal decoding.
-/

namespace SkewAreaInduction

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.UnitCase

private theorem coframe_pair_eq {a b c d : ℕ}
    {A : BetaDiagram (a + 1)} {B : BetaDiagram (b + 1)}
    {C : BetaDiagram (c + 1)} {D : BetaDiagram (d + 1)}
    (hA : A.Connected) (hB : B.Connected) (hC : C.Connected) (hD : D.Connected)
    (hp : coframe A * coframe B = coframe C * coframe D) :
    (coframe A = coframe C ∧ coframe B = coframe D) ∨
      (coframe A = coframe D ∧ coframe B = coframe C) := by
  have hn {r : ℕ} (E : BetaDiagram (r + 1)) : coframe E ≠ 0 := by
    intro h
    have hh := congrArg (fun f : Polynomial CohField => f.coeff 0) h
    rw [coframe_coeff_zero, Polynomial.coeff_zero] at hh
    exact one_ne_zero hh
  have take_right (he : coframe A = coframe D) : coframe B = coframe C := by
    apply mul_left_cancel₀ (hn A)
    simpa only [he, mul_comm (coframe C) (coframe D)] using hp
  have take_left (he : coframe A = coframe C) : coframe B = coframe D := by
    apply mul_left_cancel₀ (hn A)
    simpa only [he] using hp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Or.inl ⟨(coframe_of_zero A).trans (coframe_of_zero C).symm,
        take_left ((coframe_of_zero A).trans (coframe_of_zero C).symm)⟩
    · have hcd : coframe D = 1 := by
        have hcb : coframe C ∣ coframe B := ⟨coframe D, by simpa only [coframe_of_zero A, one_mul] using hp⟩
        have heq := coframe_dvd_eq hC hB hc hcb
        have hh : coframe C * 1 = coframe C * coframe D := by
          simpa only [coframe_of_zero A, one_mul, mul_one, heq] using hp
        exact (mul_left_cancel₀ (hn C) hh).symm
      have he := (coframe_of_zero A).trans hcd.symm
      exact Or.inr ⟨he, take_right he⟩
  · have hprod : coframe A ∣ coframe C * coframe D := ⟨coframe B, hp.symm⟩
    rcases (coframe_irreducible hA ha).prime.dvd_mul.mp hprod with h | h
    · have he := coframe_dvd_eq hA hC ha h
      exact Or.inl ⟨he, take_left he⟩
    · have he := coframe_dvd_eq hA hD ha h
      exact Or.inr ⟨he, take_right he⟩

/-- The two complete normalized native coframes identify the unordered pair of actual
normalized beta diagrams at their common true span, including one-row factors. -/
theorem decode_normalized_coframe_product {a b c d : ℕ}
    {A : BetaDiagram (a + 1)} {B : BetaDiagram (b + 1)}
    {C : BetaDiagram (c + 1)} {D : BetaDiagram (d + 1)}
    (hA : A.Connected) (hB : B.Connected) (hC : C.Connected) (hD : D.Connected)
    (hAn : A.col (Fin.last a) = 0) (hBn : B.col (Fin.last b) = 0)
    (hCn : C.col (Fin.last c) = 0) (hDn : D.col (Fin.last d) = 0)
    (hAB : span A = span B) (hAC : span A = span C) (hAD : span A = span D)
    (hp : coframeOf normLetters A * coframeOf normLetters B =
      coframeOf normLetters C * coframeOf normLetters D) :
    ((a = c ∧ HEq A C) ∧ (b = d ∧ HEq B D)) ∨
      ((a = d ∧ HEq A D) ∧ (b = c ∧ HEq B C)) := by
  simp only [coframeOf_normLetters] at hp
  rcases coframe_pair_eq hA hB hC hD hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨eq_of_coframe_eq hAn hCn hA hC hAC ha,
      eq_of_coframe_eq hBn hDn hB hD (hAB.symm.trans hAD) hb⟩
  · exact Or.inr ⟨eq_of_coframe_eq hAn hDn hA hD hAD ha,
      eq_of_coframe_eq hBn hCn hB hC (hAB.symm.trans hAC) hb⟩

end SkewAreaInduction
