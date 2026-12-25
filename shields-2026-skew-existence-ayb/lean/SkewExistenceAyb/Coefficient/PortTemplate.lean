/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.ExactGrid

/-!
# `lem:port-quotient` from a common template

For coequal connected words with a common template at pitch `f` the two charts share one marked
inner, the outers are coequal, and the ratio of the inputs is `S(z^f)`, where `S` is carried by
the outers, through the true terminal.
-/

namespace SkewExistenceAyb.Coefficient

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction SkewExistenceAyb.Grids
open PowerSeries

variable {A T : Diagram}

private abbrev al (A : Diagram) (l : Label) (i : ℕ) : ℤ :=
  SkewRestorationClock.Words.support (wordX A) (wordY A) l i

private theorem al_translate' {A B : Diagram} (hA : IsConnectedSkew A) (h : IsTranslate A B) :
    ∀ l, ∀ k ≤ span A, al B l k = al A l k := by
  obtain ⟨v, rfl⟩ := h
  intro l k hk
  cases l <;> simp only [al, SkewRestorationClock.Words.support]
  · rw [wordX_translate hA v hk]
  · rw [wordY_translate hA v hk]

/-- **`lem:port-quotient`** for two charts with one marked inner and coequal parents:
`U_G = S(z^f) U_F` through the true terminal.  The last clause says that `S` is the quotient
`W' / W` of the inputs of the two outers, with the letters replaced by `φ`, which is injective on
polynomials in the letters below the outer span.  The values of `φ` are the normalized port values
of each word, at the slots of the frame of the chart. -/
theorem port_quotient_through_of_charts (hP : PitchStatement)
    (hfaith : FaithfulCompositionStatement) {χ χ' : Chart} {F G : Diagram}
    (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chF : χ.IsChartOf F)
    (chG : χ'.IsChartOf G) (h : cellSchur F = cellSchur G) {f : ℕ} (hf : χ.period = f)
    (f0 : f ≠ 0) :
    cellSchur χ.D = cellSchur χ'.D ∧ ∃ S : PowerSeries HField,
      constantCoeff S = 1 ∧
      (∀ k ≤ span F, uA hG k = coeff k (expand f f0 S * mk (uA hF))) ∧
      (∀ τ, (∀ j < τ, uA hχ.1 j = uA hχ'.1 j) → uA hχ.1 τ ≠ uA hχ'.1 τ →
        (∀ j, 0 < j → j < τ → coeff j S = 0) ∧ coeff τ S ≠ 0) ∧
      ∃ (w : ℕ) (pY pX : Label × ℕ) (φ : Lambda →+* HField) (W W' : PowerSeries HField),
        w < f ∧ Frame χ.ω F f (span χ.D) w pY pX ∧
        (∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)), p ≠ 0 → φ p ≠ 0) ∧
        S * W = W' ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W = φ P / φ Q) ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ'.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W' = φ P / φ Q) ∧
        ∀ j < span χ.D,
          coeff j W = sig hF pY.1 (j * f + pY.2) / sig hF pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W)
            = sig hF pX.1 (j * f + pX.2) / sig hF pX.1 pX.2 ∧
          coeff j W' = sig hG pY.1 (j * f + pY.2) / sig hG pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W')
            = sig hG pX.1 (j * f + pX.2) / sig hG pX.1 pX.2 := by
  have co := cellSchur_outer_eq hfaith hχ hχ' hω chF chG h
  obtain ⟨w, pY, pX, hwf, -, -, hspanF, -, Fr, -, -⟩ := exists_frame hP hχ chF hf
  have sD' : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 co).1.symm
  have sG : span G = span χ.D * f + w := (coequal_invariants hF hG h).1.symm.trans hspanF
  have reads : ∀ (P Q : Diagram), IsConnectedSkew Q → span Q = span χ.D →
      IsTranslate (χ.ω.compose Q) P →
      (∀ j ≤ span χ.D, al P pY.1 (j * f + pY.2) = al Q .Y j ∧
        al P pX.1 (j * f + pX.2) = al Q .X j) ∧
      ∀ l : Label, ∀ r < f, (l, r) ≠ pY → (l, r) ≠ pX → ∀ k ≤ span χ.D * f + w, k % f = r →
        al P l k = al F l r ∧ al F l k = al F l r := by
    intro P Q hQ sQ tr
    obtain ⟨sC, hC, port, off⟩ := Fr.comp Q hQ sQ
    have t := al_translate' hC tr
    refine ⟨fun j hj => ?_, fun l r hr nY nX k hk hkr => ?_⟩
    · have le : ∀ p : Label × ℕ, p.2 ≤ w → j * f + p.2 ≤ span (χ.ω.compose Q) := by
        intro p hp
        have := Nat.mul_le_mul_right f hj
        omega
      exact ⟨(t _ _ (le pY Fr.leY)).trans (port j hj).1,
        (t _ _ (le pX Fr.leX)).trans (port j hj).2⟩
    · exact ⟨(t _ _ (by omega)).trans (off l r hr nY nX k hk hkr).1,
        (off l r hr nY nX k hk hkr).2⟩
  have rF := reads F χ.D hχ.1 rfl chF
  have chG' : IsTranslate (χ.ω.compose χ'.D) G := by
    rw [← hω]; exact chG
  have rG := reads G χ'.D hχ'.1 sD' chG'
  obtain ⟨S, S0, rel, lag, φ, W, W', quot⟩ := port_quotient_through hF hG hχ.1 hχ'.1 (b := f)
      (w := w)
    (M := span χ.D) f0 hwf hspanF sG rfl sD' co Fr.leY Fr.leX Fr.ne rF.1 rG.1
    (fun l r hr nY nX => ⟨al F l r, fun k hk hkr =>
      ⟨(rF.2 l r hr nY nX k hk hkr).2, (rG.2 l r hr nY nX k hk hkr).1⟩⟩)
  exact ⟨co, S, S0, fun k hk => rel k (hspanF ▸ hk), lag, w, pY, pX, φ, W, W', hwf, Fr, quot⟩

/-- **`lem:port-quotient`** from the common template itself: the marked inner is constructed, not
assumed, the outers are coequal and `R = S(z^f)` through the true terminal, where `S` is the
quotient `W' / W` of the inputs of the outers under a replacement `φ` of the letters that is
injective below the outer span; `W` and the letters under `φ` are the two port streams of each word
divided by their initial values.
Conditional on three statements of the companion paper. -/
theorem port_quotient_of_commonTemplate (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    (h : cellSchur A = cellSchur T) {f : ℕ} (hf : 2 ≤ f) (hfA : f ≤ span A / 2)
    (ht : CommonTemplate f A T) :
    ∃ (χ : Chart) (E : Diagram) (hχ : χ.IsProperLegal)
      (hχ' : (⟨E, χ.ω⟩ : Chart).IsProperLegal),
      χ.IsChartOf A ∧ (⟨E, χ.ω⟩ : Chart).IsChartOf T ∧ χ.period = f ∧
      cellSchur χ.D = cellSchur E ∧
      ∃ S : PowerSeries HField, constantCoeff S = 1 ∧
        (∀ k ≤ span A, coeff k (ratio hA hT) = coeff k (expand f (by omega) S)) ∧
        (∀ k ≤ span A, uA hT k = coeff k (expand f (by omega) S * mk (uA hA))) ∧
        (∀ τ, (∀ j < τ, uA hχ.1 j = uA hχ'.1 j) → uA hχ.1 τ ≠ uA hχ'.1 τ →
          (∀ j, 0 < j → j < τ → coeff j S = 0) ∧ coeff τ S ≠ 0) ∧
      ∃ (w : ℕ) (pY pX : Label × ℕ) (φ : Lambda →+* HField) (W W' : PowerSeries HField),
        w < f ∧ Frame χ.ω A f (span χ.D) w pY pX ∧
        (∀ p ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)), p ≠ 0 → φ p ≠ 0) ∧
        S * W = W' ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W = φ P / φ Q) ∧
        (∀ j, ∀ P Q : Lambda, P ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) →
          Q ∈ MvPolynomial.supported ℚ (lettersBelow (span χ.D)) → Q ≠ 0 →
          uA hχ'.1 j = algebraMap Lambda HField P / algebraMap Lambda HField Q →
          coeff j W' = φ P / φ Q) ∧
        ∀ j < span χ.D,
          coeff j W = sig hA pY.1 (j * f + pY.2) / sig hA pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W)
            = sig hA pX.1 (j * f + pX.2) / sig hA pX.1 pX.2 ∧
          coeff j W' = sig hT pY.1 (j * f + pY.2) / sig hT pY.1 pY.2 ∧
          coeff j (mk (fun k => φ (hPos k)) * W')
            = sig hT pX.1 (j * f + pX.2) / sig hT pX.1 pX.2 := by
  have f0 : f ≠ 0 := by omega
  obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart hA hf hfA
  obtain ⟨E, -, -, -, hχ', hch'⟩ := exists_outer hP hfix hfaith hA hT h hχ hch hper ht
  obtain ⟨co, S, S0, hS, lag, quot⟩ := port_quotient_through_of_charts (χ' := ⟨E, χ.ω⟩) hP hfaith
    hA hT hχ hχ' rfl hch hch' h hper f0
  have hR : ∀ k ≤ span A, coeff k (ratio hA hT) = coeff k (expand f f0 S) := by
    have hdvd : (X : PowerSeries HField) ^ (span A + 1) ∣ ratio hA hT - expand f f0 S := by
      have h1 : (X : PowerSeries HField) ^ (span A + 1) ∣
          (ratio hA hT - expand f f0 S) * mk (uA hA) := by
        rw [X_pow_dvd_iff]
        intro k hk
        rw [sub_mul, ratio_mul, map_sub, coeff_mk, hS k (by omega), sub_self]
      have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
      have := h1.mul_right (mk (uA hA))⁻¹
      rwa [mul_assoc, h2, mul_one] at this
    intro k hk
    have := X_pow_dvd_iff.1 hdvd k (by omega)
    rwa [map_sub, sub_eq_zero] at this
  exact ⟨χ, E, hχ, hχ', hch, hch', hper, co, S, S0, hR, hS, lag, quot⟩

end SkewExistenceAyb.Coefficient
