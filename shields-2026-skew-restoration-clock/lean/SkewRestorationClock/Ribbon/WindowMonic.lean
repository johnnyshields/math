/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Ribbon.WindowPaired
import SkewRestorationClock.Ribbon.SortedPairing
import SkewRestorationClock.Ribbon.WeakHeight
import SkewRestorationClock.Operators.WindowProfile
import SkewGluing.RowInvariants

/-!
# The sorted weak determinant product

The least squared-weight monomial in each sorted weak determinant has coefficient one.
This fixes the constant in the common product on a cut square (`lem:paired`).
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

private def NormalizedLowest (f : Lambda) (a : ℕ+ →₀ ℕ) : Prop :=
  f.coeff a = 1 ∧ ∀ b, f.coeff b ≠ 0 → b ≠ a → sqWeight a < sqWeight b

private theorem NormalizedLowest.mul {f g : Lambda} {a b : ℕ+ →₀ ℕ}
    (hf : NormalizedLowest f a) (hg : NormalizedLowest g b) :
    NormalizedLowest (f * g) (a + b) := by
  classical
  have hterm (x : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ))
      (hw : sqWeight (x.1 + x.2) ≤ sqWeight (a + b)) (hne : x ≠ (a, b)) :
      f.coeff x.1 * g.coeff x.2 = 0 := by
    by_contra hz
    have hx := left_ne_zero_of_mul hz
    have hy := right_ne_zero_of_mul hz
    rw [map_add, map_add] at hw
    apply hne
    apply Prod.ext
    · by_contra ha
      have hfa := hf.2 _ hx ha
      have hgb : sqWeight b ≤ sqWeight x.2 := by
        by_cases hb : x.2 = b
        · rw [hb]
        · exact (hg.2 _ hy hb).le
      omega
    · by_contra hb
      have hgb := hg.2 _ hy hb
      have hfa : sqWeight a ≤ sqWeight x.1 := by
        by_cases ha : x.1 = a
        · rw [ha]
        · exact (hf.2 _ hx ha).le
      omega
  constructor
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (a, b)]
    · rw [hf.1, hg.1, mul_one]
    · intro x hx hne
      apply hterm x _ hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
    · intro hn
      exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  · intro z hz hne
    by_contra! hw
    apply hz
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    apply hterm x (by rwa [he])
    rintro rfl
    exact hne he.symm

private theorem NormalizedLowest.eq_of_scalar {f g : Lambda} {a b : ℕ+ →₀ ℕ}
    (hf : NormalizedLowest f a) (hg : NormalizedLowest g b) {q : ℚ} (hq : q ≠ 0)
    (he : f = MvPolynomial.C q * g) : f = g := by
  have hfb : f.coeff b ≠ 0 := by rw [he, MvPolynomial.coeff_C_mul, hg.1, mul_one]; exact hq
  have hga : g.coeff a ≠ 0 := by
    intro h0
    have h := hf.1
    rw [he, MvPolynomial.coeff_C_mul, h0, mul_zero] at h
    exact zero_ne_one h
  have hab : a = b := by
    by_contra hne
    exact (Nat.lt_asymm (hf.2 b hfb (fun h => hne h.symm)) (hg.2 a hga hne))
  have h := hf.1
  rw [hab, he, MvPolynomial.coeff_C_mul, hg.1, mul_one] at h
  rw [he, h, map_one, one_mul]

/-- An increasing pairing normalizes the selected weak determinant by its diagonal monomial. -/
private theorem normalized_detΛ {m : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < (e d : Fin (m + 1))) :
    ∃ a, NormalizedLowest (detΛ e) a := by
  classical
  let o : Fin C.card ≃o C := C.orderIsoOfFin rfl
  let s : Fin C.card ≃ C := Fin.revPerm.trans o.toEquiv
  let ξ : Fin C.card → ℤ := fun i => ((e (s i) : Fin (m + 1)) : ℕ)
  let ζ : Fin C.card → ℤ := fun i => ((s i : Fin (m + 1)) : ℕ)
  have hs : ∀ i j, i < j → ((s j : Fin (m + 1)) : ℕ) < (s i : Fin (m + 1)) := by
    intro i j hij
    exact Fin.lt_def.mp (o.strictMono (Fin.rev_lt_rev.mpr hij))
  have hξ : StrictAnti ξ := fun i j hij => by
    dsimp only [ξ]
    exact_mod_cast he _ _ (hs i j hij)
  have hζ : StrictAnti ζ := fun i j hij => by
    dsimp only [ζ]
    exact_mod_cast hs i j hij
  have hle : ∀ i, ζ i ≤ ξ i := fun i => by
    dsimp only [ξ, ζ]
    exact_mod_cast padded_col_le_row hL e he (s i)
  have hd : betaDet ξ ζ = detΛ e := by
    unfold betaDet detΛ
    rw [← Matrix.det_submatrix_equiv_self s]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, squareOf, mulMat_apply, coeff_mk]
    split_ifs with h
    · dsimp only [ξ, ζ]
      rw [Int.ofNat_sub h]
    · unfold hh
      simp [show ξ i - ζ j < 0 by dsimp [ξ, ζ]; omega]
  exact ⟨betaMon ξ ζ, hd ▸ betaDet_extremal hξ hζ hle⟩

/-- The products of sorted weak determinants on a common cut window agree exactly. -/
theorem window_paired_det_eq {m : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hF1 : IsCut LF a) (hF2 : IsCut LF (a + (w + 1)))
    (hF3 : IsCut (antiT LF) a) (hF4 : IsCut (antiT LF) (a + (w + 1)))
    (hH1 : IsCut LH a) (hH2 : IsCut LH (a + (w + 1)))
    (hH3 : IsCut (antiT LH) a) (hH4 : IsCut (antiT LH) (a + (w + 1)))
    (eF : winSel a w hw CF ≃ winSel a w hw IF)
    (eF' : winSel a w hw (IF.map Fin.revPerm.toEmbedding) ≃
      winSel a w hw (CF.map Fin.revPerm.toEmbedding))
    (eH : winSel a w hw CH ≃ winSel a w hw IH)
    (eH' : winSel a w hw (IH.map Fin.revPerm.toEmbedding) ≃
      winSel a w hw (CH.map Fin.revPerm.toEmbedding))
    (heF : StrictMono eF) (heF' : StrictMono eF') (heH : StrictMono eH) (heH' : StrictMono eH') :
    detΛ eF * detΛ eF' = detΛ eH * detΛ eH' := by
  obtain ⟨hFT, _, _⟩ := board_antiT hF h0F hlastF
  obtain ⟨hHT, _, _⟩ := board_antiT hH h0H hlastH
  obtain ⟨_, hFa⟩ := normalized_detΛ (isPaddedInverse_blk hF hw hF1 hF2) eF heF
  obtain ⟨_, hFb⟩ := normalized_detΛ (isPaddedInverse_blk hFT hw hF3 hF4) eF' heF'
  obtain ⟨_, hHa⟩ := normalized_detΛ (isPaddedInverse_blk hH hw hH1 hH2) eH heH
  obtain ⟨_, hHb⟩ := normalized_detΛ (isPaddedInverse_blk hHT hw hH3 hH4) eH' heH'
  obtain ⟨q, hq, he⟩ := window_paired_scalar hF hH h0F h0H hlastF hlastH hχ hw
    hF1 hF2 hF3 hF4 hH1 hH2 hH3 hH4 eF eF' eH eH'
  exact (hFa.mul hFb).eq_of_scalar (hHa.mul hHb) hq he

end SkewRestorationClock.Ribbon
