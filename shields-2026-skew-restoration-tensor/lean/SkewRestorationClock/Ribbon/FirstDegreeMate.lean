/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/FirstDegreeMate.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.PoleStarts
import SkewRestorationClock.Ribbon.RankLists
import SkewRestorationClock.Ribbon.BoardThreshold

/-!
# The first degree of the mate against the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `lem:private-count`): "This contradicts
`lem:threshold`".

`first_degree_enum_mate`: for two pairs of readings with the same `G` through degree `m`, if the
mate has a split of order `k` of degree `D ≤ m` (and `D` is its minimum over such splits), then the
source has splits of order `k` as well, its minimum over them is also `D`.  In contrast to
`first_degree_common`, it asks only that the mate's minimum be at most `m`: a source minimum above
`m` is excluded, because `G` has pole order at most `k - 1` at every degree `≤ m` below that
minimum (`prodCoeff_poleLE_below`), and a source with fewer than `k` starts of the color has no
split of order `k` at all.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Below

variable {q q' : ℕ} {x x' : ℕ → ℕ}

/-- If no split of order `k` has degree `≤ d`, the coefficient of `z^d` of the product has pole
order at most `k - 1`. -/
theorem prodCoeff_poleLE_below
    (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j) (hx0' : x' 0 = 0)
    (U U' : ℕ → LaurentSeries KK) (m : ℕ)
    (hUB : ∀ p ≤ m, PoleLE (U p) (poleOrd q x p : ℕ))
    (hUB' : ∀ p ≤ m, PoleLE (U' p) (poleOrd q' x' p : ℕ))
    {k d : ℕ} (hdm : d ≤ m)
    (hno : ¬ ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ d) :
    PoleLE (prodCoeff U U' d) ((k : ℤ) - 1) := by
  unfold prodCoeff
  refine PoleLE.sum _ _ fun p hp => ?_
  have hp' := Finset.mem_range.mp hp
  refine ((hUB p (by omega)).mul (hUB' (d - p) (by omega))).mono ?_
  have : poleOrd q x p + poleOrd q' x' (d - p) + 1 ≤ k := by
    by_contra hcon
    push Not at hcon
    exact hno ((firstOrder_iff hx hx0 hx' hx0' k d).mp ⟨p, d - p, by omega, by omega⟩)
  omega

/-- Under the hypotheses of `prodCoeff_poleLE_below`, the pole order of the coefficient is below
`k`. -/
theorem order_lt_of_no_split
    (hx : ∀ i j, i ≤ j → j ≤ q → x i ≤ x j) (hx0 : x 0 = 0)
    (hx' : ∀ i j, i ≤ j → j ≤ q' → x' i ≤ x' j) (hx0' : x' 0 = 0)
    (U U' : ℕ → LaurentSeries KK) (m : ℕ)
    (hUB : ∀ p ≤ m, PoleLE (U p) (poleOrd q x p : ℕ))
    (hUB' : ∀ p ≤ m, PoleLE (U' p) (poleOrd q' x' p : ℕ))
    {k d : ℕ} (hdm : d ≤ m)
    (hno : ¬ ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ d) :
    (-(prodCoeff U U' d).order).toNat < k := by
  have h := (prodCoeff_poleLE_below hx hx0 hx' hx0' U U' m hUB hUB' hdm hno).toNat_order_le
  have hk1 : 1 ≤ k := by
    by_contra hk0
    exact hno ⟨0, 0, by omega, by omega, by omega, by simp [hx0, hx0']⟩
  have : ((k : ℤ) - 1).toNat = k - 1 := by omega
  omega

end Below

open Classical in
/-- **The mate's first degree is the source's.**  If the mate has its least split of order `k` at
degree `D ≤ m`, then `k ≤ q + q'` and the source has the same least degree `D` over its splits of
order `k`. -/
theorem first_degree_enum_mate {m : ℕ} {C I C' I' C₃ I₃ C₄ I₄ : Finset (Fin (m + 1))}
    {e : C ≃ I} {e' : C' ≃ I'} {e₃ : C₃ ≃ I₃} {e₄ : C₄ ≃ I₄}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ)) (h0' : 0 ∉ C')
    (he₃ : ∀ c d : C₃, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₃ c : Fin (m + 1)) : ℕ) < ((e₃ d : Fin (m + 1)) : ℕ))
    (hweak₃ : ∀ c : C₃, ((c : Fin (m + 1)) : ℕ) ≤ ((e₃ c : Fin (m + 1)) : ℕ)) (h0₃ : 0 ∉ C₃)
    (he₄ : ∀ c d : C₄, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e₄ c : Fin (m + 1)) : ℕ) < ((e₄ d : Fin (m + 1)) : ℕ))
    (hweak₄ : ∀ c : C₄, ((c : Fin (m + 1)) : ℕ) ≤ ((e₄ c : Fin (m + 1)) : ℕ)) (h0₄ : 0 ∉ C₄)
    {L L' L₃ L₄ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I')
    (hL₃ : IsPaddedInverse (mulMat m jtSeries) L₃ C₃ I₃)
    (hL₄ : IsPaddedInverse (mulMat m jtSeries) L₄ C₄ I₄) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p)
    (hG : ∀ d, d ≤ m →
      prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
        (fun p => ι (coeff p (unitU m L' jtSeries))) d =
      prodCoeff (fun p => ι (coeff p (unitU m L₃ jtSeries)))
        (fun p => ι (coeff p (unitU m L₄ jtSeries))) d) :
    ∃ (q q' q₃ q₄ : ℕ) (x x' x₃ x₄ : ℕ → ℕ),
      Enum (startsColor e s) q x ∧ Enum (startsColor e' s) q' x' ∧
      Enum (startsColor e₃ s) q₃ x₃ ∧ Enum (startsColor e₄ s) q₄ x₄ ∧
      x 0 = 0 ∧ x' 0 = 0 ∧ x₃ 0 = 0 ∧ x₄ 0 = 0 ∧
      ∀ k, k ≤ q₃ + q₄ → ∃ i₁ j₁, i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x₃ i₁ + x₄ j₁ ≤ m → k ≤ q + q' ∧ ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
          x i₀ + x' j₀ = x₃ i₁ + x₄ j₁ ∧
          ∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) := by
  obtain ⟨q, x, hx0, hxm, hEn, hUB, hUE⟩ := board_poleData_starts he hweak h0 hL hs hirr ι hι
  obtain ⟨q', x', hx0', hxm', hEn', hUB', hUE'⟩ := board_poleData_starts he' hweak' h0' hL' hs hirr ι hι
  obtain ⟨q₃, x₃, hx03, hxm₃, hEn₃, hUB₃, hUE₃⟩ :=
    board_poleData_starts he₃ hweak₃ h0₃ hL₃ hs hirr ι hι
  obtain ⟨q₄, x₄, hx04, hxm₄, hEn₄, hUB₄, hUE₄⟩ :=
    board_poleData_starts he₄ hweak₄ h0₄ hL₄ hs hirr ι hι
  refine ⟨q, q', q₃, q₄, x, x', x₃, x₄, ⟨fun i j h1 h2 h3 => hxm i j h2 h3, hEn⟩,
    ⟨fun i j h1 h2 h3 => hxm' i j h2 h3, hEn'⟩, ⟨fun i j h1 h2 h3 => hxm₃ i j h2 h3, hEn₃⟩,
    ⟨fun i j h1 h2 h3 => hxm₄ i j h2 h3, hEn₄⟩, hx0, hx0', hx03, hx04, fun k hk₃ => ?_⟩
  obtain ⟨i₁, j₁, g1, g2, g3, g4, g5⟩ :=
    firstDegree_isLeast hxm₃ hx03 hxm₄ hx04 _ _ m hUB₃ hUB₄ hUE₃ hUE₄ hk₃
  refine ⟨i₁, j₁, g1, g2, g3, g4, fun hH => ?_⟩
  have hS : {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
      (fun p => ι (coeff p (unitU m L' jtSeries))) d).order).toNat} =
      {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L₃ jtSeries)))
      (fun p => ι (coeff p (unitU m L₄ jtSeries))) d).order).toNat} := by
    ext d
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [← hG d hd]⟩
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [hG d hd]⟩
  have a2 := g5 hH
  have hmem := a2.1
  rw [← hS] at hmem
  obtain ⟨-, hkord⟩ := hmem
  have hmono : ∀ {r : ℕ} {y : ℕ → ℕ}, (∀ i j, i < j → j ≤ r → y i < y j) →
      ∀ i j, i ≤ j → j ≤ r → y i ≤ y j := fun hy i j hij hj => by
    rcases hij.lt_or_eq with h | h
    · exact (hy i j h hj).le
    · rw [h]
  have hxm1 := hmono hxm
  have hxm1' := hmono hxm'
  have hsplit : ∃ i j, i + j = k ∧ i ≤ q ∧ j ≤ q' ∧ x i + x' j ≤ x₃ i₁ + x₄ j₁ := by
    by_contra hno
    have := order_lt_of_no_split hxm1 hx0 hxm1' hx0' _ _ m hUB hUB' hH hno
    omega
  obtain ⟨i', j', hij', hi', hj', hle'⟩ := hsplit
  have hkq : k ≤ q + q' := by omega
  obtain ⟨i₀, j₀, h1, h2, h3, h4, h5⟩ :=
    firstDegree_isLeast hxm hx0 hxm' hx0' _ _ m hUB hUB' hUE hUE' hkq
  have hD1 : x i₀ + x' j₀ ≤ x₃ i₁ + x₄ j₁ := le_trans (h4 i' j' hij' hi' hj') hle'
  have a1 := h5 (by omega)
  rw [hS] at a1
  exact ⟨hkq, i₀, j₀, h1, h2, h3, a1.unique a2, h4⟩

end SkewRestorationClock.Ribbon
