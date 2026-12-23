/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardThreshold.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardChain

/-!
# `lem:threshold` for two readings of boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`, `eq:first-order`).

`lem_threshold_boards`: let `L₁`, `L₂` be the padded inverses of two proper boards (the two readings
of one board, or two boards) of `M_H`, `H = jtSeries`, and `s = a₀ h_b + R₀` an irreducible linear form (for instance the
determinant of a positive block of either board), with `ι` an expansion at its pole coordinate.  The opening lists `x`, `x'` of the
blocks of the color of `s` in the two boards satisfy: for every `k ≤ q + q'`, the first degree
`d ≤ m` at which the pole order of `G_d = Σ U_p U'_{d-p}` is at least `k` is
`min_{i+j=k}(x_i + x'_j)` whenever this minimum is at most `m`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Threshold

variable {m : ℕ} {C I C' I' : Finset (Fin (m + 1))} {e : C ≃ I} {e' : C' ≃ I'}

theorem lem_threshold_boards
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    (he' : ∀ c d : C', ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e' c : Fin (m + 1)) : ℕ) < ((e' d : Fin (m + 1)) : ℕ))
    (hweak' : ∀ c : C', ((c : Fin (m + 1)) : ℕ) ≤ ((e' c : Fin (m + 1)) : ℕ)) (h0' : 0 ∉ C')
    {L L' : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I)
    (hL' : IsPaddedInverse (mulMat m jtSeries) L' C' I') {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p) :
    ∃ (q q' : ℕ) (x x' : ℕ → ℕ), x 0 = 0 ∧ x' 0 = 0 ∧ (∀ i j, i < j → j ≤ q → x i < x j) ∧
      (∀ i j, i < j → j ≤ q' → x' i < x' j) ∧
      ∀ k, k ≤ q + q' → ∃ i₀ j₀, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (x i₀ + x' j₀ ≤ m →
          IsLeast {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
            (fun p => ι (coeff p (unitU m L' jtSeries))) d).order).toNat} (x i₀ + x' j₀)) := by
  obtain ⟨q, x, hx0, hxm, hUB, hUE, -, -⟩ := board_poleData he hweak h0 hL hs hirr ι hι
  obtain ⟨q', x', hx0', hxm', hUB', hUE', -, -⟩ := board_poleData he' hweak' h0' hL' hs hirr ι hι
  refine ⟨q, q', x, x', hx0, hx0', hxm, hxm', fun k hk => ?_⟩
  exact firstDegree_isLeast hxm hx0 hxm' hx0' _ _ m hUB hUB' hUE hUE' hk

/-- **The first degrees agree for boards with a common `G`.**  Let `(L₁, L₂)` and `(L₃, L₄)` be the two
readings of two boards of the same `M_H` (a source and a mate) whose products `G = U U'` agree through
degree `m`.  For every `k` the minima `min_{i+j=k}(x_i + x'_j)` of the two boards agree whenever both are
at most `m`: this is the equality of the first degrees from which the individual counts of the colors
are read. -/
theorem first_degree_common {C₃ I₃ C₄ I₄ : Finset (Fin (m + 1))} {e₃ : C₃ ≃ I₃} {e₄ : C₄ ≃ I₄}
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
    ∃ (q q' q₃ q₄ : ℕ) (x x' x₃ x₄ : ℕ → ℕ), x 0 = 0 ∧ x' 0 = 0 ∧ x₃ 0 = 0 ∧ x₄ 0 = 0 ∧
      (∀ i j, i < j → j ≤ q → x i < x j) ∧ (∀ i j, i < j → j ≤ q' → x' i < x' j) ∧
      (∀ i j, i < j → j ≤ q₃ → x₃ i < x₃ j) ∧ (∀ i j, i < j → j ≤ q₄ → x₄ i < x₄ j) ∧
      ∀ k, k ≤ q + q' → k ≤ q₃ + q₄ → ∃ i₀ j₀ i₁ j₁, i₀ + j₀ = k ∧ i₀ ≤ q ∧ j₀ ≤ q' ∧
        i₁ + j₁ = k ∧ i₁ ≤ q₃ ∧ j₁ ≤ q₄ ∧
        (∀ i j, i + j = k → i ≤ q → j ≤ q' → x i₀ + x' j₀ ≤ x i + x' j) ∧
        (∀ i j, i + j = k → i ≤ q₃ → j ≤ q₄ → x₃ i₁ + x₄ j₁ ≤ x₃ i + x₄ j) ∧
        (x i₀ + x' j₀ ≤ m → x₃ i₁ + x₄ j₁ ≤ m → x i₀ + x' j₀ = x₃ i₁ + x₄ j₁) := by
  obtain ⟨q, q', x, x', hx0, hx0', hxm, hxm', H1⟩ :=
    lem_threshold_boards he hweak h0 he' hweak' h0' hL hL' hs hirr ι hι
  obtain ⟨q₃, q₄, x₃, x₄, hx03, hx04, hx3m, hx4m, H2⟩ :=
    lem_threshold_boards he₃ hweak₃ h0₃ he₄ hweak₄ h0₄ hL₃ hL₄ hs hirr ι hι
  refine ⟨q, q', q₃, q₄, x, x', x₃, x₄, hx0, hx0', hx03, hx04, hxm, hxm', hx3m, hx4m,
    fun k hk hk' => ?_⟩
  obtain ⟨i₀, j₀, h1, h2, h3, h4, h5⟩ := H1 k hk
  obtain ⟨i₁, j₁, g1, g2, g3, g4, g5⟩ := H2 k hk'
  refine ⟨i₀, j₀, i₁, j₁, h1, h2, h3, g1, g2, g3, h4, g4, fun hF hH => ?_⟩
  have hS : {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L jtSeries)))
      (fun p => ι (coeff p (unitU m L' jtSeries))) d).order).toNat} =
      {d | d ≤ m ∧ k ≤ (-(prodCoeff (fun p => ι (coeff p (unitU m L₃ jtSeries)))
      (fun p => ι (coeff p (unitU m L₄ jtSeries))) d).order).toNat} := by
    ext d
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [← hG d hd]⟩
    · rintro ⟨hd, hk⟩; exact ⟨hd, by rwa [hG d hd]⟩
  have a1 := h5 hF
  have a2 := g5 hH
  rw [hS] at a1
  exact a1.unique a2

end Threshold

end SkewRestorationClock.Ribbon
