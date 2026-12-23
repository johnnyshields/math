/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionDriver
import SkewRestorationClock.Strip.Low

/-!
# A driver starting at the pitch fixes the port value and the coarse monic

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input» (`lem:free-action`: "The
low scalar `α_E` is fixed", "the coarse letters through `t` are fixed") and «Inputs of a marked strip»
(`lem:strip`: "`α_L ≠ 0` depends only on the marked inner and low letters").

`dlow_of_driver`: a derivation with `D H = H f` through degree `w` and `f` starting at `p > w` kills `h_0, …, h_w`.
`driver_fixes_monic`: such a derivation with `D χ_{A∘L} = 0` kills the port value `σ_s` (`Strip.deriv_sigma0`) and the
coarse monic `χ_A(c) = [z^M] c l` (`dcoarse_of_dchi`, with `α = χ_{S_1} / c_1` killed by `Strip.alpha_low`), the two
hypotheses `hDσ`, `hDχ` of `Strip.dlog_terminal`.  `dlog_terminal_of_driver` is `Strip.dlog_terminal` with them derived.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries

theorem dlow_of_driver {w p : ℕ} (hw : w < p) (D : Ribbon.DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDH : ∀ n, n ≤ w → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0) : ∀ i ≤ w, D (coeff i jtSeries) = 0 := by
  intro i hi
  have h := hDH i hi
  rw [coeff_serD, coeff_mul] at h
  rw [h]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hfs x.2 (by omega), mul_zero]

variable {ω : MarkedInner} {s t p : ℕ} {A R : Diagram} {M N : ℕ} {l c : LambdaField⟦X⟧}

theorem driver_fixes_monic (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : Ribbon.DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0)
    (hDchiA : D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0) :
    D (coeff s (diagSignal (ω.compose R) (xPortLabel ω.case))) = 0 ∧ D (coeff M (c * l)) = 0 := by
  have hw : ω.width < p := by
    have := hω.2.2.1.2
    have : (ω.width : ℤ) < p := by rw [← hp]; exact this
    exact_mod_cast this
  have hM : 1 ≤ M := by rw [← hspA]; exact Words.span_pos hA
  have hD : ∀ i ≤ ω.width, D (coeff i jtSeries) = 0 :=
    dlow_of_driver hw D (fun n hn => hDH n (by nlinarith [Nat.zero_le (M * p)])) hfs
  have hσ0 := deriv_sigma0 hω hp hf hph hR hspR (by omega) D hD
  refine ⟨hσ0, ?_⟩
  obtain ⟨hc1, hχ1, hform⟩ := chi_formula hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM
  have hα := alpha_low hω hp hf hph hR hspR (by omega) hRrow hσ hHc D hD
  exact dcoarse_of_dchi D (div_ne_zero hχ1 hc1) hα hform hDchiA

/-- **`Strip.dlog_terminal` for a driver starting at the pitch**: the hypotheses `hDσ`, `hDχ` are consequences of
`D χ_{A∘L} = 0`. -/
theorem dlog_terminal_of_driver (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : Ribbon.DerOn LambdaField) {f : LambdaField⟦X⟧}
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * f))
    (hfs : ∀ n, n < p → coeff n f = 0)
    (hDchiA : D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0) :
    ∀ n, n ≤ M * p + ω.width →
      coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
        coeff n ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
            serD D (diagU (ω.compose R) * gridExpand p l)) -
          (coeff M (c * l) / coeff 1 c) * coeff n
            (((X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))) *
              (diagU (ω.compose R) * gridExpand p l +
                PowerSeries.C (coeff M (c * l) / coeff 1 c) *
                  (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))))⁻¹) *
              ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
                serD D (diagU (ω.compose R) * gridExpand p l))) := by
  obtain ⟨hDσ, hDχ⟩ := driver_fixes_monic hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX
    hlM D hDH hfs hDchiA
  exact dlog_terminal hω hp hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM D hDσ hDχ hDH hfs

end SkewRestorationClock.Grid
