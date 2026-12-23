/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleListAlignment
import SkewRestorationBash.Exit.SingleLocalCentral
import SkewRestorationBash.Exit.SingleReflect

/-!
# The coefficient of the top overlap raw in terms of the local determinants

With the period rows `Rr = (local rows, central rows)` and columns `C₀ = (local, central)`,
`Cm = (local', central)`, the three block determinants of the corner are
`D₀ = a₋ · e`, `Dm = 𝓜 · e` and `Dt = a₊`.  The coefficient of `h_{np+w}` in `s_{E_n}` is therefore
`(-1)^N · e^n a₋ a₊ 𝓜^{n-1}`, which is nonzero exactly when the four local determinants are.
-/

namespace SkewRestorationBash

namespace PeriodBand

section Theta

variable {R : Type*} [CommRing R]

/-- The coefficient of the top raw as the signed product `e^n a₋ a₊ 𝓜^{n-1}` of the local
determinants, all taken at `h_k := 0`. -/
theorem top_raw_coefficient_local (h : ℤ → R) (hneg : ∀ d < 0, h d = 0) {p n' a₁ a₂ t : ℕ}
    (hp : 0 < p) (w : ℤ) (hw : 0 ≤ w)
    (Rl C₀l Cml : Fin a₁ → ℤ) (Rce Cc : Fin a₂ → ℤ) (Rt Ct : Fin t → ℤ)
    (hRl : ∀ i, Rl i ≤ w) (hCc : ∀ j, w < Cc j)
    (hRr : StrictMono (Fin.append Rl Rce)) (hRr0 : ∀ j, 0 ≤ Fin.append Rl Rce j)
    (hRrp : ∀ j, Fin.append Rl Rce j < p)
    (hRt : StrictMono Rt) (hRt0 : ∀ j, 0 ≤ Rt j) (hRtw : ∀ j, Rt j < w)
    (hC₀ : StrictMono (Fin.append C₀l Cc)) (hC₀pos : ∀ j, 0 < Fin.append C₀l Cc j)
    (hC₀p : ∀ j, Fin.append C₀l Cc j < p)
    (hCm : StrictMono (Fin.append Cml Cc)) (hCm0 : ∀ j, 0 ≤ Fin.append Cml Cc j)
    (hCmp : ∀ j, Fin.append Cml Cc j < p)
    (hCt : StrictMono Ct) (hCt0 : ∀ j, 0 ≤ Ct j) (hCtp : ∀ j, Ct j < p)
    (X Y : Finset ℤ)
    (hXmem : ∀ x, x ∈ X ↔ (x = ((n' + 1 : ℕ) : ℤ) * p + w ∨
      ∃ i, periodRows p n' (a₁ + a₂) t (Fin.append Rl Rce) Rt i = x))
    (hYmem : ∀ y, y ∈ Y ↔ (y = 0 ∨
      ∃ i, periodCols p n' (a₁ + a₂) t (Fin.append C₀l Cc) (Fin.append Cml Cc) Ct i = y))
    (hX : X.card = (a₁ + a₂) * (n' + 1) + t + 1) (hY : Y.card = (a₁ + a₂) * (n' + 1) + t + 1)
    (t' : R) :
    (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) t')
        (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)).det =
      (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0)
        (X.orderEmbOfFin hX) (Y.orderEmbOfFin hY)).det +
        t' * ((-1) ^ ((a₁ + a₂) * (n' + 1) + t) *
          (((rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rl C₀l).det *
              (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rce Cc).det) *
            ((rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rl Cml).det *
              (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rce Cc).det) ^ n' *
            (rawMatrix (Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0) Rt Ct).det)) := by
  have hk : 0 ≤ ((n' + 1 : ℕ) : ℤ) * p + w := by positivity
  have hneg0 : ∀ d < 0, Function.update h (((n' + 1 : ℕ) : ℤ) * p + w) 0 d = 0 := by
    intro d hd
    rw [Function.update_of_ne (by omega)]
    exact hneg d hd
  rw [top_raw_coefficient_of_lists h hneg hp w hw (Fin.append Rl Rce) (Fin.append C₀l Cc)
    (Fin.append Cml Cc) Rt Ct hRr hRr0 hRrp hRt hRt0 hRtw hC₀ hC₀pos hC₀p hCm hCm0 hCmp hCt hCt0
    hCtp X Y hXmem hYmem hX hY t',
    det_period_block _ hneg0 w Rl C₀l Rce Cc hRl hCc,
    det_period_block _ hneg0 w Rl Cml Rce Cc hRl hCc]

/-- Nonvanishing of the coefficient from the two inputs the paper states: the first-window
corner `e a₋` is nonzero (a true first window has `κ ≠ 0`), and the prime `Φ` does not divide
`a₋ a₊ 𝓜` (which forces `a₋ a₊ 𝓜 ≠ 0`). -/
theorem local_product_ne_zero [IsDomain R] (n' : ℕ) {e am ap M Φ : R} (hκ : e * am ≠ 0)
    (hΦ : ¬ Φ ∣ am * ap * M) : (am * e) * (M * e) ^ n' * ap ≠ 0 := by
  have h0 : am * ap * M ≠ 0 := fun h => hΦ (h ▸ dvd_zero Φ)
  have hamap : am * ap ≠ 0 := left_ne_zero_of_mul h0
  have hM : M ≠ 0 := right_ne_zero_of_mul h0
  have hap : ap ≠ 0 := right_ne_zero_of_mul hamap
  have ham : am ≠ 0 := left_ne_zero_of_mul hamap
  have he : e ≠ 0 := left_ne_zero_of_mul hκ
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ham he) (pow_ne_zero _ (mul_ne_zero hM he))) hap

end Theta

end PeriodBand

end SkewRestorationBash
