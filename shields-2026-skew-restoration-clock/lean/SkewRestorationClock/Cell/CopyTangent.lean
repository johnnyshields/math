/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.Deriv
import SkewRestorationClock.Compensation.Comp2Monic

/-!
# Tangency of the driver `z^p b` for the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `eq:free-first`: "the monic is fixed because its derivative is `ρ(u)`").

* `pderiv_of_linear`: for `f = c X_S + r` with `c, r` free of `X_S`, `∂_S f = c`;
* `CellIsCompose`: the cell `B = ω.compose A` (`ω` legal of pitch `p ≥ 2`, `A` a connected outer of
  span `1`) with the two strip shapes below `p` against a row outer `R` (`eq:strip`, `l(0) = l'(0) = 1`);
* `dchi_cell_zero`: for a derivation `D` with `D 𝓗 = 𝓗 z^p b` through degree `p + width`, `b`
  of degree `≤ width` and `ρ(b) = [z^w] (𝓗 Γ_R b) = 0`: `D χ_B = 0` (`Strip.deriv_chi_cell`);
* `tangent_of_cell`: with the linear form of the prime `P.schur`, `P` the profile of the cell,
  `FSmall P.schur (D P.schur)` (`Compensation.tangent_of_border_value`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip PowerSeries MvPolynomial

theorem pderiv_of_linear {S : ℕ+} {c r f : Lambda} (hfe : f = c * X S + r) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) : pderiv S f = c := by
  rw [hfe, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hcS,
    pderiv_eq_zero_of_notMem_vars hr]
  simp

/-- The cell as a composite `ω ∘ A` with its strip shapes below `p` against a row outer. -/
structure CellIsCompose (ω : MarkedInner) (p : ℕ) (A R : Diagram)
    (l l' : LambdaField⟦X⟧) : Prop where
  legal : ω.IsLegal
  period : ω.period = p
  two_le : 2 ≤ p
  connected : IsConnectedSkew A
  span_one : span A = 1
  l0 : coeff 0 l = 1
  l'0 : coeff 0 l' = 1
  strip : ∀ n, n < p →
    coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l)
  strip' : ∀ n, n < p →
    coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
      jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
      (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l')

/-- **`D χ_B = 0` for the cell and a driver `z^p b` with `ρ(b) = 0`** (`Strip.deriv_chi_cell`). -/
theorem dchi_cell_zero {ω : MarkedInner} {p : ℕ} {A R : Diagram} {l l' : LambdaField⟦X⟧}
    (C : CellIsCompose ω p A R l l') (D : DerOn LambdaField) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0)
    (hDH : ∀ n, n ≤ p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries * (PowerSeries.X ^ p * b)))
    (hρ : coeff ω.width (jtSeries * gammaPair (ω.compose R) * b) = 0) :
    D (coeff (p + ω.width) (jtSeries * diagU (ω.compose A))) = 0 := by
  have := deriv_chi_cell C.legal C.period C.two_le C.connected C.span_one D hb C.l0 C.l'0 C.strip
    C.strip' (by simpa using hDH)
  rw [one_mul] at this
  rw [this, hρ]

/-- **The driver is tangent to the normal of the prime of the cell.**  `P` is the profile of the
cell `ω ∘ A` (`P.schur = f` prime of span `L = p + width`, with the linear form of
`Grid.prime_form_of_profileOcc`), and `D` a derivation of `Frac Λ` with `D 𝓗 = 𝓗 z^p b` through
degree `p + width`, `ρ(b) = 0` and `D (∂_L f)` integral at `f`: `FSmall f (D f)`. -/
theorem tangent_of_cell {ω : MarkedInner} {p : ℕ} {A R : Diagram} {l l' : LambdaField⟦X⟧}
    (C : CellIsCompose ω p A R l l') {m : ℕ} (P : Profile (m + 1))
    (hP : cellProfile (ω.compose A) = ⟨m + 1, P⟩) (L : ℕ+) (hL : (L : ℕ) = SkewGluing.span P.cells)
    {R' : Lambda} (hlin : P.schur = pderiv L P.schur * MvPolynomial.X L + R') (hc : pderiv L P.schur ≠ 0)
    (hcL : L ∉ (pderiv L P.schur).vars) (hR : L ∉ R'.vars) (hf : Prime P.schur)
    (hspan : Prof.span P = p + ω.width)
    (D : DerOn LambdaField) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0)
    (hDH : ∀ n, n ≤ p + ω.width →
      coeff n (serD D jtSeries) = coeff n (jtSeries * (PowerSeries.X ^ p * b)))
    (hρ : coeff ω.width (jtSeries * gammaPair (ω.compose R) * b) = 0)
    (hloc : FLoc P.schur (D (algebraMap Lambda LambdaField (pderiv L P.schur)))) :
    FSmall P.schur (D (algebraMap Lambda LambdaField P.schur)) := by
  refine Compensation.tangent_of_border_value P L hL hlin hc hcL hR hf D ?_ hloc
  have h := dchi_cell_zero C D hb hDH hρ
  have e : coeff (Prof.span P) (valueV (Prof.span P)
      (Prof.properPaddedInverse P) jtSeries) =
      coeff (Prof.span P) (jtSeries * diagU (ω.compose A)) := by
    unfold valueV diagU
    rw [hP]
  rw [e, hspan]; exact h

end SkewRestorationClock.Cell
