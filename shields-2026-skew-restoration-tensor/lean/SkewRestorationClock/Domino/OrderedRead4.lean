/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedRead4.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedRead3

/-!
# The reading of `eq:ordered-motion` at input `j`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:ordered-motion`, `eq:ordered-terms`).

* `read_six`: the coefficient at `z^m` of the six operators of `eq:ordered-motion` on `z^j` is
  `Σ_{s ≤ h} sixTerm`.
* `ordered_reading`: for the strips of a lift context there is a derivation `D` with
  `D (Z_{m - j}(j)) = Σ_{s ≤ h} sixTerm` for `1 ≤ ℓ < p`, `j < p`, `m < 3p`, `m + h + T = j + ℓ`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem coeff_cycApply_dvdJ (hp : 0 < p) {E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {J : ℕ}
    (hE : DvdJ J E) {j m : ℕ} (hj : j < p) (hm : m < J * p) :
    coeff m (cycApply E (X ^ j)) = 0 := by
  rw [coeff_cycApply_X_pow_lt hp E hj]
  have h := (PowerSeries.X_pow_dvd_iff.mp (hE ⟨m % p, Nat.mod_lt _ hp⟩ ⟨j, hj⟩))
    (m / p) (by rw [Nat.div_lt_iff_lt_mul hp]; exact hm)
  exact h

theorem read_six (hp : 0 < p) {Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    {h T ℓ j m : ℕ} (hℓ : ℓ < p) (hj : j < p) (hm : m + h + T = j + ℓ) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel Z v y = 0) :
    coeff m (cycApply (phaseMat p (cycApply Z (X ^ ℓ)) * C +
        phaseMat p (cycApply Ct (X ^ ℓ)) * Z + Z * phaseMat p (cycApply Cp (X ^ ℓ)) -
        Ct * phaseMat p (cycApply Z (X ^ ℓ)) - Z * phaseMat p (X ^ ℓ) * C -
        Ct * phaseMat p (X ^ ℓ) * Z) (X ^ j)) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j := by
  simp only [cycApply_sub, cycApply_add, map_sub, map_add]
  rw [win_one (Z := Z) (C := C) hp hℓ hj hm, win_two (Z := Z) (Ct := Ct) hp hℓ hj hm,
    win_three (Z := Z) (Ct := Ct) hp hℓ hj hm, win_four (Z := Z) (Cp := Cp) hp hℓ hj hm,
    win_five (Z := Z) (C := C) hp hℓ hj hm, win_six (Z := Z) (Ct := Ct) hp hℓ hj hm]
  have hsub : ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (2 * p),
        sixTerm p Z C Ct Cp s ((h : ℤ) + T - s) ℓ j := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) ?_
    intro s hs hn
    simp only [Finset.mem_Icc] at hs hn
    have hLZ : ∀ y : ℤ, Lv p Z s y = 0 := fun y => by
      unfold Lv sZ; exact hZ _ (by omega) _
    simp [sixTerm, hLZ]
  rw [hsub]
  simp only [sixTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **`eq:ordered-terms` for the strips of a lift context.**  For `1 ≤ ℓ < p`, `j < p`,
`m < 3p`, `m + h + T = j + ℓ`: a derivation `D` of the coefficient field with
`D (Z_{m - j}(j)) = Σ_{s ≤ h} sixTerm` at the red matrix `Z` and `C, C̃, C'`. -/
theorem ordered_reading (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) {h T ℓ j m : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hj : j < p) (hm : m + h + T = j + ℓ) (hm3 : m < 3 * p)
    (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
          sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
            ((h : ℤ) + T - s) ℓ j := by
  obtain ⟨D, Err, hErr, hid⟩ := ordered_motion_strips hp S₁ S₂ S₃ ℓ hℓ1
  refine ⟨D, ?_⟩
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, map_add] at h1
  rw [coeff_cycApply_dvdJ hp hErr hj (by omega), add_zero,
    read_six hp hℓ hj hm hh hZ, coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  exact h1

end SkewRestorationClock.Domino
