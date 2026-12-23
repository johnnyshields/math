/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NormalProfiles.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.NormalGen
import SkewRestorationClock.Grid.TrialLow
import SkewRestorationClock.Compensation.Comp2PrimeOcc

/-!
# `lem:calibration` for profiles with occurrences

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): the maximum prime of a profile with occurrences has the form
`f = c X_s + r`, `c ≠ 0`, `c`, `r` free of `h_s`.

* `occ_of_profile`: the occurrence hypothesis of `MateData` for a `ProfileOcc` (`mate_occ_eq`);
* `prime_form_of_profileOcc`: `f = c X_s + r` for a `ProfileOcc` of a prime with `∂_s f ∉ (f)`
  (`Compensation.prime_linear_of_mate`; the letter `h_s` occurs in `f` because `∂_s f ≠ 0`);
* `lem_calibration_of_profiles`: `lem_calibration_of_border_inputs_gen` with `hε₁`, `hε₂`, `hfe`,
  `hc`, `hcS`, `hrS` discharged.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation PowerSeries MvPolynomial

/-- The occurrence hypothesis of `MateData` for a `ProfileOcc`. -/
theorem occ_of_profile {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s) :
    ∀ k, k < O.r → ∃ ε : ℤˣ, occMinor O.mate.Qr O.mate.Qc O.mate.a O.mate.e k =
      ((ε : ℤ) : Lambda) * f := fun k hk => O.mate_occ_eq hk

/-- **The prime of a profile with occurrences is `c X_s + r`.** -/
theorem prime_form_of_profileOcc {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) :
    ∃ c r : Lambda, f = c * X s.toPNat' + r ∧ c ≠ 0 ∧ s.toPNat' ∉ c.vars ∧
      s.toPNat' ∉ r.vars := by
  have htop : s.toPNat' ∈ f.vars := by
    by_contra h
    exact hd (by rw [pderiv_eq_zero_of_notMem_vars h]; exact Ideal.zero_mem _)
  exact prime_linear_of_mate O.mate hs O.r_pos htop (occ_of_profile O)

/-- **`lem:calibration` over `Frac Λ` for profiles with occurrences of a prime with
`∂_s f ∉ (f)`.**  Compared with `lem_calibration_of_border_inputs_gen`, the occurrence hypotheses and
the linear form `f = c X_s + r` are derived. -/
theorem lem_calibration_of_profiles {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det) {p w t : ℕ} (hp : p ≠ 0)
    {largeP largeM : ℕ → ℕ → Prop} (hposP : ∀ a l, largeP a l → 0 < a)
    (hposM : ∀ a l, largeM a l → 0 < a) {Rp Rm : PowerSeries LambdaField}
    (hp0 : constantCoeff Rp = 1) (hm0 : constantCoeff Rm = 1)
    (hprod : GriddedBelow p (t * p) (Rp * Rm)) (hextp : ExtendsThrough p w largeP Rp)
    (hextm : ExtendsThrough p w largeM Rm)
    (hbounds : ∀ m, m < t * p → m < s ∧ m < O₂.a 1)
    (hin : ∀ m, m < t * p → BorderInput O₁ O₂ s.toPNat' p m Rp) :
    GriddedBelow p (t * p + 1) Rp ∧ GriddedBelow p (t * p + 1) Rm := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O₂ hs hd
  exact lem_calibration_of_border_inputs_gen hf hfs hs hd O₁ O₂ hM hMne hP (occ_of_profile O₁)
    (occ_of_profile O₂) hfe hc hcS hrS hp hposP hposM hp0 hm0 hprod hextp hextm hbounds hin

end SkewRestorationClock.Grid
