/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellComp.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionN20Nesting

/-!
# The terminal value of an occurrence component, up to sign

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = t = 1`).

The Schur function of a component of an occurrence (`ProfileOcc`) is `ε f` with `ε = ±1`
(`compProfile_schur_occ`).  `hφ_of_component_sign` is `hφ_of_component` for a component whose Schur
function is `ε f`: the terminal value of the board of the component is `f / c`, small at `f`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Probes SkewRestorationClock.Cell
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon PowerSeries

/-- **The Schur function of an occurrence component is `± f`.** -/
theorem compProfile_schur_occ {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {k : ℕ} (hk : k < O.r) :
    (compProfile (O.flags.comp k hk)).schur = f ∨ (compProfile (O.flags.comp k hk)).schur = -f := by
  obtain ⟨ε, hε⟩ := O.occ_eq k hk
  rw [compProfile_schur]
  rw [hε]
  rcases Int.units_eq_one_or ε with h | h <;> rw [h]
  · left; simp
  · right; simp

/-- **`hφ` of `cellChild` for a component board whose Schur function is `± f`.** -/
theorem hφ_of_component_sign {n : ℕ} (Q : Profile n) {B : Diagram} {v : ℤ × ℤ}
    (hcells : Q.cells = translate v B) {fpr c r : Lambda} {Sp : ℕ+}
    (hfe : fpr = c * MvPolynomial.X Sp + r) (hc : c ≠ 0) (hcS : Sp ∉ c.vars) (hr : Sp ∉ r.vars)
    (hQ : Q.schur = fpr ∨ Q.schur = -fpr) (hS : (Sp : ℕ) = SkewGluing.span Q.cells)
    (hSf : Sp ∈ fpr.vars) :
    FSmall fpr (coeff (Prof.span (cellProfile B).2)
      (valueV (Prof.span (cellProfile B).2) (bdL B) jtSeries)) := by
  have hcp : cellProfile B = ⟨n, Q⟩ := cellProfile_of_eq_translate (eq_translate_symm hcells)
  have key : coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      algebraMap Lambda LambdaField fpr / algebraMap Lambda LambdaField c := by
    rcases hQ with hQ | hQ
    · exact chi_properPadded_eq Q hfe hcS hr hQ hS
    · have h1 := chi_properPadded_eq Q (f := -fpr) (c := -c) (r := -r) (S := Sp)
        (by rw [hfe]; ring) (by rwa [MvPolynomial.vars_neg]) (by rwa [MvPolynomial.vars_neg]) hQ hS
      rw [h1, map_neg, map_neg, neg_div_neg_eq]
  have e : coeff (Prof.span (cellProfile B).2)
      (valueV (Prof.span (cellProfile B).2) (bdL B) jtSeries) =
      coeff (Prof.span Q) (valueV (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) := by
    unfold bdL
    rw [hcp]
  rw [e, key]
  exact fsmall_chidef hSf hcS hc

/-- **`hφ` of `cellChild` for the half-turn of a component board whose Schur function is `± f`.**
`Q.cells` is a translate of `ω ∘ D`; the end is `ω^* ∘ D^*`. -/
theorem hφ_of_component_sign_rot {n : ℕ} (Q : Profile n) {ω : MarkedInner} {D : Diagram}
    {v : ℤ × ℤ} (hD : IsConnectedSkew D) (hcells : Q.cells = translate v (ω.compose D))
    {fpr c r : Lambda} {Sp : ℕ+} (hfe : fpr = c * MvPolynomial.X Sp + r) (hc : c ≠ 0)
    (hcS : Sp ∉ c.vars) (hr : Sp ∉ r.vars) (hQ : Q.schur = fpr ∨ Q.schur = -fpr)
    (hS : (Sp : ℕ) = SkewGluing.span Q.cells) (hSf : Sp ∈ fpr.vars) :
    FSmall fpr (coeff (Prof.span (cellProfile (ω.rotate.compose (rotate D))).2)
      (valueV (Prof.span (cellProfile (ω.rotate.compose (rotate D))).2)
        (bdL (ω.rotate.compose (rotate D))) jtSeries)) := by
  have hv : ∃ v', Q.rotate.cells = translate v' (ω.rotate.compose (rotate D)) := by
    refine ⟨(((n : ℕ) : ℤ), Q.xi 0 + ((n : ℕ) : ℤ) - 1) + -v, ?_⟩
    rw [Profile.cells_rotate, hcells, SkewGluing.rotate_translate_eq,
      SkewGluing.translate_translate, ← MarkedInner.rotate_compose hD.2.1 ω]
  obtain ⟨v', hv'⟩ := hv
  refine hφ_of_component_sign Q.rotate hv' hfe hc hcS hr ?_ ?_ hSf
  · rw [Profile.schur_rotate]; exact hQ
  · rw [show SkewGluing.span Q.rotate.cells = Prof.span Q.rotate from Prof.span_cells,
      Domino.span_rotate_eq]
    exact hS.trans Prof.span_cells

end SkewRestorationClock.Grid
