-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/Components.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Coincident.Chart.ChartBorder
import SkewRibbonPeriod.Coincident.Chart.PortRatio

/-!
# Internal marked components and their port ratio

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; the display
`q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}`).

An internal marked component `B_i` of the coincident source is the square block
`markedBlock g u lo x Jv Kv = (topE (Jv j) (Kv k))` of one marked band; `bandSchur` is its
determinant `s_{B_i}` and `portRatio` the entry `(M⁻¹)_{k0,j0}` at the port row residue `u` and
column residue `0`.  `portRatio_eq_derivative` states that this entry is the relative change of
`s_{B_i}` under a shift of the one variable `h_u`, as in the paper.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of one internal marked band. -/
def markedBlock (g u : ℕ) (lo x : ℕ → K) (Jv Kv : n → ℕ) : Matrix n n K :=
  Matrix.of fun j k => topE g u lo x (Jv j) (Kv k)

/-- The Schur function of an internal marked component, as the band determinant. -/
def bandSchur (g u : ℕ) (lo x : ℕ → K) (Jv Kv : n → ℕ) : K := (markedBlock g u lo x Jv Kv).det

/-- The port ratio `q = (M⁻¹)_{0,u}` of the band. -/
noncomputable def portRatio (g u : ℕ) (lo x : ℕ → K) (Jv Kv : n → ℕ) (j0 k0 : n) : K :=
  (markedBlock g u lo x Jv Kv)⁻¹ k0 j0

theorem markedBlock_update {g u : ℕ} (hu : u < g) (hu0 : 0 < u) {Jv Kv : n → ℕ}
    (hJ : ∀ j, Jv j ≤ u) (hK : ∀ k, Kv k ≤ u) (hJi : Function.Injective Jv)
    (hKi : Function.Injective Kv) {j0 k0 : n} (hj0 : Jv j0 = u) (hk0 : Kv k0 = 0)
    (lo x : ℕ → K) (c : K) :
    markedBlock g u (Function.update lo u (lo u + c)) x Jv Kv =
      markedBlock g u lo x Jv Kv + Matrix.single j0 k0 c := by
  ext j k
  simp only [markedBlock, of_apply, Matrix.add_apply]
  have hJg := hJ j
  have hKg := hK k
  by_cases hc : j = j0 ∧ k = k0
  · obtain ⟨rfl, rfl⟩ := hc
    have h1 : u % g = u := Nat.mod_eq_of_lt hu
    simp [topE, hn, hj0, hk0, h1, hu, hu0.ne']
  · have hne : ¬ (Jv j = u ∧ Kv k = 0) := fun ⟨e1, e2⟩ =>
      hc ⟨hJi (e1.trans hj0.symm), hKi (e2.trans hk0.symm)⟩
    have hs : Matrix.single j0 k0 c j k = 0 := by
      rw [Matrix.single_apply_of_ne]
      intro ⟨e1, e2⟩
      exact hc ⟨e1.symm, e2.symm⟩
    rw [hs, add_zero]
    unfold topE hn
    by_cases hm : Jv j < Kv k ∨ Jv j % g < Kv k % g
    · simp [hm]
    · have hl : ¬ (Jv j < Kv k) := fun h => hm (Or.inl h)
      have hmne : Jv j - Kv k ≠ u := fun h => hne ⟨by omega, by omega⟩
      simp only [hm, ↓reduceIte]
      by_cases h0 : Jv j - Kv k = 0
      · simp [h0]
      · have hlt : Jv j - Kv k < g := by omega
        simp [h0, hlt, Function.update_of_ne hmne]

/-- The port ratio is the relative change of the band determinant under a shift of `h_u`. -/
theorem portRatio_eq_derivative {g u : ℕ} (hu : u < g) (hu0 : 0 < u) {Jv Kv : n → ℕ}
    (hJ : ∀ j, Jv j ≤ u) (hK : ∀ k, Kv k ≤ u) (hJi : Function.Injective Jv)
    (hKi : Function.Injective Kv) {j0 k0 : n} (hj0 : Jv j0 = u) (hk0 : Kv k0 = 0)
    (lo x : ℕ → K) (hM : bandSchur g u lo x Jv Kv ≠ 0) (c : K) :
    (bandSchur g u (Function.update lo u (lo u + c)) x Jv Kv - bandSchur g u lo x Jv Kv) /
        bandSchur g u lo x Jv Kv = c * portRatio g u lo x Jv Kv j0 k0 := by
  unfold bandSchur portRatio at *
  rw [markedBlock_update hu hu0 hJ hK hJi hKi hj0 hk0 lo x c]
  exact port_ratio _ hM k0 j0 c

end SkewRibbonPeriod
