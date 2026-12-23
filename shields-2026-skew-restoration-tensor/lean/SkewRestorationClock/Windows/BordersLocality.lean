/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersLocality.lean (incident-end signal or its nonvanishing support)
import SkewRestorationClock.Operators.Border
import SkewRestorationClock.Operators.Truncated
import SkewRestorationClock.Operators.Projection

/-!
# The end input of a board depends only on its selection below a cut

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, border comparison): "At a parent end the solve before the first selected opening
retains all intervening blocks ... The strict bound keeps the next selected opening outside the
prefix."

For a padded inverse `L` of a selection `(C, I)` of `M_H`, the input `U = e_0 - L M[·, 0]` satisfies
`U_0 = 1`, `U` is supported on `C`, and `∑_c M[ρ, c] U_c = 0` for `ρ ∈ I`.  Since `M[ρ, c] = 0` for
`c > ρ`, the equations at the rows below `p` involve only the entries below `p`.  So two boards of
`M_H` whose selections agree below `p`, and whose common prefix system has only the trivial
solution, have the same input in every degree `j < p` (`borderU_prefix`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewRestorationClock.Operators Matrix PowerSeries

variable {K : Type*} [Field K] {H : K⟦X⟧}

/-- The positions selected by `C ⊆ Fin (m + 1)`. -/
def posSet {m : ℕ} (C : Finset (Fin (m + 1))) : Set ℕ :=
  {c | ∃ h : c < m + 1, (⟨c, h⟩ : Fin (m + 1)) ∈ C}

/-- A vector on `Fin (m + 1)` extended by zero to `ℕ`. -/
def extVec {m : ℕ} (u : Fin (m + 1) → K) : ℕ → K := fun c => if h : c < m + 1 then u ⟨c, h⟩ else 0

theorem sum_mulMat_prefix {m p : ℕ} (u : Fin (m + 1) → K) (ρ : Fin (m + 1)) (hρ : (ρ : ℕ) < p)
    (hp : p ≤ m + 1) :
    ∑ c, mulMat m H ρ c * u c =
      ∑ c ∈ Finset.range p, (if c ≤ (ρ : ℕ) then coeff ((ρ : ℕ) - c) H else 0) * extVec u c := by
  have h1 : ∑ c, mulMat m H ρ c * u c = ∑ c ∈ Finset.range (m + 1),
      (if c ≤ (ρ : ℕ) then coeff ((ρ : ℕ) - c) H else 0) * extVec u c := by
    rw [← Fin.sum_univ_eq_sum_range (fun c => (if c ≤ (ρ : ℕ) then coeff ((ρ : ℕ) - c) H else 0) *
      extVec u c) (m + 1)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : (c : ℕ) < m + 1 := c.2
    simp only [mulMat, Matrix.of_apply, extVec, hc, ↓reduceDIte, Fin.eta]
  rw [h1]
  symm
  refine Finset.sum_subset (Finset.range_mono hp) fun c _ hc => ?_
  have : ¬ c ≤ (ρ : ℕ) := by
    have := Finset.mem_range.not.1 hc
    omega
  simp [this]

/-- **Prefix locality of the end input.** -/
theorem borderU_prefix {m m' p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K} {C I : Finset (Fin (m + 1))}
    {C' I' : Finset (Fin (m' + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (hL' : IsPaddedInverse (mulMat m' H) L' C' I') (h0 : (0 : Fin (m + 1)) ∉ C)
    (h0' : (0 : Fin (m' + 1)) ∉ C') (hp : p ≤ m + 1) (hp' : p ≤ m' + 1)
    (hC : ∀ c < p, c ∈ posSet C ↔ c ∈ posSet C') (hI : ∀ ρ < p, ρ ∈ posSet I ↔ ρ ∈ posSet I')
    (hker : ∀ z : ℕ → K, (∀ c < p, c ∉ posSet C → z c = 0) →
      (∀ ρ < p, ρ ∈ posSet I →
        ∑ c ∈ Finset.range p, (if c ≤ ρ then coeff (ρ - c) H else 0) * z c = 0) →
      ∀ c < p, z c = 0)
    {j : ℕ} (hj : j < p) :
    borderU (mulMat m H) L 0 ⟨j, by omega⟩ = borderU (mulMat m' H) L' 0 ⟨j, by omega⟩ := by
  set u := borderU (mulMat m H) L 0 with hu
  set u' := borderU (mulMat m' H) L' 0 with hu'
  have hz := hker (fun c => extVec u c - extVec u' c) ?_ ?_ j hj
  · have h1 : j < m + 1 := by omega
    have h2 : j < m' + 1 := by omega
    simp only [extVec, h1, h2, ↓reduceDIte] at hz
    exact sub_eq_zero.1 hz
  · intro c hc hcC
    have hcC' : c ∉ posSet C' := fun h => hcC ((hC c hc).2 h)
    by_cases hc0 : c = 0
    · subst hc0
      have e1 : u ⟨0, by omega⟩ = 1 := borderU_a (M := mulMat m H) (L := L) 0 hL.row_eq_zero h0
      have e2 : u' ⟨0, by omega⟩ = 1 := borderU_a (M := mulMat m' H) (L := L') 0 hL'.row_eq_zero h0'
      have h1 : 0 < m + 1 := by omega
      have h2 : 0 < m' + 1 := by omega
      simp only [extVec, h1, h2, ↓reduceDIte, e1, e2, sub_self]
    · have e1 : u ⟨c, by omega⟩ = 0 :=
        borderU_eq_zero (M := mulMat m H) (L := L) 0 hL.row_eq_zero
          (fun h => hcC ⟨by omega, h⟩) (fun h => hc0 (by simpa using congrArg Fin.val h))
      have e2 : u' ⟨c, by omega⟩ = 0 :=
        borderU_eq_zero (M := mulMat m' H) (L := L') 0 hL'.row_eq_zero
          (fun h => hcC' ⟨by omega, h⟩) (fun h => hc0 (by simpa using congrArg Fin.val h))
      have h1 : c < m + 1 := by omega
      have h2 : c < m' + 1 := by omega
      simp only [extVec, h1, h2, ↓reduceDIte, e1, e2, sub_self]
  · intro ρ hρ hρI
    have hρI' : ρ ∈ posSet I' := (hI ρ hρ).1 hρI
    obtain ⟨hρm, hρm'⟩ : ρ < m + 1 ∧ ρ < m' + 1 := ⟨by omega, by omega⟩
    have e1 := sum_mul_borderU_of_mem (M := mulMat m H) (0 : Fin (m + 1)) hL
      (i := ⟨ρ, hρm⟩) (by obtain ⟨h, hh⟩ := hρI; exact hh)
    have e2 := sum_mul_borderU_of_mem (M := mulMat m' H) (0 : Fin (m' + 1)) hL'
      (i := ⟨ρ, hρm'⟩) (by obtain ⟨h, hh⟩ := hρI'; exact hh)
    rw [sum_mulMat_prefix u ⟨ρ, hρm⟩ hρ hp] at e1
    rw [sum_mulMat_prefix u' ⟨ρ, hρm'⟩ hρ hp'] at e2
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [e1, e2, sub_zero]

/-- The board of the turned inverse: `antiT L` is a padded inverse of `M_H` for the reversed
selection. -/
theorem isPaddedInverse_antiT {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m H) L C I) :
    IsPaddedInverse (mulMat m H) (antiT L) (I.map Fin.revPerm.toEmbedding)
      (C.map Fin.revPerm.toEmbedding) := by
  have := hL.antiT
  rwa [antiT_mulMat] at this

/-- **Suffix locality of the turned input.**  The coefficients of `U^* = unitU (antiT L)` in degrees
below `p` depend only on the selection within `p` of the top: the turned boards are prefix boards
for the reversed selections. -/
theorem unitU_antiT_prefix {m m' p : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) K} {C I : Finset (Fin (m + 1))}
    {C' I' : Finset (Fin (m' + 1))} (hL : IsPaddedInverse (mulMat m H) L C I)
    (hL' : IsPaddedInverse (mulMat m' H) L' C' I') (hlast : Fin.last m ∉ I)
    (hlast' : Fin.last m' ∉ I') (hp : p ≤ m + 1) (hp' : p ≤ m' + 1)
    (hC : ∀ c < p, c ∈ posSet (I.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (I'.map Fin.revPerm.toEmbedding))
    (hI : ∀ ρ < p, ρ ∈ posSet (C.map Fin.revPerm.toEmbedding) ↔
      ρ ∈ posSet (C'.map Fin.revPerm.toEmbedding))
    (hker : ∀ z : ℕ → K, (∀ c < p, c ∉ posSet (I.map Fin.revPerm.toEmbedding) → z c = 0) →
      (∀ ρ < p, ρ ∈ posSet (C.map Fin.revPerm.toEmbedding) →
        ∑ c ∈ Finset.range p, (if c ≤ ρ then coeff (ρ - c) H else 0) * z c = 0) →
      ∀ c < p, z c = 0)
    {j : ℕ} (hj : j < p) :
    coeff j (unitU m (antiT L) H) = coeff j (unitU m' (antiT L') H) := by
  have h0 : (0 : Fin (m + 1)) ∉ I.map Fin.revPerm.toEmbedding := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, not_exists, not_and]
    intro x hx hx0
    apply hlast
    have : x = Fin.last m := by
      have := congrArg Fin.rev hx0
      simpa using this
    rwa [← this]
  have h0' : (0 : Fin (m' + 1)) ∉ I'.map Fin.revPerm.toEmbedding := by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, not_exists, not_and]
    intro x hx hx0
    apply hlast'
    have : x = Fin.last m' := by
      have := congrArg Fin.rev hx0
      simpa using this
    rwa [← this]
  have := borderU_prefix (isPaddedInverse_antiT hL) (isPaddedInverse_antiT hL') h0 h0' hp hp' hC hI
    hker hj
  rw [borderU_eq_unitU, borderU_eq_unitU] at this
  simpa [coeffVec] using this

end SkewRestorationClock.Windows
