/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GridRationality

/-!
# Coarse-only grid unknowns: constants of a derivation

The coarse field of a residue is the field of constants of the spectator derivation.  The constants
of a derivation of a field form a subfield, so `grid_unknowns_rational` applies with that subfield:
if the probe functionals that enter the contact equations and the constant term of the coframe
are annihilated by a derivation, so is every grid unknown.

Sorry-free.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

namespace Rational

open PeriodicModule

variable {K : Type*} [Field K]

/-- A function `K → K` that is additive and satisfies the Leibniz rule.  Stated without
reference to `Derivation` so that it applies to any presentation of the field. -/
structure IsDer (δ : K → K) : Prop where
  add : ∀ a b, δ (a + b) = δ a + δ b
  leibniz : ∀ a b, δ (a * b) = a * δ b + b * δ a

theorem IsDer.zero {δ : K → K} (h : IsDer δ) : δ 0 = 0 := by
  have := h.add 0 0
  simpa using this

theorem IsDer.one {δ : K → K} (h : IsDer δ) : δ 1 = 0 := by
  have := h.leibniz 1 1
  simp at this
  exact this

theorem IsDer.neg {δ : K → K} (h : IsDer δ) (a : K) : δ (-a) = - δ a := by
  have := h.add a (-a)
  rw [add_neg_cancel, h.zero] at this
  linear_combination -this

theorem IsDer.inv {δ : K → K} (h : IsDer δ) {a : K} (ha : a ≠ 0) (h0 : δ a = 0) :
    δ a⁻¹ = 0 := by
  have := h.leibniz a a⁻¹
  rw [mul_inv_cancel₀ ha, h.one, h0] at this
  have h3 : a * δ a⁻¹ = 0 := by linear_combination -this
  exact (mul_eq_zero.mp h3).resolve_left ha

/-- The field of constants of a derivation. -/
def constSubfield {δ : K → K} (hδ : IsDer δ) : Subfield K where
  carrier := {x | δ x = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [hδ.leibniz, ha, hb]; simp
  one_mem' := hδ.one
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [hδ.add, ha, hb, add_zero]
  zero_mem' := hδ.zero
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [hδ.neg, ha, neg_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    by_cases h : a = 0
    · simp [h, hδ.zero]
    · exact hδ.inv h ha

/-- **The grid unknowns of an actual coframe are coarse-only.**  If a derivation `δ` kills the
probe functionals `g₀(m p + r)` and `rawProdCoeff raw g₀ (m p + r)` for `m < M`, `r < p`, and the
constant term of the coframe, then it kills every grid unknown `U_k`, `k < M`, with
`g = g₀ · U(z^p)` below `M p`. -/
theorem grid_unknowns_coarse {δ : K → K} (hδ : IsDer δ) {d : ℕ} {I' C' : Type*} [Fintype I']
    [Fintype C'] [DecidableEq I'] [DecidableEq C'] (raw : ℕ → K) (rows : I' ↪ Fin (d + 1))
    (cols : C' ↪ Fin (d + 1)) (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i)
    {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (hc : ∀ m r, m < M → r < p → δ (g₀ (m * p + r)) = 0)
    (hd : ∀ m r, m < M → r < p → δ (rawProdCoeff raw g₀ (m * p + r)) = 0)
    (hg0 : δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0) = 0) :
    ∃ U : ℕ → K, U 0 = columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  classical
  let cF : ℕ → ℕ → constSubfield hδ := fun m r =>
    if h : m < M ∧ r < p then ⟨g₀ (m * p + r), hc m r h.1 h.2⟩ else 0
  let dF : ℕ → ℕ → constSubfield hδ := fun m r =>
    if h : m < M ∧ r < p then ⟨rawProdCoeff raw g₀ (m * p + r), hd m r h.1 h.2⟩ else 0
  obtain ⟨U, hU0, hU, hUF⟩ := grid_unknowns_rational (F := constSubfield hδ) raw rows cols B hAB
    hBA hp hM hdM hI hC hA hcol hrow hg₀ h0 cF dF
    (fun m r hm hr => by simp only [cF]; rw [dif_pos ⟨hm, hr⟩]; rfl)
    (fun m r hm hr => by simp only [dF]; rw [dif_pos ⟨hm, hr⟩]; rfl)
    ⟨_, hg0⟩ rfl
  exact ⟨U, hU0, hU, fun k hk => by
    obtain ⟨f, hf⟩ := hUF k hk
    rw [hf]; exact f.2⟩

/-- **Contact-position form of `grid_unknowns_coarse`.**  The derivation is required to kill the
probe functionals only at the positions the contact equations read: `g₀(m p + r)` for `m ≤ j` at the
absent columns `(j, r)`, and `rawProdCoeff raw g₀ (m p + r)` for `m ≤ j` at the retained rows
`(j, r)` outside `I`. -/
theorem grid_unknowns_coarse_contact {δ : K → K} (hδ : IsDer δ) {d : ℕ} {I' C' : Type*}
    [Fintype I'] [Fintype C'] [DecidableEq I'] [DecidableEq C'] (raw : ℕ → K)
    (rows : I' ↪ Fin (d + 1)) (cols : C' ↪ Fin (d + 1)) (B : Matrix C' I' K)
    (hAB : (Shields.toeplitzLower raw (d + 1)).submatrix rows cols * B = 1)
    (hBA : B * (Shields.toeplitzLower raw (d + 1)).submatrix rows cols = 1)
    {p : ℕ} {I C : Finset ℕ} {M : ℕ} (hp : 0 < p) (hM : 0 < M) (hdM : d + 1 = M * p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw)
    (hcol : ∀ k : Fin (d + 1), k ∈ Set.range cols → k.val < M * p →
      k.val % p = 0 ∨ k.val % p ∈ C)
    (hrow : ∀ j, j < M → ∀ i ∈ I, ∃ r, (rows r).val = j * p + i)
    {g₀ : ℕ → K} (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1)
    (hc : ∀ j r, (j, r) ∈ absentColumns p M C cols → ∀ m, m ≤ j → δ (g₀ (m * p + r)) = 0)
    (hd : ∀ j r, (j, r) ∈ extraRows p M I rows → ∀ m, m ≤ j →
      δ (rawProdCoeff raw g₀ (m * p + r)) = 0)
    (hg0 : δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
      (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0) = 0) :
    ∃ U : ℕ → K, U 0 = columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) 0 ∧
      (∀ n, n < M * p → columnCoefficients (creationColumn (embeddedNegativeInverse rows cols B)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) n =
        ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) ∧
      ∀ k, k < M → δ (U k) = 0 := by
  classical
  let cF : ℕ → ℕ → constSubfield hδ := fun m r =>
    if h : ∃ j, (j, r) ∈ absentColumns p M C cols ∧ m ≤ j then
      ⟨g₀ (m * p + r), hc _ r h.choose_spec.1 m h.choose_spec.2⟩ else 0
  let dF : ℕ → ℕ → constSubfield hδ := fun m r =>
    if h : ∃ j, (j, r) ∈ extraRows p M I rows ∧ m ≤ j then
      ⟨rawProdCoeff raw g₀ (m * p + r), hd _ r h.choose_spec.1 m h.choose_spec.2⟩ else 0
  obtain ⟨U, hU0, hU, hUF⟩ := grid_unknowns_rational_contact (F := constSubfield hδ) raw rows cols
    B hAB hBA hp hM hdM hI hC hA hcol hrow hg₀ h0 cF dF
    (fun j r hjr m hm => by
      simp only [cF]; rw [dif_pos ⟨j, hjr, hm⟩]; rfl)
    (fun j r hjr m hm => by
      simp only [dF]; rw [dif_pos ⟨j, hjr, hm⟩]; rfl)
    ⟨_, hg0⟩ rfl
  exact ⟨U, hU0, hU, fun k hk => by
    obtain ⟨f, hf⟩ := hUF k hk
    rw [hf]; exact f.2⟩

/-- The product-with-raw coefficient of the periodic module is the Cauchy convolution used for
the residue-field coframes. -/
theorem rawProdCoeff_eq_convCoeff {R : Type*} [Field R] (a b : ℕ → R) (n : ℕ) :
    rawProdCoeff a b n = Shields.convCoeff a b n := rfl

end Rational

end SkewRestorationBash
