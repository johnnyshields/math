-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedNumWaveRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedNumWaveRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedNumWaveRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedCompressNumWave

/-!
# The raised rows hit by a numerator wave

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` for an outside
input of numerator kind: a wave `ε z^{ℓ r + ψ}` in the numerator meets the raised fixed rows
`Q + y r + B₀(c)` exactly at the block `y = k + ℓ - M - τ'` and the phase `B₀(c) = β'`, where
`Q + β' = (M + τ') r + ψ`.  The sum over the fixed index collapses to one coefficient of the
row record `ℓ_c`.

* `numWaveRow_eq`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewRibbonRecognition.Comparison

variable {K : Type*} [CommRing K] {k' : ℕ}

theorem eq_of_mul_add_eq {r X Y a b : ℕ} (ha : a < r) (hb : b < r)
    (h : X * r + a = Y * r + b) : X = Y ∧ a = b := by
  have hXY : X = Y := by
    rcases lt_trichotomy X Y with h1 | h1 | h1
    · have := Nat.mul_le_mul_right r (show X + 1 ≤ Y by omega)
      rw [add_mul, one_mul] at this
      omega
    · exact h1
    · have := Nat.mul_le_mul_right r (show Y + 1 ≤ X by omega)
      rw [add_mul, one_mul] at this
      omega
  subst hXY
  exact ⟨rfl, by omega⟩

theorem raised_row_iff {M r Q ℓ ψ β' τ' k y c : ℕ} (hβ' : β' < r) (hc : c < r)
    (hQβ' : Q + β' = (M + τ') * r + ψ) :
    k * r + (ℓ * r + ψ) = Q + (y * r + c) ↔ c = β' ∧ y + M + τ' = k + ℓ := by
  constructor
  · intro h
    have h' : (k + ℓ) * r + β' = (y + M + τ') * r + c := by
      rw [add_mul, add_mul, add_mul]; rw [add_mul] at hQβ'; omega
    obtain ⟨h1, h2⟩ := eq_of_mul_add_eq hβ' hc h'
    exact ⟨h2.symm, h1.symm⟩
  · rintro ⟨h1, h2⟩
    subst h1
    have : (y + M + τ') * r = (k + ℓ) * r := by rw [h2]
    rw [add_mul, add_mul] at this
    rw [add_mul] at hQβ'
    rw [add_mul] at this
    omega

/-- **The raised rows hit by a numerator wave.** -/
theorem numWaveRow_eq (M v r Q ℓ ψ β' τ' k J : ℕ) (B₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hβ' : β' < r) (hQβ' : Q + β' = (M + τ') * r + ψ) (hℓ : ℓ ≤ M) (hk : k + 1 ≤ M)
    (ell : Fin k' → K⟦X⟧) :
    ∑ p : FixIdx M v B₀,
        (if p.1.1.val ≤ J then coeff (J - p.1.1.val) (ell p.1.2) else 0) *
          (if k * r + (ℓ * r + ψ) = Q + (p.1.1.val * r + B₀ p.1.2) then 1 else 0)
      = ∑ b : Fin k', if B₀ b = β' then
          (if M + τ' ≤ k + ℓ ∧ k + ℓ - (M + τ') ≤ J then
            coeff (J - (k + ℓ - (M + τ'))) (ell b) else 0) else 0 := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (FixIdx M v B₀)) (fun p => p.1.2)
    (fun p => (if p.1.1.val ≤ J then coeff (J - p.1.1.val) (ell p.1.2) else 0) *
          (if k * r + (ℓ * r + ψ) = Q + (p.1.1.val * r + B₀ p.1.2) then 1 else 0))]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : B₀ b = β'
  · rw [if_pos hb]
    by_cases hc : M + τ' ≤ k + ℓ ∧ k + ℓ - (M + τ') ≤ J
    · rw [if_pos hc]
      have hrow : k + ℓ - (M + τ') < M + 1 := by omega
      have hret : Retained M v B₀ (⟨k + ℓ - (M + τ'), hrow⟩, b) := Or.inl (by
        show k + ℓ - (M + τ') < M
        omega)
      rw [Finset.sum_eq_single (⟨(⟨k + ℓ - (M + τ'), hrow⟩, b), hret⟩ : FixIdx M v B₀)]
      · simp only
        rw [if_pos hc.2, if_pos ((raised_row_iff hβ' (hB b) hQβ').mpr ⟨hb, by omega⟩), mul_one]
      · intro p hp hne
        rw [Finset.mem_filter] at hp
        have hpb : p.1.2 = b := hp.2
        have : ¬ (k * r + (ℓ * r + ψ) = Q + (p.1.1.val * r + B₀ p.1.2)) := by
          intro heq
          have := ((raised_row_iff hβ' (hB p.1.2) hQβ').mp heq).2
          apply hne
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext; show p.1.1.val = k + ℓ - (M + τ'); omega
          · exact hpb
        rw [if_neg this, mul_zero]
      · intro h; exfalso; apply h; simp
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpb : p.1.2 = b := (Finset.mem_filter.mp hp).2
      by_cases heq : k * r + (ℓ * r + ψ) = Q + (p.1.1.val * r + B₀ p.1.2)
      · have := (raised_row_iff hβ' (hB p.1.2) hQβ').mp heq
        by_cases hyJ : p.1.1.val ≤ J
        · exact absurd ⟨by omega, by omega⟩ hc
        · rw [if_neg hyJ, zero_mul]
      · rw [if_neg heq, mul_zero]
  · rw [if_neg hb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpb : p.1.2 = b := (Finset.mem_filter.mp hp).2
    have : ¬ (k * r + (ℓ * r + ψ) = Q + (p.1.1.val * r + B₀ p.1.2)) := by
      intro heq
      have h1 := ((raised_row_iff hβ' (hB p.1.2) hQβ').mp heq).1
      rw [hpb] at h1
      exact hb h1
    rw [if_neg this, mul_zero]

end SkewRibbonRecognition
