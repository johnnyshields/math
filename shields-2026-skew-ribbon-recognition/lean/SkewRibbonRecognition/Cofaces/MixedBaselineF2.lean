/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedThetaRestricted
import SkewRibbonRecognition.Cofaces.LabelEquiv
import SkewRibbonRecognition.Cofaces.BaselineCuts
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts

/-!
# The second coefficient of the residual on the actual baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: for the labelled
native block (rows `B₀`, columns `C₀`, the marks being the indices `p`), the index set kept by the
baseline `B_s` (all three copies except the private entries of the top copy) is labelled by the
value set `baseSet r R₀ R₁`, so `[u²] Θ_d = (B_s⁻¹ b_d)_{2r + s}` with `B_s` the Jacobi-Trudi matrix
of the decreasing enumerations.

* `mem_baseSet_iff_kept`: the value set of the kept indices.
* `coeff_two_mixedTheta_baseSet`: for any two value sets of the baseline shape.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix PowerSeries SkewGluing SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

theorem mem_baseSet_iff_kept {r : ℕ} {R0 R1 : Finset ℤ} (B₀ : Fin k → ℤ)
    (hrange : ∀ z, z ∈ R1 ∪ R0 ↔ ∃ b, B₀ b = z) (p : Fin k → Prop)
    (hp : ∀ b, p b ↔ B₀ b ∈ R0) (z : ℤ) :
    z ∈ baseSet (r : ℤ) R0 R1 ↔ ∃ x : {x // keptIdx p x}, copyVal 3 r B₀ x.val = z := by
  have hall : ∀ z, z ∈ R1 ∪ R0 → ∃ b, B₀ b = z := fun z hz => (hrange z).mp hz
  unfold baseSet
  rw [Finset.mem_union, Finset.mem_union, mem_image_add, mem_image_add]
  constructor
  · rintro (h2 | h1 | h0)
    · obtain ⟨b, hb⟩ := hall _ (Finset.mem_union_right _ h2)
      have hpb : p b := (hp b).mpr (by rw [hb]; exact h2)
      exact ⟨⟨((2 : Fin 3), b), by simp [keptIdx, hpb]⟩, by simp [copyVal, hb]⟩
    · obtain ⟨b, hb⟩ := hall _ h1
      exact ⟨⟨((1 : Fin 3), b), by simp [keptIdx]⟩, by simp [copyVal, hb]⟩
    · obtain ⟨b, hb⟩ := hall _ h0
      exact ⟨⟨((0 : Fin 3), b), by simp [keptIdx]⟩, by simp [copyVal, hb]⟩
  · rintro ⟨⟨⟨i, b⟩, hk⟩, rfl⟩
    have hbm : B₀ b ∈ R1 ∪ R0 := (hrange _).mpr ⟨b, rfl⟩
    fin_cases i
    · right; right; simpa [copyVal] using hbm
    · right; left; simpa [copyVal] using hbm
    · left
      have hpb : p b := by
        by_contra hnp; exact hk ⟨rfl, hnp⟩
      simpa [copyVal] using (hp b).mp hpb

theorem copyVal_injective_kept {r : ℕ} (B₀ : Fin k → ℤ) (hB : ∀ b, 0 ≤ B₀ b ∧ B₀ b < r)
    (p : Fin k → Prop) (hinj : Function.Injective B₀) :
    Function.Injective (fun x : {x // keptIdx p x} => copyVal 3 r B₀ x.val) := by
  rintro ⟨⟨i, b⟩, hx⟩ ⟨⟨i', b'⟩, hx'⟩ h
  simp only [copyVal] at h
  have h1 := hB b; have h2 := hB b'
  have hi : (i.val : ℤ) = i'.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (i.val : ℤ) + 1 ≤ i'.val := hlt
      nlinarith [Int.natCast_nonneg r]
    · have : (i'.val : ℤ) + 1 ≤ i.val := hlt
      nlinarith [Int.natCast_nonneg r]
  have hi' : i = i' := Fin.ext (by exact_mod_cast hi)
  subst hi'
  have : B₀ b = B₀ b' := by linarith
  have := hinj this
  subst this
  rfl

/-- **`[u²] Θ_d` on the actual baseline.** -/
theorem coeff_two_mixedTheta_baseSet (h : ℤ → K) (hneg : ∀ m < 0, h m = 0) {r : ℕ}
    (B₀ C₀ : Fin k → ℤ) (hBinj : Function.Injective B₀) (hCinj : Function.Injective C₀)
    (hBb : ∀ b, 0 ≤ B₀ b ∧ B₀ b < r) (hCb : ∀ c, 0 ≤ C₀ c ∧ C₀ c < r)
    (R0 R1 Cs C1 : Finset ℤ) (hrR : ∀ z, z ∈ R1 ∪ R0 ↔ ∃ b, B₀ b = z)
    (hrC : ∀ z, z ∈ C1 ∪ Cs ↔ ∃ c, C₀ c = z) (p : Fin k → Prop) [DecidablePred p]
    (hpR : ∀ b, p b ↔ B₀ b ∈ R0) (hpC : ∀ c, p c ↔ C₀ c ∈ Cs)
    (hzero : ∀ b c, p b → ¬ p c → h (B₀ b - C₀ c) = 0)
    (hD0 : (Matrix.of fun b c => h (B₀ b - C₀ c)).det ≠ 0) (σ : Fin k) (hσ : p σ) (d : ℤ) {N : ℕ}
    (hR : (baseSet (r : ℤ) R0 R1).card = N) (hC : (baseSet (r : ℤ) Cs C1).card = N)
    (hdetB : IsUnit (jtG h (decEnum (baseSet (r : ℤ) R0 R1) hR)
      (decEnum (baseSet (r : ℤ) Cs C1) hC)).det) :
    ∃ α : Fin N, decEnum (baseSet (r : ℤ) Cs C1) hC α = 2 * r + C₀ σ ∧
      coeff 2 (mixedTheta h r B₀ C₀ σ d) =
        ((jtG h (decEnum (baseSet (r : ℤ) R0 R1) hR)
          (decEnum (baseSet (r : ℤ) Cs C1) hC))⁻¹ *ᵥ
          fun i => h (decEnum (baseSet (r : ℤ) R0 R1) hR i - d)) α := by
  obtain ⟨eR, heR⟩ := exists_equiv_decEnum
    (fun x : {x // keptIdx p x} => copyVal 3 r B₀ x.val)
    (copyVal_injective_kept B₀ hBb p hBinj) (baseSet (r : ℤ) R0 R1) hR
    (fun z => mem_baseSet_iff_kept B₀ hrR p hpR z)
  obtain ⟨eC, heC⟩ := exists_equiv_decEnum
    (fun x : {x // keptIdx p x} => copyVal 3 r C₀ x.val)
    (copyVal_injective_kept C₀ hCb p hCinj) (baseSet (r : ℤ) Cs C1) hC
    (fun z => mem_baseSet_iff_kept C₀ hrC p hpC z)
  have hrc : ∀ b c, B₀ b - C₀ c < r := fun b c => by
    have := (hBb b).2; have := (hCb c).1; omega
  have hρ : keptIdx p ((2 : Fin 3), σ) := by simp [keptIdx, hσ]
  refine ⟨eC ⟨_, hρ⟩, ?_, ?_⟩
  · rw [heC]; simp [copyVal]
  · rw [coeff_two_mixedTheta_restricted h hneg r B₀ C₀ hrc p hzero hD0 σ hσ d eR eC _
      (fun i j => by simp [jtG, jtLab, heR, heC]) hdetB
      (fun i => h (decEnum (baseSet (r : ℤ) R0 R1) hR i - d)) (fun x => by simp [heR])]

end SkewRibbonRecognition
