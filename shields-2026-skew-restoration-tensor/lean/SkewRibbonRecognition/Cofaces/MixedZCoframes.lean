-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedZCoframes.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedZCoframes.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedZCoframes.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoframeLabelled
import SkewRibbonRecognition.Cofaces.MixedBaselineCounts
import SkewRibbonRecognition.Cofaces.CofaceDecompProof

/-!
# The coframes of `Z = Row₂ ∘_μ J` from the labelled baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: let `P` be the
profile of `Z` for a case-(d) mark, `ξ = P.xi` the sorted row flag, `c_B` the sorted baseline column
list (`2r + s` at the index `α`), and `c_Z = c_B[α ↦ t]` its replacement by the column `t`.  The
labelled Jacobi–Trudi matrix of the baseline is invertible over the coherent letters, `c_Z` relabels
the sorted columns of `Z`, and the right and left coframes of `Z` are normalized entries of the first
column and the last row of `adj (jtLab ξ c_Z)`.

* `letterOf_cohH`, `det_baseline_ne_zero'`.
* `coframes_twoCopy_d`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

/-- The coherent letters as a sequence of natural-number index. -/
noncomputable def cohN : ℕ → CohField := fun n => cohH n

theorem letterOf_cohN : letterOf cohN = cohH := by
  funext k
  unfold letterOf cohN
  split_ifs with hk
  · exact (cohH_neg _ hk).symm
  · rw [Int.toNat_of_nonneg (by omega)]

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

theorem det_baseline_ne_zero' {m : ℕ} (hX : (mixRows ω).card = m) (hY : (mixCols ω s t).card = m) :
    (jtG cohH (decEnum (mixRows ω) hX) (decEnum (mixCols ω s t) hY)).det ≠ 0 := by
  obtain rfl : m = (ordBp ω).card + (((ordBm ω).card + (ordBp ω).card) +
      ((ordBm ω).card + (ordBp ω).card)) := hX.symm.trans (mixRows_card hl hc hph)
  exact det_baseline_ne_zero hl hc hph

theorem t_notMem_mixCols : t ∉ mixCols ω s t := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hcm : ∀ x ∈ ordCm ω, (ω.width : ℤ) < x ∧ x < ω.period := ordCm_bounds (ω := ω)
  rw [mem_mixCols hl hc hph]
  intro h
  rcases h with (h | h) | (h | h | h) | (h | h | h)
  · omega
  · have := (mem_mixCp.mp h).1; omega
  · have := hcm _ h; omega
  · omega
  · have := (mem_mixCp.mp h).1; omega
  · have := hcm _ h; omega
  · omega
  · exact (mem_mixCp.mp h).2.2.2 rfl

/-- **The coframes of `Z` from the labelled baseline.** -/
theorem coframes_twoCopy_d {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      Function.Injective cB ∧ IsUnit (jtLab (letterOf cohN) P.xi cB).det ∧
      (∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate
          (e.symm (Fin.last n)) 0 ≠ 0 ∧
        coframeVecOf cohN (betaDiagramOf P) j =
          (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate (e.symm j.castSucc) 0 /
            (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) 0) ∧
      (∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate
          (e.symm (Fin.last n)) 0 ≠ 0 ∧
        leftVecOf cohN (betaDiagramOf P) i =
          (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) i.succ /
            (jtLab (letterOf cohN) P.xi (Function.update cB α t)).adjugate
              (e.symm (Fin.last n)) 0) := by
  have hZc : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hXset : betaX (twoCopy ω) = Finset.univ.image P.xi := by
    ext k; rw [mem_betaX_profile hP]; simp
  have hX : (mixRows ω).card = n + 1 := by
    rw [← betaX_twoCopy_d_eq hl hc hph, hXset, Finset.card_image_of_injective _ P.xi_strictAnti.injective]
    simp
  have hY : (mixCols ω s t).card = n + 1 := by
    rw [← hX, mixRows_card hl hc hph, mixCols_card hl hc hph]
  have hxi : P.xi = decEnum (mixRows ω) hX := by
    refine decEnum_eq_of_strictAnti _ _ _ P.xi_strictAnti fun i => ?_
    rw [← betaX_twoCopy_d_eq hl hc hph, mem_betaX_profile hP]; exact ⟨i, rfl⟩
  obtain ⟨α, hα⟩ := exists_decEnum (mixCols ω s t) hY (x := 2 * ω.period + s) (by
    unfold mixCols mixCs
    simp only [Finset.mem_union, mem_image_add, Finset.mem_insert]
    left; left; ring)
  set cB := decEnum (mixCols ω s t) hY with hcB
  have hcBinj : Function.Injective cB := (decEnum_strictAnti _ _).injective
  have htm := t_notMem_mixCols hl hc hph
  have hcZinj : Function.Injective (Function.update cB α t) := by
    intro a b hab
    by_cases ha : a = α <;> by_cases hb : b = α
    · rw [ha, hb]
    · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      have hm : cB b ∈ mixCols ω s t := decEnum_mem (mixCols ω s t) hY b
      rw [← hab] at hm
      exact absurd hm htm
    · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      have hm : cB a ∈ mixCols ω s t := decEnum_mem (mixCols ω s t) hY a
      rw [hab] at hm
      exact absurd hm htm
    · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hcBinj hab
  have hmem : ∀ j, ∃ i, P.zeta i = Function.update cB α t j := by
    intro j
    by_cases hj : j = α
    · subst hj
      rw [Function.update_self]
      have : t ∈ betaY (twoCopy ω) := by
        rw [betaY_twoCopy_d_eq hl hc hph]; exact Finset.mem_insert_self _ _
      exact (mem_betaY_profile hP t).mp this
    · rw [Function.update_of_ne hj]
      have : cB j ∈ betaY (twoCopy ω) := by
        rw [betaY_twoCopy_d_eq hl hc hph]
        refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, decEnum_mem _ _ j⟩)
        intro h; apply hj; apply hcBinj; rw [h, ← hα]
      exact (mem_betaY_profile hP _).mp this
  have hT : IsUnit (properMatrixOf cohN (betaDiagramOf P)).det := by
    have : properMatrixOf cohN (betaDiagramOf P) = jtG cohH (properRows P) (properCols P) := by
      ext i j
      simp [properMatrixOf, jtG, letterOf_cohN, betaDiagramOf, properRows, properCols]
    rw [this]
    exact isUnit_iff_ne_zero.mpr (proper_det_ne_zero P)
  refine ⟨hX, hY, cB, α, rfl, hxi, hα, hcBinj, ?_, fun j => ?_, fun i => ?_⟩
  · have : jtLab (letterOf cohN) P.xi cB = jtG cohH (decEnum (mixRows ω) hX) cB := by
      rw [letterOf_cohN, hxi]; rfl
    rw [this]
    exact isUnit_iff_ne_zero.mpr (det_baseline_ne_zero' hl hc hph hX hY)
  · obtain ⟨e, he, h⟩ := coframeVecOf_label cohN (betaDiagramOf P) (Function.update cB α t) hcZinj hmem hT j
    exact ⟨e, he, h⟩
  · obtain ⟨e, he, h⟩ := leftVecOf_label cohN (betaDiagramOf P) (Function.update cB α t) hcZinj hmem hT i
    exact ⟨e, he, h⟩

/-- **The coframes of `Z` in terms of the inverse of the baseline.**  With `B = jtLab ξ c_B`,
`b_t = (h_{ξ_i - t})_i`, `r₀ = B⁻¹ b_t`, `f = (r₀)_α ≠ 0`, `u = r₀ - e_α` and `ℓ = e_αᵀ B⁻¹`, the
right coframe entry at the column `c` is `(f B⁻¹ - u ℓ)(c, 0)` normalized by the entry at the last
column, and the left coframe entry at `i` is `(f B⁻¹ - u ℓ)(last, i + 1)` normalized by the entry at
`0`; the factor `det B` has cancelled. -/
theorem coframes_twoCopy_d_inv {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ∀ hf : ((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t)) α ≠ 0,
      let B := jtLab (letterOf cohN) P.xi cB
      let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField :=
        (B⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t)) α • B⁻¹ -
          vecMulVec (B⁻¹ *ᵥ (fun i => letterOf cohN (P.xi i - t)) - Pi.single α 1)
            (Pi.single α 1 ᵥ* B⁻¹)
      (∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        Q (e.symm (Fin.last n)) 0 ≠ 0 ∧
        coframeVecOf cohN (betaDiagramOf P) j =
          Q (e.symm j.castSucc) 0 / Q (e.symm (Fin.last n)) 0) ∧
      (∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        Q (e.symm (Fin.last n)) 0 ≠ 0 ∧
        leftVecOf cohN (betaDiagramOf P) i =
          Q (e.symm (Fin.last n)) i.succ / Q (e.symm (Fin.last n)) 0) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, hinj, hB, hco, hleft⟩ := coframes_twoCopy_d hl hc hph hP
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, fun hf => ?_⟩
  have hadj := adjugate_jtLab_update (letterOf cohN) P.xi cB α t hB hf
  have hdet : (jtLab (letterOf cohN) P.xi cB).det ≠ 0 := hB.ne_zero
  refine ⟨fun j => ?_, fun i => ?_⟩
  · obtain ⟨e, he, hne, h⟩ := hco j
    refine ⟨e, he, ?_, ?_⟩
    · rw [hadj] at hne
      simp only [Matrix.smul_apply, smul_eq_mul] at hne
      exact fun h0 => hne (by rw [h0, mul_zero])
    rw [h, hadj]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hdet]
  · obtain ⟨e, he, hne, h⟩ := hleft i
    refine ⟨e, he, ?_, ?_⟩
    · rw [hadj] at hne
      simp only [Matrix.smul_apply, smul_eq_mul] at hne
      exact fun h0 => hne (by rw [h0, mul_zero])
    rw [h, hadj]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hdet]

end Z

end SkewRibbonRecognition
