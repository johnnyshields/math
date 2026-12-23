-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedZRecords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedZRecords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedZRecords.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedZCoframes
import SkewRibbonRecognition.Cofaces.MixedBaselineInverse

/-!
# The global records of `Z` from the inverse of the baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: "the final inverse
column is supported only on final mark columns at least `2r`" and the global record
`G_Z / g_t = G_full + f {z^{2r+s} + K_R/η}`.  With `B = jtLab ξ c_B`, `r₀ = B⁻¹ b_t`, `f = (r₀)_α`,
`Q = f B⁻¹ - (r₀ - e_α)(e_αᵀ B⁻¹)` and the cut `a = |X_W|` (the number of rows and of columns of
the top copy), the entries `B⁻¹(c, 0)` vanish for `c ≥ a` (`mixBaseline_inv_zero_two`), so

* `Q(c, 0) = -(r₀)_c · B⁻¹(α, 0)` at every index `c ≥ a`, and `Q(α, 0) = B⁻¹(α, 0)`;

and the coframe of `Z` at a column of a lower copy is the ratio of the coefficients of `r₀`, or its
negative when the last column is the replaced one:

* `Q_col_lower`, `Q_col_alpha`, `Z_right_coframe_lower`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

section Algebra

variable {K : Type*} [Field K] {m : ℕ}

/-- The one-column replacement matrix `Q = f B⁻¹ - (r₀ - e_α)(e_αᵀ B⁻¹)`. -/
noncomputable def zQ (B : Matrix (Fin m) (Fin m) K) (b : Fin m → K) (α : Fin m) :
    Matrix (Fin m) (Fin m) K :=
  (B⁻¹ *ᵥ b) α • B⁻¹ - vecMulVec (B⁻¹ *ᵥ b - Pi.single α 1) (Pi.single α 1 ᵥ* B⁻¹)

theorem zQ_apply (B : Matrix (Fin m) (Fin m) K) (b : Fin m → K) (α c i0 : Fin m) :
    zQ B b α c i0 = (B⁻¹ *ᵥ b) α * B⁻¹ c i0 -
      ((B⁻¹ *ᵥ b) c - (Pi.single α (1 : K) : Fin m → K) c) * B⁻¹ α i0 := by
  simp [zQ, Matrix.sub_apply, vecMulVec_apply, vecMul, dotProduct, Pi.single_apply]

theorem Q_col_lower (B : Matrix (Fin m) (Fin m) K) (b : Fin m → K) (α c i0 : Fin m)
    (hc : c ≠ α) (h0 : B⁻¹ c i0 = 0) :
    zQ B b α c i0 = -((B⁻¹ *ᵥ b) c * B⁻¹ α i0) := by
  rw [zQ_apply, h0, Pi.single_apply, if_neg hc]; ring

theorem Q_col_alpha (B : Matrix (Fin m) (Fin m) K) (b : Fin m → K) (α i0 : Fin m) :
    zQ B b α α i0 = B⁻¹ α i0 := by
  rw [zQ_apply, Pi.single_apply, if_pos rfl]; ring

end Algebra

section Z

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .d) {s t : ℤ} (hph : ω.HasPhases s t)
include hl hc hph

/-- **The right coframe of `Z` at a column of a lower copy**, from the coefficients of
`r₀ = B⁻¹ b_t`: at a labelled column `c` whose index is at least `a = |X_W|` the coframe is
`-(r₀)_c` when the last column of `Z` is the replaced one, and `(r₀)_c / (r₀)_d` when the last
column `d` is a baseline column of a lower copy. -/
theorem Z_right_coframe_lower {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧ α.val < (ordBp ω).card ∧
      ∀ hf : ((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t)) α ≠ 0,
      ∀ j : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        ((ordBp ω).card ≤ (e.symm j.castSucc).val →
          (e.symm (Fin.last n) = α →
            coframeVecOf cohN (betaDiagramOf P) j =
              -(((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t))
                (e.symm j.castSucc))) ∧
          (e.symm (Fin.last n) ≠ α →
            coframeVecOf cohN (betaDiagramOf P) j =
              ((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t))
                (e.symm j.castSucc) /
              ((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t))
                (e.symm (Fin.last n)))) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, H⟩ := coframes_twoCopy_d_inv hl hc hph hP
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have ha0 : 0 < (ordBp ω).card := by
    rw [card_ordBp_eq_mixCp hl hc hph]; omega
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have hαlt : α.val < (ordBp ω).card := by
    obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
    have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) α).mp (by
      rw [← hcB, hα]; omega)
    rwa [hfilt] at this
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, hαlt, fun hf j => ?_⟩
  obtain ⟨hall, -⟩ := H hf
  obtain ⟨e, he, hQ, hco⟩ := hall j
  refine ⟨e, he, fun hcj => ?_⟩
  have hdet := det_baseline_ne_zero' hl hc hph hX hY
  have hB0 : ∀ c : Fin (n + 1), (ordBp ω).card ≤ c.val →
      (jtLab (letterOf cohN) P.xi cB)⁻¹ c 0 = 0 := by
    intro c hcc
    have := mixBaseline_inv_zero_two hl hc hph cohH cohH_neg hX hY hdet c 0 hcc (by simpa using ha0)
    rw [hxi, hcB, letterOf_cohN]
    exact this
  set B := jtLab (letterOf cohN) P.xi cB with hBdef
  set bt : Fin (n + 1) → CohField := fun i => letterOf cohN (P.xi i - t) with hbt
  set c := e.symm j.castSucc with hcdef
  set d := e.symm (Fin.last n) with hddef
  have hco' : coframeVecOf cohN (betaDiagramOf P) j = zQ B bt α c 0 / zQ B bt α d 0 := hco
  have hQ' : zQ B bt α d 0 ≠ 0 := hQ
  have hcα : c ≠ α := fun h => by rw [h] at hcj; omega
  have hQc : zQ B bt α c 0 = -((B⁻¹ *ᵥ bt) c * B⁻¹ α 0) :=
    Q_col_lower B bt α c 0 hcα (hB0 c hcj)
  refine ⟨fun hdα => ?_, fun hdα => ?_⟩
  · have hQd : zQ B bt α d 0 = B⁻¹ α 0 := by rw [hdα]; exact Q_col_alpha B bt α 0
    rw [hQd] at hQ'
    rw [hco', hQc, hQd, neg_div, mul_div_assoc, div_self hQ', mul_one]
  · have hda : (ordBp ω).card ≤ d.val := by
      by_contra hlt
      push_neg at hlt
      have hk : (ordBp ω).card < n + 1 := by
        have h1 := mixRows_card hl hc hph
        rw [hX] at h1
        have h2 := card_ordBp_eq_mixCp hl hc hph
        omega
      set k : Fin (n + 1) := ⟨(ordBp ω).card, hk⟩ with hkdef
      have hkα : k ≠ α := fun h => by have := congrArg Fin.val h; simp [hkdef] at this; omega
      have hk2 : cB k < 2 * ω.period := by
        by_contra hge
        push_neg at hge
        have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) k).mp (by rw [← hcB]; exact hge)
        rw [hfilt] at this
        simp [hkdef] at this
      have hd2 : 2 * ω.period ≤ cB d := by
        rw [hcB]
        exact (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) d).mpr (by rw [hfilt]; exact hlt)
      have hz1 := he k
      have hz2 := he d
      rw [Function.update_of_ne hkα] at hz1
      rw [Function.update_of_ne hdα] at hz2
      have hlast : e d = Fin.last n := by simp [hddef]
      have := P.zeta_strictAnti.antitone (Fin.le_last (e k))
      rw [hz1, ← hlast, hz2] at this
      omega
    have hdα' : d ≠ α := hdα
    have hQd : zQ B bt α d 0 = -((B⁻¹ *ᵥ bt) d * B⁻¹ α 0) := Q_col_lower B bt α d 0 hdα (hB0 d hda)
    rw [hQd] at hQ'
    have hX0 : B⁻¹ α 0 ≠ 0 := fun h0 => hQ' (by rw [h0, mul_zero, neg_zero])
    have hd0 : (B⁻¹ *ᵥ bt) d ≠ 0 := fun h0 => hQ' (by rw [h0, zero_mul, neg_zero])
    rw [hco', hQc, hQd, neg_div_neg_eq, mul_div_mul_right _ _ hX0]

/-- **The left coframe of `Z` at a row of the two upper copies**: the normalized row
`ℓ = e_αᵀ B⁻¹` of the baseline inverse, `ℓ_i / ℓ_0`.  The last column of `Z` is the replaced one or
a baseline column of the lowest copy, and in both cases the last row of `Q` is `ℓ` up to the
scalar `-(r₀)_d`. -/
theorem Z_left_coframe_upper {n : ℕ} {P : Profile n} (hP : cellProfile (twoCopy ω) = ⟨n, P⟩) :
    ∃ (hX : (mixRows ω).card = n + 1) (hY : (mixCols ω s t).card = n + 1)
      (cB : Fin (n + 1) → ℤ) (α : Fin (n + 1)), cB = decEnum (mixCols ω s t) hY ∧
      P.xi = decEnum (mixRows ω) hX ∧ cB α = 2 * ω.period + s ∧
      ∀ hf : ((jtLab (letterOf cohN) P.xi cB)⁻¹ *ᵥ fun i => letterOf cohN (P.xi i - t)) α ≠ 0,
      ∀ i : Fin n, ∃ e : Fin (n + 1) ≃ Fin (n + 1),
        (∀ k, P.zeta (e k) = Function.update cB α t k) ∧
        (i.succ.val < (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) →
          leftVecOf cohN (betaDiagramOf P) i =
            (jtLab (letterOf cohN) P.xi cB)⁻¹ α i.succ /
              (jtLab (letterOf cohN) P.xi cB)⁻¹ α 0) := by
  obtain ⟨hX, hY, cB, α, hcB, hxi, hα, H⟩ := coframes_twoCopy_d_inv hl hc hph hP
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  refine ⟨hX, hY, cB, α, hcB, hxi, hα, fun hf i => ?_⟩
  obtain ⟨-, hall⟩ := H hf
  obtain ⟨e, he, hQ, hle⟩ := hall i
  refine ⟨e, he, fun hi => ?_⟩
  have hdet := det_baseline_ne_zero' hl hc hph hX hY
  have hfilt1 : ((mixCols ω s t).filter (ω.period ≤ ·)).card =
      (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) :=
    card_filter_one_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
      (card_ordBm_eq_ordCm hl hc hph).symm
  have hfilt : ((mixCols ω s t).filter (2 * ω.period ≤ ·)).card = (ordBp ω).card :=
    card_filter_two_baseSet (r := ω.period) (w := ω.width) (by omega) (by omega)
      (mixCs_bounds hl hc hph) (ordCm_bounds (ω := ω)) (card_mixCs hl hc hph)
  have ha0 : 0 < (ordBp ω).card := by
    rw [card_ordBp_eq_mixCp hl hc hph]; omega
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hαlt : α.val < (ordBp ω).card := by
    have := (decEnum_lt_card_iff (mixCols ω s t) hY (2 * ω.period) α).mp (by
      rw [← hcB, hα]; omega)
    rwa [hfilt] at this
  set B := jtLab (letterOf cohN) P.xi cB with hBdef
  set bt : Fin (n + 1) → CohField := fun i => letterOf cohN (P.xi i - t) with hbt
  set d := e.symm (Fin.last n) with hddef
  have hle' : leftVecOf cohN (betaDiagramOf P) i = zQ B bt α d i.succ / zQ B bt α d 0 := hle
  have hQ' : zQ B bt α d 0 ≠ 0 := hQ
  by_cases hdα : d = α
  · rw [hle', hdα, Q_col_alpha, Q_col_alpha]
  · have hdl : (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) ≤ d.val := by
      by_contra hlt
      push_neg at hlt
      have hk : (ordBp ω).card + ((ordBm ω).card + (ordBp ω).card) < n + 1 := by
        have h1 := mixRows_card hl hc hph
        rw [hX] at h1
        have h2 := card_ordBp_eq_mixCp hl hc hph
        omega
      set k : Fin (n + 1) := ⟨(ordBp ω).card + ((ordBm ω).card + (ordBp ω).card), hk⟩ with hkdef
      have hkα : k ≠ α := fun h => by have := congrArg Fin.val h; simp [hkdef] at this; omega
      have hk2 : cB k < ω.period := by
        by_contra hge
        push_neg at hge
        have := (decEnum_lt_card_iff (mixCols ω s t) hY ω.period k).mp (by rw [← hcB]; exact hge)
        rw [hfilt1] at this
        simp [hkdef] at this
      have hd2 : ω.period ≤ cB d := by
        rw [hcB]
        exact (decEnum_lt_card_iff (mixCols ω s t) hY ω.period d).mpr (by rw [hfilt1]; exact hlt)
      have hz1 := he k
      have hz2 := he d
      rw [Function.update_of_ne hkα] at hz1
      rw [Function.update_of_ne hdα] at hz2
      have hlast : e d = Fin.last n := by simp [hddef]
      have := P.zeta_strictAnti.antitone (Fin.le_last (e k))
      rw [hz1, ← hlast, hz2] at this
      omega
    have hda : (ordBp ω).card ≤ d.val := by omega
    have hB0 : B⁻¹ d 0 = 0 := by
      have := mixBaseline_inv_zero_two hl hc hph cohH cohH_neg hX hY hdet d 0 hda (by simpa using ha0)
      rw [hBdef, hxi, hcB, letterOf_cohN]
      exact this
    have hBi : B⁻¹ d i.succ = 0 := by
      have := mixBaseline_inv_zero_one hl hc hph cohH cohH_neg hX hY hdet d i.succ hdl hi
      rw [hBdef, hxi, hcB, letterOf_cohN]
      exact this
    have hQ0 : zQ B bt α d 0 = -((B⁻¹ *ᵥ bt) d * B⁻¹ α 0) := Q_col_lower B bt α d 0 hdα hB0
    have hQi : zQ B bt α d i.succ = -((B⁻¹ *ᵥ bt) d * B⁻¹ α i.succ) :=
      Q_col_lower B bt α d i.succ hdα hBi
    rw [hQ0] at hQ'
    have hd0 : (B⁻¹ *ᵥ bt) d ≠ 0 := fun h0 => hQ' (by rw [h0, zero_mul, neg_zero])
    rw [hle', hQi, hQ0, neg_div_neg_eq, mul_div_mul_left _ _ hd0]

end Z

end SkewRibbonRecognition
