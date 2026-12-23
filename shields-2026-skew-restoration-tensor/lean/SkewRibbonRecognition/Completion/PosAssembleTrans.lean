-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosAssembleTrans.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosAssembleTrans.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosAssembleTrans.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosReaderPair
import SkewRibbonRecognition.Completion.PosNonzero
import SkewRibbonRecognition.Completion.PosLambda
import SkewRibbonRecognition.Completion.SelfEmptyInj

/-!
# Translating the native sets into the chart cuts

The completed native rows and columns of a positive finer, `nativeRowSet`, `nativeColSet`, against
the chart cuts `posB0`, `posC0`: a residue outside `𝓑` lies outside `B₀` and differs from `s`, and a
column of `𝓒` is `t` or lies in `C₀`.  Also `cellSchur W ∈ lowLetters (span W)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison Finset

theorem cellSchur_mem_lowLetters {W : Diagram} (hW : IsConnectedSkew W) :
    cellSchur W ∈ lowLetters (span W) := by
  classical
  rw [cellSchur_of_isConnectedSkew hW]
  unfold Profile.schur
  rw [Matrix.det_apply]
  refine (lowLetters (span W)).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine (lowLetters (span W)).zsmul_mem ((lowLetters (span W)).prod_mem fun l _ => ?_) _
  apply hh_mem_lowLetters
  have hspan : (span W : ℤ) = (cellProfile W).2.xi 0 := Comparison.span_eq_xi_zero hW
  have h3 : (cellProfile W).2.xi (σ l) ≤ (cellProfile W).2.xi 0 :=
    (cellProfile W).2.xi_strictAnti.antitone (Fin.zero_le _)
  have h4 : (0 : ℤ) ≤ (cellProfile W).2.zeta l := by
    have := (cellProfile W).2.zeta_strictAnti.antitone (Fin.le_last l)
    rw [(cellProfile W).2.zeta_last] at this; exact this
  show (cellProfile W).2.xi (σ l) - (cellProfile W).2.zeta l ≤ _
  omega

section Trans

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

theorem posB0_mem_iff (d : ℕ) :
    d ∈ posB0 μ ↔ ∃ x ∈ cutBp μ ∪ cutBm μ, x.toNat = d := by
  unfold posB0; simp [Finset.mem_image]

/-- A row of `B₀` is a row of the completed native set. -/
theorem posB0_sub_native {d : ℕ} (hd : d ∈ posB0 μ) :
    d ∈ nativeRowSet μ.E μ.period.toNat s.toNat := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨x, hx, rfl⟩ := (posB0_mem_iff hl hc hph hW d).1 hd
  have hXpos : ∀ y ∈ betaX μ.E, 1 ≤ y := fun y hy => ((mem_betaX_iff_Xw hE y).1 hy).1
  have hd' := ordinaryNativeData hl hc hph hW
  have hxX : x ∈ betaX μ.E ∧ x < μ.period := by
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(Finset.mem_filter.1 h).1, by
        have := (hd'.hp x h).2; have := hd'.hv; omega⟩
    · exact ⟨(Finset.mem_filter.1 h).1, (hd'.hm x h).2.trans_lt (by omega) |>.trans_le le_rfl⟩
  have hx1 := hXpos x hxX.1
  unfold nativeRowSet
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    by omega, ?_⟩)
  have := Endpoints.wordB_eq_betaX hE (k := ((x.toNat : ℕ) : ℤ)) (by omega) (by omega)
  rw [if_pos (by rw [Int.toNat_of_nonneg (by omega)]; exact hxX.1)] at this
  exact this

/-- The phase `s` is not in `B₀`. -/
theorem pos_s_not_B0 : s.toNat ∉ posB0 μ := by
  intro h
  obtain ⟨x, hx, hxs⟩ := (posB0_mem_iff hl hc hph hW _).1 h
  have hE := hl.1.1
  have hph' : μ.HasPhases s t := Or.inr ⟨hW, hph⟩
  have hsX := ordinary_s_not_mem_betaX hl hph' hc
  have hXpos : ∀ y ∈ betaX μ.E, 1 ≤ y := fun y hy => ((mem_betaX_iff_Xw hE y).1 hy).1
  obtain ⟨hs1, -, -, -⟩ := ordinary_phases hl hc hph hW
  have hxX : x ∈ betaX μ.E := by
    rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_filter.1 h).1
  have := hXpos x hxX
  have hxs' : x = s := by omega
  exact hsX (hxs' ▸ hxX)

/-- The column `t` is not in `C₀`. -/
theorem pos_t_not_C0 : t.toNat ∉ posC0 μ t := by
  intro h
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ cutCp μ t ∪ cutCm μ, x.toNat = t.toNat := by
    unfold posC0 at h; simpa [Finset.mem_image] using h
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hd' := ordinaryNativeData hl hc hph hW
  have hE := hl.1.1
  rcases Finset.mem_union.1 hx with h | h
  · have hY := ((mem_betaY_iff_Yw hE x).1 (Finset.mem_filter.1 h).1).1
    exact (Finset.mem_filter.1 h).2.2 (by omega)
  · have := (hd'.hm' x h).1; omega

/-- A column of the completed native set is `t` or lies in `C₀`. -/
theorem native_col_cases {c : ℕ} (hcC : c ∈ nativeColSet μ.E μ.period.toNat) :
    c = t.toNat ∨ c ∈ posC0 μ t := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hE := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hrn : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hmem := (mem_nativeColSet_iff hE (by omega) (by omega)).1 hcC
  by_cases hct : (c : ℤ) = t
  · left; omega
  · right
    obtain ⟨hcr, hcY⟩ := hmem
    unfold posC0
    refine Finset.mem_image.2 ⟨(c : ℤ), ?_, by simp⟩
    by_cases hcv : (c : ℤ) ≤ μ.width
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hcY, hcv, hct⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hcY, by omega, by omega⟩)

/-- A column of `C₀` at most `v` is a column of `Y_W`. -/
theorem posC0_le_mem_betaY_W {c : ℕ} (hcC : c ∈ posC0 μ t) (hcv : (c : ℤ) ≤ μ.width) :
    (c : ℤ) ∈ betaY μ.W := by
  have hBY := pivot_betaY_W hl hc hph hW
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ cutCp μ t ∪ cutCm μ, x.toNat = c := by
    unfold posC0 at hcC; simpa [Finset.mem_image] using hcC
  have hE := hl.1.1
  have hd' := ordinaryNativeData hl hc hph hW
  have hx0 := ((mem_betaY_iff_Yw hE x).1 (by
    rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_filter.1 h).1)).1
  have hxc' : x = (c : ℤ) := by omega
  rw [hBY, ← hxc']
  rcases Finset.mem_union.1 hx with h | h
  · exact Finset.mem_insert_of_mem h
  · exfalso
    have := (hd'.hm' x h).1
    omega

end Trans

end SkewRibbonRecognition
