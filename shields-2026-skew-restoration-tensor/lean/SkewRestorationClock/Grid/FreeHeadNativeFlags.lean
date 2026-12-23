/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadNativeFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.CellSandwichChart
import SkewRestorationClock.Domino.FreeHeadsFlags
import SkewRestorationClock.Compensation.Comp2Between
import SkewRestorationClock.Compensation.Comp2AffineLine
import SkewRestorationClock.Ribbon.CapTable
import SkewRestorationClock.Windows.BordersWinMateEnds

/-!
# A free head that is native lies between the caps

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` ("On a free head the preceding
argument gives one of the two neutral choices.  Thus every full head support contains the terminal support of
`K` and is contained in its initial support"), after `lem:free-action`, `eq:flags` and `eq:cap-table`.

`FreeHeadIsNative`: at every free head `j` of the mate the head lists `headLists` of the closed words are one of the
two neutral lists `slotHead cs s t R C 0 0`, `slotHead cs s t R C 1 1` of a cap table whose initial and terminal
lists are the lists of the mate at `j = 0` and `j = M`.  `freeHeadsBetweenInputInd_of_isNative`:
`FreeHeadsBetweenInputInd` follows (`neutral_between`: both neutral choices lie between the caps;
`flagsBetween_of_between`: lists between the caps are `Domino.FlagsBetween` of the proper flags;
`Domino.firstHeadBetween_of_flags`).  `nonribbon_headLayoutP_of_isNative`.

`headFlags_native_of_line`: the `eq:flags` step.  If the head's padded inverse `L` of a matrix `M` and two native
padded inverses `L₀`, `L₁` of `M` with different flags have projections (`Gl * L * Gr`) differing from the first
native projection by multiples of one matrix `E`, with `P₁ - P₀ = d E`, `d ≠ 0`, then the flags of `L` are those of
`L₀` or of `L₁` (`Compensation.gauged_on_affine_line`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation PowerSeries

/-- The row word `1` at `k ≤ span` is a proper row or the last position. -/
theorem wordX_one_iff {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordX P.cells k = 1 ↔ k ∈ profRows P ∨ k = Prof.span P := by
  constructor
  · intro h
    by_cases hs : k = Prof.span P
    · exact Or.inr hs
    · exact Or.inl ((word_row_iff_mem P hk).1 ⟨h, hs⟩)
  · rintro (h | h)
    · exact ((word_row_iff_mem P hk).2 h).1
    · rw [h]; exact Windows.wordX_cells_span P

/-- The column word `1` at `k ≤ span` is a proper column or the position `0`. -/
theorem wordY_one_iff {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordY P.cells k = 1 ↔ k ∈ profCols P ∨ k = 0 := by
  constructor
  · intro h
    by_cases hs : k = 0
    · exact Or.inr hs
    · exact Or.inl ((word_col_iff_mem P hk).1 ⟨h, hs⟩)
  · rintro (h | h)
    · exact ((word_col_iff_mem P hk).2 h).1
    · rw [h]; exact wordY_zero _

/-- **Head lists between the caps are the flags between the caps.** -/
theorem flagsBetween_of_between {n p w M j : ℕ} (P : Profile n) (hp : 0 < p) (hj1 : 1 ≤ j)
    (hjM : j < M) (hsp : Prof.span P = M * p + w)
    (hbet : BetweenCaps (headLists (wordX P.cells) (wordY P.cells) p w 0)
      (headLists (wordX P.cells) (wordY P.cells) p w M)
      (headLists (wordX P.cells) (wordY P.cells) p w j)) :
    FlagsBetween (profRows P) (profCols P) (j * p) (M * p) w := by
  obtain ⟨h1, h2, h3, h4⟩ := hbet
  have hjp : j * p + w < M * p + w := by
    have : j * p < M * p := Nat.mul_lt_mul_of_pos_right hjM hp
    omega
  have hjp1 : p ≤ j * p := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx hxR
    have hx0 : x ∈ (headLists (wordX P.cells) (wordY P.cells) p w 0).1 := by
      simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add]
      exact ⟨by omega, (wordX_one_iff P (by omega)).2 (Or.inl hxR)⟩
    have := h1 hx0
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at this
    rcases (wordX_one_iff P (by omega)).1 this.2 with h | h
    · exact h
    · omega
  · intro x hx hxC
    have hxX : x ∈ (headLists (wordX P.cells) (wordY P.cells) p w j).2 := by
      simp only [headLists, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (wordY_one_iff P (by omega)).2 (Or.inl hxC)⟩
    have := h4 hxX
    simp only [headLists, Finset.mem_filter, Finset.mem_range, zero_mul, zero_add] at this
    rcases (wordY_one_iff P (by omega)).1 this.2 with h | h
    · right; exact h
    · left; exact h
  · intro i hi hiC
    have hiT : i ∈ (headLists (wordX P.cells) (wordY P.cells) p w M).2 := by
      simp only [headLists, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (wordY_one_iff P (by omega)).2 (Or.inl hiC)⟩
    have := h3 hiT
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at this
    rcases (wordY_one_iff P (by omega)).1 this.2 with h | h
    · exact h
    · omega
  · intro i hi hiR haR
    have hiX : i ∈ (headLists (wordX P.cells) (wordY P.cells) p w j).1 := by
      simp only [headLists, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (wordX_one_iff P (by omega)).2 (Or.inl haR)⟩
    have := h2 hiX
    simp only [headLists, Finset.mem_filter, Finset.mem_range] at this
    rcases (wordX_one_iff P (by omega)).1 this.2 with h | h
    · exact hiR h
    · omega

/-- **The native heads of the free heads of the mate.**  The head lists of the closed words at the free head `j`
are one of the two neutral lists of a cap table whose initial and terminal lists are those of the mate at `0`
and at `M`. -/
def FreeHeadIsNative : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C ∧
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 ∧
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 ∧
            (headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 0 0 ∨
              headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width j = slotHead cs s t R C 1 1)

/-- **`FirstHeadBetween` from a native head, at one profile.** -/
theorem firstHeadBetween_of_native {r p w M j : ℕ} (PH : Profile (r + 1)) (hp : 0 < p) (hj1 : 1 ≤ j)
    (hjM : j < M) (hbm : M * p + w = Prof.span PH) {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ}
    (hbase : IsBase cs s t R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p w M = slotHead cs s t R C 1 0)
    (hX : headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX PH.cells) (wordY PH.cells) p w j = slotHead cs s t R C 1 1)
    (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws := by
  obtain ⟨hz0, hz1⟩ := neutral_between hbase
  have hbet : BetweenCaps (headLists (wordX PH.cells) (wordY PH.cells) p w 0)
      (headLists (wordX PH.cells) (wordY PH.cells) p w M)
      (headLists (wordX PH.cells) (wordY PH.cells) p w j) := by
    rw [hI, hT]
    rcases hX with h | h <;> rw [h]
    · exact hz0
    · exact hz1
  refine firstHeadBetween_of_flags PH PH 0 (by rw [translate_zero]) rfl hbm hw0 hws ?_
  exact flagsBetween_of_between PH hp hj1 hjM hbm.symm hbet

/-- **`FreeHeadsBetweenInput` from the native heads.** -/
theorem freeHeadsBetweenInputInd_of_isNative (hN : FreeHeadIsNative) :
    FreeHeadsBetweenInputInd := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hw0 hws hbm
  obtain ⟨cs, s, t, R, C, hbase, hI, hT, hX⟩ :=
    hN n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHv
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hF
  exact firstHeadBetween_of_native PH (by omega) hj1 hjM hbm hbase hI hT hX hw0 hws

/-- **`NonribbonHeadLayoutP` from `prop:admission` and the native free heads.** -/
theorem nonribbon_headLayoutP_of_isNative (hadm : PropAdmission) (hN : FreeHeadIsNative) :
    NonribbonHeadLayoutP :=
  nonribbon_headLayoutP_of_propAdmission hadm (freeHeadsBetweenInputInd_of_isNative hN)

theorem iff_of_ite_one {K : Type*} [Field K] {a b : Prop} [Decidable a] [Decidable b]
    (h : (if a then (1 : K) else 0) = if b then 1 else 0) : a ↔ b := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb] at h ⊢

/-- **The `eq:flags` step.**  Let `L` be the padded inverse of the head (flags `C`, `I`) and `L₀`, `L₁` two native
padded inverses of the same matrix with different flags.  With the gauges `Gl`, `Gr` (inverses `Gl'`, `Gr'`)
the projections are `Gl * L * Gr`; if the head's projection and the second native one differ from the first
native one by multiples `e`, `d` of one matrix `E`, `d ≠ 0` (`lem:free-action`: the head agrees with a native
projection modulo the line of `E_0`; the two native projections differ by a nonzero multiple of it), then the
flags of the head are those of `L₀` or of `L₁`. -/
theorem headFlags_native_of_line {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {M L L₀ L₁ Gl Gr Gl' Gr' E : Matrix n n K} {C I C₀ I₀ C₁ I₁ : Finset n} {d e : K}
    (hGl : Gl' * Gl = 1) (hGr : Gr * Gr' = 1) (hL : IsPaddedInverse M L C I)
    (h₀ : IsPaddedInverse M L₀ C₀ I₀) (h₁ : IsPaddedInverse M L₁ C₁ I₁)
    (hne : C₀ ≠ C₁ ∨ I₀ ≠ I₁) (hd : d ≠ 0)
    (h10 : Gl * L₁ * Gr - Gl * L₀ * Gr = d • E) (hh0 : Gl * L * Gr - Gl * L₀ * Gr = e • E) :
    (C = C₀ ∧ I = I₀) ∨ (C = C₁ ∧ I = I₁) := by
  have hline : Gl * L * Gr = Gl * L₀ * Gr + (e / d) • (Gl * L₁ * Gr - Gl * L₀ * Gr) := by
    rw [h10, smul_smul, div_mul_cancel₀ e hd, ← hh0]
    abel
  rcases gauged_on_affine_line hGl hGr hL h₀ h₁ hne (e / d) hline with h | h
  · left
    subst h
    constructor
    · ext j
      have a := hL.flags_left j
      have b := h₀.flags_left j
      rw [a] at b
      exact iff_of_ite_one b
    · ext j
      have a := hL.flags_right j
      have b := h₀.flags_right j
      rw [a] at b
      exact iff_of_ite_one b
  · right
    subst h
    constructor
    · ext j
      have a := hL.flags_left j
      have b := h₁.flags_left j
      rw [a] at b
      exact iff_of_ite_one b
    · ext j
      have a := hL.flags_right j
      have b := h₁.flags_right j
      rw [a] at b
      exact iff_of_ite_one b

end SkewRestorationClock.Grid
