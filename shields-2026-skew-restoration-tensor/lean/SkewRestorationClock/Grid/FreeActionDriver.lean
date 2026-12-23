/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionDriver.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadNeutralAssembly
import SkewRestorationClock.Strip.ChiFormula
import SkewRestorationClock.Strip.Deriv
import SkewRestorationClock.Grid.FreeHeadsBetweenN20
import SkewRestorationClock.Grid.FreeHeadNativeHeld
import SkewRestorationClock.Grid.ChartSourceWitnessCuts
import SkewRestorationClock.Grid.FreeHeadsHeld

/-!
# The driver fixes the coarse monic; `eq:two-frames` without star duality; the `N = 20` structural data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two lifts of the same local input» (`lem:free-action`:
"`∂_{z^p u} χ = [z^S] 𝓗 U_K U_{K^*} z^p u = [z^w] W u = ρ(u) = 0`") and «Calibration on the pitch grid»
(`eq:two-frames`).

* `dcoarse_of_dchi`: `χ_{A∘L} = α χ_A(c)` (`Strip.chi_formula`) with `α ≠ 0` fixed by the derivation and the
  monic `χ_{A∘L}` fixed gives `D χ_A(c) = 0`, the hypothesis `hDχ` of `Strip.dlog_terminal`.
* `dchi_wholeCell_zero`: for a whole of span `p + w` and a driver `z^p b` with `ρ_W(b) = 0`, `D χ = 0`
  (`Strip.deriv_chi_cell`, the monic gradient `[z^w] (H Γ b) = ρ(b)`).
* `eqTwoFrames_of_agreements`: `eq:two-frames` with the four initial caps from the inclusions and the four terminal
  agreements as hypotheses; no star duality of the neutral boards.
* `n20_line_structural`: at the `N = 20` mate the structural part of `FreeHeadLineInputs` for the head `1`
  (bounds, caps, the two cuts, the initial cap's cardinality and prefix facts) holds.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Compensation SkewRestorationClock.Cell
  PowerSeries Matrix

theorem dcoarse_of_dchi {F : Type*} [Field F] (D : Derivation ℤ F F) {α x y : F} (hα : α ≠ 0)
    (hD : D α = 0) (hxy : x = α * y) (hx : D x = 0) : D y = 0 := by
  have h := D.leibniz α y
  rw [← hxy, hx, hD] at h
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left hα

/-- **A driver `z^p b`, `ρ_W(b) = 0`, fixes the monic of a whole of span `p + w`.** -/
theorem dchi_wholeCell_zero {ω : MarkedInner} {p : ℕ} {A R : Diagram} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) (hA : IsConnectedSkew A) (hspA : span A = 1) {l l' : LambdaField⟦X⟧}
    (D : Ribbon.DerOn LambdaField) {b : LambdaField⟦X⟧} (hb : ∀ n, ω.width < n → coeff n b = 0)
    (hl0 : coeff 0 l = 1) (hl'0 : coeff 0 l' = 1)
    (hstrip : ∀ n, n < p →
      coeff n (diagU (ω.compose A)) = coeff n (diagU (ω.compose R) * gridExpand p l))
    (hstrip' : ∀ n, n < p →
      coeff n (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) = coeff n (unitU (Prof.span (cellProfile (ω.compose R)).2)
        (antiT (bdL (ω.compose R))) jtSeries * gridExpand p l'))
    (hDH : ∀ n, n ≤ p + ω.width →
      coeff n (serD D jtSeries) = coeff n (jtSeries * (X ^ p * b)))
    (hρ : coeff ω.width (jtSeries * gammaPair (ω.compose R) * b) = 0) :
    D (coeff (1 * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0 := by
  rw [deriv_chi_cell hω hp hf2 hA hspA D hb hl0 hl'0 hstrip hstrip' hDH, hρ]

/-- **`eq:two-frames` from the initial caps and the terminal agreements** (no star duality of the neutral
boards).  `tA` says `A` agrees on `R_0` with the terminal head `adj J` of its read, and so on. -/
theorem eqTwoFrames_of_agreements {K : Type*} [Field K] {w : ℕ} {H W : K⟦X⟧}
    (hW : constantCoeff W ≠ 0)
    {LA LJ LA' LJ' LB LC LB' LC' : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {CA IA CJ IJ CA' IA' CJ' IJ' CB IB CC IC CB' IB' CC' IC' : Finset (Fin (w + 1))}
    (hA : IsPaddedInverse (mulMat w H) LA CA IA) (hJ : IsPaddedInverse (mulMat w H) LJ CJ IJ)
    (hA' : IsPaddedInverse (mulMat w H) LA' CA' IA') (hJ' : IsPaddedInverse (mulMat w H) LJ' CJ' IJ')
    (hB : IsPaddedInverse (mulMat w H) LB CB IB) (hC : IsPaddedInverse (mulMat w H) LC CC IC)
    (hB' : IsPaddedInverse (mulMat w H) LB' CB' IB') (hC' : IsPaddedInverse (mulMat w H) LC' CC' IC')
    (iA : IA ⊆ IB ∧ CB ⊆ insert 0 CA) (iJ : IJ ⊆ IC ∧ CC ⊆ insert 0 CJ)
    (iA' : IA' ⊆ IB' ∧ CB' ⊆ insert 0 CA') (iJ' : IJ' ⊆ IC' ∧ CC' ⊆ insert 0 CJ')
    (h0A : 0 ∉ CA) (h0J : 0 ∉ CJ) (h0A' : 0 ∉ CA') (h0J' : 0 ∉ CJ')
    (hsum : projOpOf LA H (unitU w LA H) + projOpOf LJ H (unitU w LJ H) =
      projOpOf LA' H (unitU w LA' H) + projOpOf LJ' H (unitU w LJ' H))
    (tA : ∀ x, rhoRow w W ⬝ᵥ x = 0 → projOpOf LB H (unitU w LA H) *ᵥ x =
      adj (gram w W) (projOpOf LJ H (unitU w LJ H)) *ᵥ x)
    (tB : ∀ x, rhoRow w W ⬝ᵥ x = 0 → projOpOf LC H (unitU w LJ H) *ᵥ x =
      adj (gram w W) (projOpOf LA H (unitU w LA H)) *ᵥ x)
    (tA' : ∀ x, rhoRow w W ⬝ᵥ x = 0 → projOpOf LB' H (unitU w LA' H) *ᵥ x =
      adj (gram w W) (projOpOf LJ' H (unitU w LJ' H)) *ᵥ x)
    (tB' : ∀ x, rhoRow w W ⬝ᵥ x = 0 → projOpOf LC' H (unitU w LJ' H) *ᵥ x =
      adj (gram w W) (projOpOf LA' H (unitU w LA' H)) *ᵥ x) :
    ∃ α : K, projOpOf LB H (unitU w LA H) + projOpOf LC H (unitU w LJ H) -
      projOpOf LB' H (unitU w LA' H) - projOpOf LC' H (unitU w LJ' H) = α • E0 w W :=
  two_frames hW _ _ _ _ _ _ _ _ hsum
    (initialCap_of_include hA hB iA.1 iA.2 h0A) (initialCap_of_include hJ hC iJ.1 iJ.2 h0J)
    (initialCap_of_include hA' hB' iA'.1 iA'.2 h0A') (initialCap_of_include hJ' hC' iJ'.1 iJ'.2 h0J')
    tA tB tA' tB'

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

/-- **The structural inputs of `FreeHeadLineInputs` at the free head `1` of the `N = 20` mate**: the bounds and
the cap table `VV` of the end heads, the two cuts of the head's square, and the cardinality and prefix facts of
the initial cap. -/
theorem n20_line_structural :
    IsBase .b 1 0 {2} {0} ∧
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 0 = slotHead .b 1 0 {2} {0} 0 1 ∧
    headLists (wordX pairMate.cells) (wordY pairMate.cells) 3 2 6 = slotHead .b 1 0 {2} {0} 1 0 ∧
    1 < 2 + 1 ∧ 0 < 2 + 1 ∧ (∀ r ∈ ({2} : Finset ℕ), r < 2 + 1) ∧ (∀ c ∈ ({0} : Finset ℕ), c < 2 + 1) ∧
    IsCut (Prof.properPaddedInverse pairMate) (1 * 3) ∧
    IsCut (Prof.properPaddedInverse pairMate) (1 * 3 + (2 + 1)) ∧
    (slotHead .b 1 0 {2} {0} 0 1).2.card = (slotHead .b 1 0 {2} {0} 0 1).1.card + 1 ∧
    (∀ x, prefixCount (slotHead .b 1 0 {2} {0} 0 1).1 x + 1 ≤
      prefixCount (slotHead .b 1 0 {2} {0} 0 1).2 x) := by
  obtain ⟨hb, hI, hT, -⟩ := n20_native
  obtain ⟨h01, -, -, -⟩ := capTable_VV (s := 1) (t := 0) (R := {2}) (C := {0}) (by decide) (by decide)
  have hfr := n20_freeHeadCuts 1 (by norm_num) (by
    rintro ⟨a, l, hl, h1, h2⟩
    have := (pairMate_free_heads 1 le_rfl (by norm_num)).1
    exact (pairMate_free_heads 1 le_rfl (by norm_num)).2 rfl ⟨a, l, hl, h1, h2⟩)
  refine ⟨hb, hI, hT, by norm_num, by norm_num, by decide, by decide, hfr.1, ?_, ?_, ?_⟩
  · simpa using hfr.2
  · rw [h01]; decide
  · rw [h01]
    intro x
    unfold prefixCount
    rcases Nat.lt_or_ge x 3 with hx | hx
    · interval_cases x <;> decide
    · have e1 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).1 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      have e2 : Finset.filter (fun r => r ≤ x) (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 =
          (({2}, {1, 0}) : Finset ℕ × Finset ℕ).2 :=
        Finset.filter_true_of_mem (by intro y hy; simp at hy; omega)
      rw [e1, e2]; decide

end SkewRestorationClock.Grid
