/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopProfiles.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopPair
import SkewRestorationClock.Cell.N17Unique
import SkewRestorationClock.Operators.SpanHeadChart

/-!
# `EnterBoardData` for a pair of profiles, and the converse of the mirror pivot

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), «Heads» (`lem:paired`, `lem:enter`).

* `chi_of_profile_pair`: for connected profiles `PF`, `PH` with equal Schur functions and
  `span PH = span PF`, the terminal values of the two proper boards agree,
  `coeff m (valueV m L_F) = coeff m (valueV m L_H)` (`m = span PF`): both equal
  `s / ∂_L s` (`lem:paired`, `chi_eq_schur_div_pderiv`).  The hypothesis `hχ` of `EnterBoardData`
  is therefore not an input for a pair of profiles.
* `exists_enterBoardData_of_profiles`: board data for the proper boards of `PF` (source) and `PH`
  (mate, transported along `span PH = span PF`); the inputs left are the cuts of the four boards at
  `s`, `s + w + 1`, `w + 1` and the four source inclusions of `lem:include` at the window `s`.
* `adj_first_row_of_pivot`: the converse of `pivot_of_adj_first_row`: if `D e_w` has order `c`, the
  first row of the adjoint `D^*` vanishes beyond `d = w - c` and its entry `d` is `[z^c] D e_w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

/-- **`hχ` for a pair of Schur-equal profiles** (`lem:paired`). -/
theorem chi_of_profile_pair {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) :
    coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (castBoard PH hm) jtSeries) :=
  chi_of_profiles PF PH hS hm

/-- **`EnterBoardData` for a pair of Schur-equal profiles.** -/
theorem exists_enterBoardData_of_profiles {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {w s : ℕ}
    (hws : s + (w + 1) ≤ Prof.span PF + 1) (hs1 : 1 ≤ s)
    (cF1 : IsCut (Prof.properPaddedInverse PF) s)
    (cF2 : IsCut (Prof.properPaddedInverse PF) (s + (w + 1)))
    (cF0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cG1 : IsCut (antiT (Prof.properPaddedInverse PF)) s)
    (cG2 : IsCut (antiT (Prof.properPaddedInverse PF)) (s + (w + 1)))
    (cG0 : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (cH1 : IsCut (castBoard PH hm) s) (cH2 : IsCut (castBoard PH hm) (s + (w + 1)))
    (cH0 : IsCut (castBoard PH hm) (w + 1))
    (cK1 : IsCut (antiT (castBoard PH hm)) s)
    (cK2 : IsCut (antiT (castBoard PH hm)) (s + (w + 1)))
    (cK0 : IsCut (antiT (castBoard PH hm)) (w + 1))
    (hinc : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      InclAt CF IF s w hws) :
    ∃ D : EnterBoardData (Prof.span PF) w s,
      D.LF = Prof.properPaddedInverse PF ∧ D.LH = castBoard PH hm := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, -⟩ := span_head_boards PF PH hS hm
  obtain ⟨hI1, hI2, hI3, hI4⟩ := hinc CF IF hF
  exact ⟨⟨Prof.properPaddedInverse PF, castBoard PH hm, CF, IF, CH, IH, hF, hH, h0F, h0H, hlF,
    hlH, chi_of_profile_pair PF PH hS hm, hws, cF1, cF2, cF0, cG1, cG2, cG0, cH1, cH2, cH0, cK1,
    cK2, cK0, hI1, hI2, hI3, hI4, hs1⟩, rfl, rfl⟩

section Converse

variable {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧}

/-- **The first row of the adjoint from the order of `D e_w`.** -/
theorem adj_first_row_of_pivot (hW : constantCoeff W ≠ 0)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {d c : ℕ} (hcd : c + d = w)
    (hv : Vz (D *ᵥ mono w w) c) :
    (∀ j : Fin (w + 1), d < (j : ℕ) → adj (gram w W) D 0 j = 0) ∧
      adj (gram w W) D 0 ⟨d, by omega⟩ = (D *ᵥ mono w w) ⟨c, by omega⟩ := by
  have key : ∀ j : Fin (w + 1), constantCoeff W * adj (gram w W) D 0 j =
      ∑ k : Fin (w + 1), gram w W j k * (D *ᵥ mono w w) k := by
    intro j
    have h1 := bilG_adj hW D (mono w (j : ℕ)) (mono w w)
    rw [bilG_mono_right_top, bilG_mono_left W (j : ℕ) (by omega)] at h1
    · have e : adj (gram w W) D *ᵥ mono w (j : ℕ) = fun i => adj (gram w W) D i j := by
        funext i; rw [mulVec_mono _ (by omega)]
      rw [e] at h1
      exact h1
  have hsum : ∀ j : Fin (w + 1), ∑ k : Fin (w + 1), gram w W j k * (D *ᵥ mono w w) k =
      ∑ k : Fin (w + 1), if (k : ℕ) ≥ c then gram w W j k * (D *ᵥ mono w w) k else 0 := by
    intro j
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) ≥ c
    · simp [hk]
    · rw [if_neg hk, hv k (by omega), mul_zero]
  refine ⟨fun j hj => ?_, ?_⟩
  · have h0 : ∑ k : Fin (w + 1), gram w W j k * (D *ᵥ mono w w) k = 0 := by
      rw [hsum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (k : ℕ) ≥ c
      · rw [if_pos hk, gram_apply', if_neg (by omega), zero_mul]
      · rw [if_neg hk]
    have := key j
    rw [h0] at this
    exact (mul_eq_zero.mp this).resolve_left hW
  · have h0 : ∑ k : Fin (w + 1), gram w W ⟨d, by omega⟩ k * (D *ᵥ mono w w) k =
        constantCoeff W * (D *ᵥ mono w w) ⟨c, by omega⟩ := by
      rw [hsum, Finset.sum_eq_single (⟨c, by omega⟩ : Fin (w + 1))]
      · rw [if_pos le_rfl, gram_apply', if_pos (by simp; omega)]
        have : w - d - c = 0 := by omega
        rw [this, coeff_zero_eq_constantCoeff_apply]
      · intro k _ hk
        by_cases hkc : (k : ℕ) ≥ c
        · rw [if_pos hkc, gram_apply', if_neg (by
            have : (k : ℕ) ≠ c := fun h => hk (Fin.ext h)
            simp; omega), zero_mul]
        · rw [if_neg hkc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have := key ⟨d, by omega⟩
    rw [h0] at this
    exact mul_left_cancel₀ hW this

end Converse

end SkewRestorationClock.Cell
