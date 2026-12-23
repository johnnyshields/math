-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckPPZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckPPZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckPPZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckEmpty
import SkewRibbonRecognition.Completion.LineDeckNoCur

/-!
# The numerator block of the first matrix from the nonvanishing of `H_a`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the cutoff equation gives
`H_a C_{PP} = 0` with `H_a = R_0 ∑_{n ≥ 1} (-W_n) U_{n-1}` (`unfurled_blocks_empty`).  When some
`H_a` is nonzero, `C_{PP} = 0`, exactly as `landingGG_zero_empty` obtains `C_{GG} = 0` from
`J_a ≠ 0`.

* `LandingHNonzero`: some cutoff `a ∈ [1, M]` has `H_a ≠ 0` at the returned coordinates.
* `landingPP_zero_of_H`: the numerator block vanishes under `LandingHNonzero`.
* `landingBranchI_of_H`: `LandingBranchI` under `LandingHNonzero`; no opposite field is used.

`LandingHNonzero` is an open input, not proved.  It is the `U = 1/R` analog of `ph:all-J`.  The
paper's own route to `C_PP = 0` when some `K_a ≠ 0` is the opposite own field (`LineDeckOppAnti`),
and the paper claims `H_2 ≠ 0` only for a half-turn pair.  Evidence for the statement, by exact
modular tests: `scripts/check_coarse_H.py` finds some `H_a` nonzero modulo `e` for every coequal
pair of at most 11 cells (2510 pairs, 24 not half-turns); `scripts/check_H1_reduction.py` shows
`H_1 = ∑_j ΔA(j, 0) U_j` and `H_1 ≠ 0` for all of them; `scripts/check_firstsplice_nonhalf.py`
shows `J_2 = 0` for four non-half pairs while `H_1, H_2 ≠ 0`, so `LandingFirstSplice` cannot be
the source.  A transposition of `ph:all-J` does not give it.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- Some cutoff weight `H_a` of the numerator block is nonzero at the returned coordinates. -/
def LandingHNonzero (L : LandingData) (s : ℕ) : Prop :=
  ∃ a : ℕ, 1 ≤ a ∧ a ≤ L.M ∧
    clockElt L s * ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
      (-unfW L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s)⁻¹ ≠ 0

/-- **The numerator block of the first matrix vanishes when some `H_a` is nonzero.** -/
theorem landingPP_zero_of_H {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (B₀ b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (C₀ c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v B₀ C₀ Q g a)
    (hH : LandingHNonzero L s) :
    ∀ p p' : OutsideP L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inl p') = 0 := by
  classical
  have hBf : (fun b => (B₀ b : ℤ)) = listOf (landingRows L) (landingRows L).card := funext hB
  have hCf : (fun c => (C₀ c : ℤ)) = listOf (landingColsOrd L t) (landingRows L).card :=
    funext hC
  obtain ⟨a, ha1, haM, hHa⟩ := hH
  obtain ⟨-, -, hPP⟩ := unfurled_blocks_empty (L := L) Hb hr a ha1 haM (hden _ ha1 haM)
    (by rw [hBf, hCf]; exact d) (by rw [hBf, hCf]; exact hk)
  intro p p'
  rw [hBf, hCf] at hPP
  have hmix : ¬ L.μ.case.IsMixed := d.hmix
  have h0 := (mul_eq_zero.mp (hPP p p')).resolve_left hHa
  unfold firstMatrix
  rw [outsideDer_eq, landingF₁_eq_wholeResp hmix hw s t σ]
  exact h0

/-- **`LandingBranchI` from `LandingHNonzero`**: the numerator block vanishes by `H_a ≠ 0` and the
denominator block by `landingGG_zero_first`. -/
theorem landingBranchI_of_H {s t r v : ℕ} {B₀ C₀ : Fin (landingRows L).card → ℕ} {Q β τ : ℕ}
    (Hb : EmptyBaselineHyp L s t r v (natRows L) (natCols L t) Q β τ) (hr : r = L.μ.period.toNat)
    (hw : 0 ≤ L.μ.width) (σ : Fin (landingRows L).card)
    (hB : ∀ b, (natRows L b : ℤ) = listOf (landingRows L) (landingRows L).card b)
    (hC : ∀ c, (natCols L t c : ℤ) = listOf (landingColsOrd L t) (landingRows L).card c)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) L.M)
    (hk : FineKilling L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card))
    (hden : ∀ a, 1 ≤ a → a ≤ L.M → ∀ g, DenWaveCurrent L s t r v (natRows L) (natCols L t) Q g a)
    (hH : LandingHNonzero L s) : LandingBranchI L s t σ :=
  fun _ => ⟨landingPP_zero_of_H Hb hr hw σ hB hC d hk hden hH, landingGG_zero_first Hb σ⟩

end SkewRibbonRecognition.Comparison
