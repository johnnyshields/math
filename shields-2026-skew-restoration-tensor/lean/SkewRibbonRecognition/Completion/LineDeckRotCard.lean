-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LineDeckRotCard.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LineDeckRotCard.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LineDeckRotCard.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckRotData

/-!
# The native lists of the half-turn landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: the baseline data of a
landing and of its half-turn share the native row and column sets, so the native lists of
`L.rotate` are those of `L` up to the identification of the two index types `Fin k`.

* `natListOf_congr`: the increasing listing of a set under a change of the set and of the length.
* `EmptyBaselineHyp.reindex`: baseline data transported along an equivalence of index types.
* `rotate_card_eq`, `natRows_rotate`, `natCols_rotate`: the native lists of `L.rotate`.
* `EmptyRotSameData.toRotNat`: the baseline data of `L.rotate` at its own native lists.
* `landingBranchI_of_opposite_rot`: `LandingBranchI` from `EmptyRotSameData` and the duality.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints SkewGluing.FoldSupplied

theorem natListOf_congr {S S' : Finset ℕ} {k k' : ℕ} (hS : S = S') (hk : k = k') (i : Fin k) :
    natListOf S k i = natListOf S' k' (Fin.cast hk i) := by
  subst hS; subst hk; rfl

/-- Baseline data transported along an equivalence of the index types of the native lists. -/
def EmptyBaselineHyp.reindex {L : LandingData} {s t r v : ℕ} {k k' : ℕ} {B₀ C₀ : Fin k → ℕ}
    {Q β τ : ℕ} (H : EmptyBaselineHyp L s t r v B₀ C₀ Q β τ) (e : Fin k' ≃ Fin k) :
    EmptyBaselineHyp L s t r v (B₀ ∘ e) (C₀ ∘ e) Q β τ where
  o := H.o
  hcurE := H.hcurE
  hc := H.hc
  hph := H.hph
  hr := H.hr
  hv := H.hv
  hBinj := H.hBinj.comp e.injective
  hCinj := H.hCinj.comp e.injective
  hρ y := (H.hρ y).trans ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  hκ y := (H.hκ y).trans ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  hBset x := (H.hBset x).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  hCset y := (H.hCset y).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  hlo b := H.hlo (e b)
  hQ := H.hQ
  hβ := H.hβ
  hQβ := H.hQβ
  hsβ := H.hsβ

section Rot

variable {L : LandingData} {s t r v : ℕ} {Q β τ : ℕ}

theorem rotate_period_toNat {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    L.rotate.μ.period.toNat = L.μ.period.toNat := by
  have h1 := D.H.hr
  have h2 := D.Hrot.hr
  omega

theorem rotate_rowSet {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    mixRowSet L.rotate.μ.E L.rotate.μ.period.toNat = mixRowSet L.μ.E L.μ.period.toNat := by
  have hp := rotate_period_toNat D
  have h1 := D.H.hr
  ext x
  rw [hp]
  have hr : L.μ.period.toNat = r := by omega
  rw [hr, D.Hrot.hBset, D.H.hBset]

theorem rotate_colSet {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    mixColSet L.rotate.μ.E L.rotate.μ.period.toNat t = mixColSet L.μ.E L.μ.period.toNat t := by
  have hp := rotate_period_toNat D
  have h1 := D.H.hr
  ext x
  rw [hp]
  have hr : L.μ.period.toNat = r := by omega
  unfold mixColSet
  rw [hr, D.Hrot.hCset, D.H.hCset]

theorem rotate_card_eq {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    (landingRows L.rotate).card = (landingRows L).card := by
  unfold landingRows
  rw [rotate_rowSet D]

theorem natRows_rotate {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    natRows L.rotate = natRows L ∘ Fin.cast (rotate_card_eq D) := by
  funext i
  unfold natRows
  exact natListOf_congr (rotate_rowSet D) (rotate_card_eq D) i

theorem natCols_rotate {k : ℕ} {B₀ C₀ : Fin k → ℕ}
    (D : EmptyRotSameData L s t r v B₀ C₀ Q β τ) :
    natCols L.rotate t = natCols L t ∘ Fin.cast (rotate_card_eq D) := by
  funext i
  unfold natCols
  exact natListOf_congr (rotate_colSet D) (rotate_card_eq D) i

/-- **The baseline data of `L.rotate` at its own native lists**, from the baseline data of the
pair at the lists of `L`. -/
noncomputable def EmptyRotSameData.toRotNat (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ) :
    EmptyBaselineHyp L.rotate s t r v (natRows L.rotate) (natCols L.rotate t) Q β τ := by
  have H' := D.Hrot.reindex (finCongr (rotate_card_eq D))
  rw [natRows_rotate D, natCols_rotate D]
  exact H'

/-- **`LandingBranchI` from the baseline data of the pair and the duality.** -/
theorem landingBranchI_of_opposite_rot
    (D : EmptyRotSameData L s t r v (natRows L) (natCols L t) Q β τ)
    (hr : r = L.μ.period.toNat) (hcur : ∀ μ, LandingWaveCurrents L s t μ)
    (hcurRot : ∀ μ, LandingWaveCurrents L.rotate s t μ)
    (σ : Fin (landingRows L).card) (σ' : Fin (landingRows L.rotate).card)
    (φ : CoordField (LandingCoords L.rotate) →+* CoordField (LandingCoords L))
    (hdual : OppositeDuality L s t σ σ' φ) :
    LandingBranchI L s t σ :=
  landingBranchI_of_opposite_nat D.H hr hcur σ D.toRotNat hcurRot σ' φ hdual

end Rot

end SkewRibbonRecognition.Comparison
