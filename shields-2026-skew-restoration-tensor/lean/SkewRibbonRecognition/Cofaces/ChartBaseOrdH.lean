-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartBaseOrdH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartTransferOrdH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH

/-!
# The left record of the wave-free ordinary chart at a private row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`): the response `landingF₁` is read from
the wave-free alphabet `landingBaseAlphabet`, which agrees with the full chart alphabet up to
`N = r + v` (`landingAlphabet_eq_base_low`).  The coframe `cfK` of `J` involves letters up to `N`
only (`cfK_congrH`), so `chart_leftRecord_privateH` holds for the wave-free alphabet
(`chartBase_leftRecord_privateH`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Congr

variable {K : Type*} [Field K] (hk hk' : ℤ → K) {n : ℕ}

theorem cofaceGK_congrH (Q : Profile n) (h : ∀ m ≤ Q.xi 0, hk m = hk' m) (j : Fin n) :
    cofaceGK hk Q j = cofaceGK hk' Q j := by
  have hb : ∀ i : Fin n, properRows Q i ≤ Q.xi 0 := fun i =>
    Q.xi_strictAnti.antitone (Fin.zero_le i.succ)
  have hc : ∀ j : Fin n, 0 ≤ properCols Q j := fun j => by
    simp only [properCols]
    have := Q.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have e1 : jtK hk (properRows Q) (properCols Q) = jtK hk' (properRows Q) (properCols Q) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact h _ (by have := hb i; have := hc j; omega)
  have e2 : (fun i => hk (properRows Q i)) = fun i => hk' (properRows Q i) := by
    funext i; exact h _ (hb i)
  unfold cofaceGK
  rw [e1, e2]

theorem cfK_congrH (P : Profile n) (h : ∀ m ≤ P.xi 0, hk m = hk' m) (x : ℤ) :
    cfK hk P x = cfK hk' P x := by
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  unfold cfK
  by_cases hx : x = P.xi 0
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx]
    by_cases hex : ∃ j : Fin n, P.xi j.succ = x
    · rw [dif_pos hex, dif_pos hex]
      exact cofaceGK_congrH hk hk' P.rotate (fun m hm => h m (by rw [← hQ0]; exact hm)) _
    · rw [dif_neg hex, dif_neg hex]

end Congr

section Base

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

set_option maxHeartbeats 800000 in
/-- **The first-order left record of the wave-free ordinary chart at a private row.** -/
theorem chartBase_leftRecord_privateH {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (b : Fin k) (hb : (L.μ.width : ℤ) < B₀ b) :
    PowerSeries.coeff 1 (Comparison.leftRecord (landingBaseAlphabet L s.toNat t.toNat) L.μ.period.toNat s
        B₀ C₀ b) =
      -cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (B₀ b) /
        cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH hl hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hag : ∀ m ≤ P.xi 0, landingAlphabet L s.toNat t.toNat m =
      landingBaseAlphabet L s.toNat t.toNat m := fun m hm =>
    landingAlphabet_eq_base_low L _ _ m (by rw [hrz]; omega)
  have hneg : ∀ m < 0, landingBaseAlphabet L s.toNat t.toNat m = 0 := fun m hm => by
    unfold landingBaseAlphabet chartAlphabet; simp [hm]
  obtain ⟨h0f, hdetTf, hcf0f⟩ := chart_local_hypsH hc hph B₀ C₀ hBi hCi hB hC
  have hcf := cfK_congrH (landingAlphabet L s.toNat t.toNat)
    (landingBaseAlphabet L s.toNat t.toNat) P hag
  have hbr : ∀ i : Fin k, B₀ i < L.μ.period := fun i =>
    ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
  have hcn : ∀ j : Fin k, 0 ≤ C₀ j := fun j =>
    ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
  have e0 : blockZero (landingBaseAlphabet L s.toNat t.toNat) B₀ C₀ =
      blockZero (landingAlphabet L s.toNat t.toNat) B₀ C₀ := by
    ext i j; simp only [blockZero, Matrix.of_apply]
    exact (hag _ (by have := hbr i; have := hcn j; omega)).symm
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i ≤ P.xi 0 := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have eT : jtK (landingBaseAlphabet L s.toNat t.toNat) (properRows P.rotate)
      (properCols P.rotate) =
      jtK (landingAlphabet L s.toNat t.toNat) (properRows P.rotate) (properCols P.rotate) := by
    ext i j; simp only [jtK, Matrix.of_apply]
    exact (hag _ (by have := hrow i; have := hcol j; omega)).symm
  have hcf0 : cfK (landingBaseAlphabet L s.toNat t.toNat) P ((L.μ.period : ℤ) + s) ≠ 0 := by
    rw [← hcf]; exact hcf0f
  exact leftRecord_private_ordinary_detH _ hneg hl hc hph B₀ C₀ hBi hCi hB hC
    (by rw [e0]; exact h0f) (by rw [eT]; exact hdetTf) hcf0 b hb

end Base

end SkewRibbonRecognition
