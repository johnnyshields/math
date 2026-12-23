-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartTransferOrdH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartTransferOrdH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartTransferOrdH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartLettersOrdH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH
import SkewRibbonRecognition.Cofaces.RowRecordGenH

/-!
# The hypotheses of the left-record theorem on the chart alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:source-chart`): the three
hypotheses of `leftRecord_private_ordinary_detH` for the alphabet of the ordinary chart, from the
specialization of its letters to those of `Λ` (`ordinary_chart_specializationH`).

For letters `f ∘ hR` with `f : R → K` injective and `φ : R → Frac Λ` sending `hR n` to `h_n` for
`n < M`, a Jacobi-Trudi determinant or a coframe coordinate that is nonzero over `Λ` and involves only
letters below `M` is nonzero over `K`.

* `jtK_det_ne_zero_of_specH`: the determinant of a Jacobi-Trudi matrix.
* `inv_mulVec_ne_zero_of_specH`: an entry of `T⁻¹ b`.
* `cofaceGK_ne_zero_of_spec`, `cfK_ne_zero_of_spec`: the coframe coordinates, hence `cf_{r+s} ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

theorem inv_mulVec_mapH {R F : Type*} [CommRing R] [Field F] (g : R →+* F) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (b : Fin k → R) (j : Fin k) :
    ((A.map g)⁻¹ *ᵥ fun i => g (b i)) j = (A.map g).det⁻¹ * g ((adjugate A *ᵥ b) j) := by
  rw [inv_eq_adj, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, adjugate_map_eq]
  congr 1
  have : (fun i => g (b i)) = g ∘ b := rfl
  rw [this, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, map_sum]
  simp only [Matrix.map_apply, Function.comp_apply, map_mul]

section Spec

variable {R : Type*} [CommRing R] {K : Type*} [Field K] (f : R →+* K) (hf : Function.Injective f)
  (φ : R →+* FractionRing Lambda) (hR : ℤ → R) (M : ℤ)
  (hφ : ∀ n : ℤ, n < M → φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n))
include hf hφ

theorem jtK_det_ne_zero_of_specH {k : ℕ} (ξ ζ : Fin k → ℤ) (hb : ∀ i j, ξ i - ζ j < M)
    (h : (jtF ξ ζ).det ≠ 0) : (jtK (fun n => f (hR n)) ξ ζ).det ≠ 0 := by
  have e1 : (jtR hR ξ ζ).map φ = jtF ξ ζ := by
    ext i j; simp only [jtR, Matrix.map_apply, Matrix.of_apply, jtF, SkewGluing.jtMatrix]
    exact hφ _ (hb i j)
  have e2 : jtK (fun n => f (hR n)) ξ ζ = (jtR hR ξ ζ).map f := by
    ext i j; simp [jtK, jtR]
  rw [e2]
  exact det_ne_zero_of_spec f hf φ _ (by rw [e1]; exact h)

theorem inv_mulVec_ne_zero_of_specH {k : ℕ} (ξ ζ : Fin k → ℤ) (hb : ∀ i j, ξ i - ζ j < M)
    (hb' : ∀ i, ξ i < M) (j : Fin k)
    (h : ((jtF ξ ζ)⁻¹ *ᵥ zeroCol ξ) j ≠ 0) :
    ((jtK (fun n => f (hR n)) ξ ζ)⁻¹ *ᵥ fun i => f (hR (ξ i))) j ≠ 0 := by
  have e1 : (jtR hR ξ ζ).map φ = jtF ξ ζ := by
    ext i j; simp only [jtR, Matrix.map_apply, Matrix.of_apply, jtF, SkewGluing.jtMatrix]
    exact hφ _ (hb i j)
  have e2 : jtK (fun n => f (hR n)) ξ ζ = (jtR hR ξ ζ).map f := by
    ext i j; simp [jtK, jtR]
  have e3 : zeroCol ξ = fun i => φ (hR (ξ i)) := by
    funext i; simp [zeroCol, hφ _ (hb' i)]
  rw [e3, ← e1] at h
  have hdF : ((jtR hR ξ ζ).map φ).det ≠ 0 := fun h0 => h (by simp [inv_eq_adj, h0])
  have hdK := det_ne_zero_of_spec f hf φ (jtR hR ξ ζ) hdF
  rw [e2]
  set A := jtR hR ξ ζ
  set b : Fin k → R := fun i => hR (ξ i)
  rw [inv_mulVec_mapH φ A b j] at h
  rw [inv_mulVec_mapH f A b j]
  refine mul_ne_zero (inv_ne_zero (by rw [det_map_eq]; rwa [det_map_eq] at hdK)) ?_
  intro h0
  apply right_ne_zero_of_mul h
  rw [(map_eq_zero_iff f hf).mp h0, map_zero]

end Spec


section Chart

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

set_option maxHeartbeats 800000 in
/-- **The three determinant hypotheses on the chart alphabet.** -/
theorem chart_local_hypsH {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    :
    (blockZero (landingAlphabet L s.toNat t.toNat) B₀ C₀).det ≠ 0 ∧
    (jtK (landingAlphabet L s.toNat t.toNat) (properRows (cellProfile L.μ.E).2.rotate)
      (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 ∧
    cfK (landingAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0 := by
  classical
  obtain ⟨R, _, f, φ, hR, hf, hfR, hφ⟩ := ordinary_chart_specializationH hc hph
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWordsH hl hc hph
  obtain ⟨-, -, -, hWX, -⟩ := ordinary_flagsH hl hc hph
  set M : ℤ := 2 * L.μ.period with hM
  have hr1 : 1 ≤ L.μ.period := by omega
  set P := (cellProfile L.μ.E).2 with hPdef
  have hN : P.xi 0 = (L.μ.period : ℤ) + L.μ.width := by
    have := span_eq_xi_zero hl.1.1
    rw [← this]; exact hsp
  have hQ0 : P.rotate.xi 0 = P.xi 0 := by
    rw [Profile.xi_rotate]; simp [Profile.zeta_last]
  have hrow : ∀ i : Fin (cellProfile L.μ.E).1, properRows P.rotate i < M := fun i => by
    have := P.rotate.xi_strictAnti.antitone (Fin.zero_le i.succ)
    simp only [properRows]; omega
  have hcol : ∀ j : Fin (cellProfile L.μ.E).1, 0 ≤ properCols P.rotate j := fun j => by
    simp only [properCols]
    have := P.rotate.zeta_strictAnti.antitone (Fin.le_last j.castSucc)
    rw [Profile.zeta_last] at this; exact this
  have hb2 : ∀ i j, properRows P.rotate i - properCols P.rotate j < M := fun i j => by
    have := hrow i; have := hcol j; omega
  -- the three hypotheses
  have hdetT : (jtK (fun n => f (hR n)) (properRows P.rotate) (properCols P.rotate)).det ≠ 0 :=
    jtK_det_ne_zero_of_specH f hf φ hR M (fun n hn => hφ n hn) _ _ hb2
      (by
        have := hΛK_detKH (properRows_strictAnti P.rotate) (properCols_strictAnti P.rotate)
          (fun i => P.rotate.zeta_le_xi_succ i)
        have e : jtK hΛK (properRows P.rotate) (properCols P.rotate) =
            jtF (properRows P.rotate) (properCols P.rotate) := by
          ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
        rwa [e] at this)
  have h0 : (blockZero (fun n => f (hR n)) B₀ C₀).det ≠ 0 := by
    have hb3 : ∀ i j, B₀ i - C₀ j < M := fun i j => by
      have h1 := ((hB (B₀ i)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2.2
      have h2 := ((hC (C₀ j)).1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2.1
      omega
    have : blockZero (fun n => f (hR n)) B₀ C₀ = jtK (fun n => f (hR n)) B₀ C₀ := rfl
    rw [this]
    refine jtK_det_ne_zero_of_specH f hf φ hR M (fun n hn => hφ n hn) _ _ hb3 ?_
    have := ordinary_blockZero_det_ne_zero_genH hΛK hΛK_detKH hl hc hph
      B₀ C₀ hBi hCi hB hC
    have e : blockZero hΛK B₀ C₀ = jtK hΛK B₀ C₀ := rfl
    have e2 : jtK hΛK B₀ C₀ = jtF B₀ C₀ := by
      ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
    rwa [e, e2] at this
  have hcf0 : cfK (fun n => f (hR n)) P ((L.μ.period : ℤ) + s) ≠ 0 := by
    have hX : (L.μ.period : ℤ) + s ∈ betaX L.μ.E := hWX s (mem_ordMarkRows.2 (Or.inl rfl))
    obtain ⟨k0, -, hk0⟩ := Finset.mem_image.1 hX
    rw [← hk0]
    clear hk0
    induction k0 using Fin.cases with
    | zero => rw [cfK_xi_zero]; exact one_ne_zero
    | succ j =>
      rw [cfK_xi_succ]
      unfold cofaceGK
      refine neg_ne_zero.mpr ?_
      refine inv_mulVec_ne_zero_of_specH f hf φ hR M (fun n hn => hφ n hn) _ _ hb2
        (fun i => hrow i) j.rev ?_
      have := cofaceG_ne_zero P.rotate j.rev
      unfold cofaceG at this
      exact fun h => this (by rw [h, neg_zero])
  have hneg : ∀ m < 0, f (hR m) = 0 := fun m hm => by
    rw [show f (hR m) = landingAlphabet L s.toNat t.toNat m from congrFun hfR m]
    unfold landingAlphabet chartAlphabet
    simp [hm]
  rw [← hfR]
  exact ⟨h0, hdetT, hcf0⟩

set_option maxHeartbeats 800000 in
/-- **The first-order left record of the ordinary chart at a private row.**  For the alphabet of the
chart of an ordinary landing and any listings `B₀`, `C₀` of the native rows and columns,
`[u¹] L_b = -cf_{B₀ b} / cf_{r+s}` at every private row, where `cf` is the left coframe of `J` over
the chart alphabet. -/
theorem chart_leftRecord_privateH {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX L.μ.E ∧ 0 < x ∧ x < L.μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔
      y ∈ betaY L.μ.E ∧ 0 ≤ y ∧ y < L.μ.period ∧ y ≠ t)
    (b : Fin k) (hb : (L.μ.width : ℤ) < B₀ b) :
    PowerSeries.coeff 1 (Comparison.leftRecord (landingAlphabet L s.toNat t.toNat) L.μ.period.toNat s B₀ C₀
        b) =
      -cfK (landingAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (B₀ b) /
        cfK (landingAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  obtain ⟨h0, hdetT, hcf0⟩ := chart_local_hypsH hc hph B₀ C₀ hBi hCi hB hC
  have hneg : ∀ m < 0, landingAlphabet L s.toNat t.toNat m = 0 := fun m hm => by
    unfold landingAlphabet chartAlphabet; simp [hm]
  exact leftRecord_private_ordinary_detH _ hneg L.legal hc hph B₀ C₀ hBi hCi hB hC h0 hdetT hcf0
    b hb

end Chart

end SkewRibbonRecognition
