/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.SourceChart

/-!
# The source chart lemma, as one declaration

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-source-chart`,
`ph:mixed-source-chart`, `ph:empty-chart`).

`SourceChartLemma` states the lemma for the three charts at once.  For each of the ordinary, mixed
and empty finers, over any commutative ring `K` of coordinates and under the support hypotheses
derived from the finer flags (`chartSupport_of_flags`, `mixedChartSupport_of_flags`):

* **direct map**: the coefficients of `(P_full, G_full)` return the seed off the returned and
  outside exponents, every returned coefficient (with sign `-1` on the mixed denominator) and
  every outside coefficient; in particular the returned coefficients are unchanged when an
  outside coefficient is varied;
* **inverse map**: whenever the fixed-word determinant of the whole series `H = P_full / G_full`
  is a unit, two charts with the same fixed seed `G₀`, the same unknown columns and the same
  whole series agree in every returned coordinate, every outside coordinate and the seed.

`sourceChartLemma_proved` proves it unconditionally.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

/-- **`ph:source-chart`, the mixed chart is injective where the fixed determinant is a unit.** -/
theorem mixed_chart_injective {K : Type*} [CommRing K] {k M r s : ℕ} {A B : Finset (ℕ × ℕ)}
    (G₀ H : PowerSeries K) (x c : Fin k → ℕ) (hdet : IsUnit (fixedMatrix H x c).det)
    {P₁ G₁ P₂ G₂ : K[X]} (h₁ : MixedChartSupport M r s A B P₁ G₁)
    (h₂ : MixedChartSupport M r s A B P₂ G₂)
    (R₁ R₂ : ℕ → K) (α₁ α₂ β₁ β₂ : ℕ × ℕ → K) (g₁ g₂ : Fin k → K)
    (hden₁ : (mixedGFull M r s G₁ R₁ B β₁ : PowerSeries K) = denomWith G₀ c g₁)
    (hden₂ : (mixedGFull M r s G₂ R₂ B β₂ : PowerSeries K) = denomWith G₀ c g₂)
    (hH₁ : (mixedGFull M r s G₁ R₁ B β₁ : PowerSeries K) * H = mixedPFull M r P₁ A α₁)
    (hH₂ : (mixedGFull M r s G₂ R₂ B β₂ : PowerSeries K) * H = mixedPFull M r P₂ A α₂)
    (hrow₁ : ∀ a, (mixedPFull M r P₁ A α₁).coeff (x a) = 0)
    (hrow₂ : ∀ a, (mixedPFull M r P₂ A α₂).coeff (x a) = 0) :
    (∀ e, e ∉ waveExps M r A → P₁.coeff e = P₂.coeff e) ∧
      (∀ e, e ∉ retExps M r s → e ∉ waveExps M r B → G₁.coeff e = G₂.coeff e) ∧
      (∀ j ∈ Finset.Icc 1 M, R₁ j = R₂ j) ∧ (∀ p ∈ A, α₁ p = α₂ p) ∧
        ∀ p ∈ B, β₁ p = β₂ p := by
  have hn₁ : ∀ a, coeff (x a) (denomWith G₀ c g₁ * H) = 0 := fun a => by
    rw [← hden₁, hH₁, Polynomial.coeff_coe]; exact hrow₁ a
  have hn₂ : ∀ a, coeff (x a) (denomWith G₀ c g₂ * H) = 0 := fun a => by
    rw [← hden₂, hH₂, Polynomial.coeff_coe]; exact hrow₂ a
  obtain ⟨hg, hGH⟩ := fixedWord_unique G₀ H x c g₁ g₂ hdet hn₁ hn₂
  have hP : mixedPFull M r P₁ A α₁ = mixedPFull M r P₂ A α₂ := by
    apply Polynomial.coe_injective
    rw [← hH₁, ← hH₂, hden₁, hden₂, hGH]
  have hG : mixedGFull M r s G₁ R₁ B β₁ = mixedGFull M r s G₂ R₂ B β₂ := by
    apply Polynomial.coe_injective
    rw [hden₁, hden₂, hg]
  have e₁ := mixed_chart_recover h₁ R₁ α₁ β₁
  have e₂ := mixed_chart_recover h₂ R₂ α₂ β₂
  refine ⟨fun e he => ?_, fun e he1 he2 => ?_, fun j hj => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← e₁.1 e he, ← e₂.1 e he, hP]
  · rw [← e₁.2.1 e he1 he2, ← e₂.2.1 e he1 he2, hG]
  · have := e₁.2.2.1 j hj
    rw [hG, e₂.2.2.1 j hj] at this
    exact (neg_injective this).symm
  · rw [← e₁.2.2.2.1 p hp, ← e₂.2.2.2.1 p hp, hP]
  · rw [← e₁.2.2.2.2 p hp, ← e₂.2.2.2.2 p hp, hG]

/-- **`ph:source-chart`.**  For the ordinary, the mixed and the empty finer: the returned
coefficients, the outside coefficients and the seed are read back from the chart, and are
determined by the whole series whenever the fixed-word determinant is a unit. -/
def SourceChartLemma : Prop :=
  ∀ (K : Type) [CommRing K],
    -- ordinary
    (∀ {M r s : ℕ} {A B : Finset (ℕ × ℕ)} {P' G' : K[X]}, ChartSupport M r s A B P' G' →
      ∀ (R : ℕ → K) (α β : ℕ × ℕ → K),
        (∀ e, e ∉ retExps M r s → e ∉ waveExps M r A →
          (ordinaryPFull M r s P' R A α).coeff e = P'.coeff e) ∧
        (∀ e, e ∉ waveExps M r B → (ordinaryGFull M r G' B β).coeff e = G'.coeff e) ∧
        (∀ j ∈ Finset.Icc 1 M, (ordinaryPFull M r s P' R A α).coeff (s + j * r) = R j) ∧
        (∀ p ∈ A, (ordinaryPFull M r s P' R A α).coeff (waveExp M r p) = α p) ∧
        (∀ p ∈ B, (ordinaryGFull M r G' B β).coeff (waveExp M r p) = β p)) ∧
    (∀ {k M r s : ℕ} {A B : Finset (ℕ × ℕ)} (G₀ H : PowerSeries K) (x c : Fin k → ℕ),
      IsUnit (fixedMatrix H x c).det →
      ∀ {P₁ G₁ P₂ G₂ : K[X]}, ChartSupport M r s A B P₁ G₁ → ChartSupport M r s A B P₂ G₂ →
      ∀ (R₁ R₂ : ℕ → K) (α₁ α₂ β₁ β₂ : ℕ × ℕ → K) (g₁ g₂ : Fin k → K),
        (ordinaryGFull M r G₁ B β₁ : PowerSeries K) = denomWith G₀ c g₁ →
        (ordinaryGFull M r G₂ B β₂ : PowerSeries K) = denomWith G₀ c g₂ →
        (ordinaryGFull M r G₁ B β₁ : PowerSeries K) * H = ordinaryPFull M r s P₁ R₁ A α₁ →
        (ordinaryGFull M r G₂ B β₂ : PowerSeries K) * H = ordinaryPFull M r s P₂ R₂ A α₂ →
        (∀ a, (ordinaryPFull M r s P₁ R₁ A α₁).coeff (x a) = 0) →
        (∀ a, (ordinaryPFull M r s P₂ R₂ A α₂).coeff (x a) = 0) →
        (∀ e, e ∉ retExps M r s → e ∉ waveExps M r A → P₁.coeff e = P₂.coeff e) ∧
        (∀ e, e ∉ waveExps M r B → G₁.coeff e = G₂.coeff e) ∧
        (∀ j ∈ Finset.Icc 1 M, R₁ j = R₂ j) ∧ (∀ p ∈ A, α₁ p = α₂ p) ∧
        (∀ p ∈ B, β₁ p = β₂ p)) ∧
    -- mixed
    (∀ {M r s : ℕ} {A B : Finset (ℕ × ℕ)} {P' G' : K[X]}, MixedChartSupport M r s A B P' G' →
      ∀ (R : ℕ → K) (α β : ℕ × ℕ → K),
        (∀ e, e ∉ waveExps M r A → (mixedPFull M r P' A α).coeff e = P'.coeff e) ∧
        (∀ e, e ∉ retExps M r s → e ∉ waveExps M r B →
          (mixedGFull M r s G' R B β).coeff e = G'.coeff e) ∧
        (∀ j ∈ Finset.Icc 1 M, (mixedGFull M r s G' R B β).coeff (s + j * r) = -R j) ∧
        (∀ p ∈ A, (mixedPFull M r P' A α).coeff (waveExp M r p) = α p) ∧
        (∀ p ∈ B, (mixedGFull M r s G' R B β).coeff (waveExp M r p) = β p)) ∧
    (∀ {k M r s : ℕ} {A B : Finset (ℕ × ℕ)} (G₀ H : PowerSeries K) (x c : Fin k → ℕ),
      IsUnit (fixedMatrix H x c).det →
      ∀ {P₁ G₁ P₂ G₂ : K[X]}, MixedChartSupport M r s A B P₁ G₁ →
      MixedChartSupport M r s A B P₂ G₂ →
      ∀ (R₁ R₂ : ℕ → K) (α₁ α₂ β₁ β₂ : ℕ × ℕ → K) (g₁ g₂ : Fin k → K),
        (mixedGFull M r s G₁ R₁ B β₁ : PowerSeries K) = denomWith G₀ c g₁ →
        (mixedGFull M r s G₂ R₂ B β₂ : PowerSeries K) = denomWith G₀ c g₂ →
        (mixedGFull M r s G₁ R₁ B β₁ : PowerSeries K) * H = mixedPFull M r P₁ A α₁ →
        (mixedGFull M r s G₂ R₂ B β₂ : PowerSeries K) * H = mixedPFull M r P₂ A α₂ →
        (∀ a, (mixedPFull M r P₁ A α₁).coeff (x a) = 0) →
        (∀ a, (mixedPFull M r P₂ A α₂).coeff (x a) = 0) →
        (∀ e, e ∉ waveExps M r A → P₁.coeff e = P₂.coeff e) ∧
        (∀ e, e ∉ retExps M r s → e ∉ waveExps M r B → G₁.coeff e = G₂.coeff e) ∧
        (∀ j ∈ Finset.Icc 1 M, R₁ j = R₂ j) ∧ (∀ p ∈ A, α₁ p = α₂ p) ∧
        (∀ p ∈ B, β₁ p = β₂ p)) ∧
    -- empty
    (∀ {M r : ℕ} {A B : Finset (ℕ × ℕ)} {P G : K[X]}, ChartSupport M r 0 A B P G →
      ∀ (R : ℕ → K) (α β : ℕ × ℕ → K),
        (∀ e, e ∉ retExps M r 0 → e ∉ waveExps M r A →
          (emptyPFull M r P R A α).coeff e = P.coeff e) ∧
        (∀ e, e ∉ waveExps M r B → (emptyGFull M r G B β).coeff e = G.coeff e) ∧
        (∀ j ∈ Finset.Icc 1 M, (emptyPFull M r P R A α).coeff (j * r) = R j) ∧
        (∀ p ∈ A, (emptyPFull M r P R A α).coeff (waveExp M r p) = α p) ∧
        (∀ p ∈ B, (emptyGFull M r G B β).coeff (waveExp M r p) = β p))

theorem sourceChartLemma_proved : SourceChartLemma := by
  intro K _
  refine ⟨fun h R α β => ordinary_chart_recover h R α β, ?_, fun h R α β =>
    mixed_chart_recover h R α β, ?_, fun h R α β => empty_chart_recover h R α β⟩
  · intro k M r s A B G₀ H x c hdet P₁ G₁ P₂ G₂ h₁ h₂ R₁ R₂ α₁ α₂ β₁ β₂ g₁ g₂ hd₁ hd₂ hh₁
      hh₂ hr₁ hr₂
    exact ordinary_chart_injective G₀ H x c hdet h₁ h₂ R₁ R₂ α₁ α₂ β₁ β₂ g₁ g₂ hd₁ hd₂ hh₁ hh₂
      hr₁ hr₂
  · intro k M r s A B G₀ H x c hdet P₁ G₁ P₂ G₂ h₁ h₂ R₁ R₂ α₁ α₂ β₁ β₂ g₁ g₂ hd₁ hd₂ hh₁
      hh₂ hr₁ hr₂
    exact mixed_chart_injective G₀ H x c hdet h₁ h₂ R₁ R₂ α₁ α₂ β₁ β₂ g₁ g₂ hd₁ hd₂ hh₁ hh₂
      hr₁ hr₂

end SkewRibbonRecognition.Comparison
