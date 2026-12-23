-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepAlphabet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepAlphabet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepAlphabet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepLeftCoframe
import SkewRibbonRecognition.Cofaces.ToepBorderLeft
import SkewRibbonRecognition.Cofaces.ToepLanding

/-!
# The Toeplitz left coframe for an alphabet that agrees with the letters through `2r + v`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the left record of
the fixed block of an alphabet `h` that agrees with `letterOf fracLetters` through the span
`2r + v` of `Z` solves the same Toeplitz system, since the system reads only the letters
`x - y ≤ 2r + v`.  The coframe statements therefore hold with the coefficients of
`rowRecordAt h`.

* `toepEllH`: the coefficients of the row record of `h`.
* `toep_system_h`: the Toeplitz system, in the letters of `Z`.
* `toep_left_coframe_h`, `toep_borderLeft_private_h`: the coframe and `borderLeft` statements.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCofactorIndependence
  SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix

variable {μ : MarkedInner} {s t : ℤ}

/-- The coefficients `ℓ b m = [u^m]` of the row record of the fixed block of the alphabet `h`. -/
noncomputable def toepEllH (h : ℤ → FractionRing Lambda) (μ : MarkedInner) (s : ℤ) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ) (b : ℤ) (m : ℕ) : FractionRing Lambda :=
  PowerSeries.coeff m (rowRecordAt h μ.period.toNat s B₀ C₀ b)

theorem kerTriv_congr {F : Type*} [Field F] {h h' : ℤ → F} {Bs Cs : Finset ℤ}
    (hh : ∀ b ∈ Bs, ∀ c ∈ Cs, h (b - c) = h' (b - c)) (hk : KerTriv h' Bs Cs) :
    KerTriv h Bs Cs := by
  intro y hy
  refine hk y fun c hc => ?_
  rw [← hy c hc]
  exact Finset.sum_congr rfl fun b hb => by rw [hh b hb c hc]

section Main

variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem toeplitzRows_le (x : ℤ) (hx : x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ)) :
    x ≤ 2 * μ.period + μ.width := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  simp only [toeplitzRows, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · rcases h with h | h
    · rw [mem_ordBp] at h; omega
    · rw [mem_ordBm] at h; omega
  · rcases hb with h | h
    · rw [mem_ordBp] at h; omega
    · rw [mem_ordBm] at h; omega
  · rw [mem_ordBp] at hb; omega

theorem toeplitzCols_nonneg (y : ℤ)
    (hy : y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t)) : 0 ≤ y := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  simp only [toeplitzCols, Finset.mem_union, Finset.mem_image] at hy
  rcases hy with (h | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · rcases h with h | h
    · rw [mem_ordCp] at h; omega
    · rw [mem_ordCm] at h; omega
  · rcases hb with h | h
    · rw [mem_ordCp] at h; omega
    · rw [mem_ordCm] at h; omega
  · rw [mem_ordCp] at hb; omega

/-- **The Toeplitz system for an alphabet agreeing with the letters through `2r + v`**, stated in
the letters of `Z`. -/
theorem toep_system_h (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m ≤ 2 * μ.period + μ.width → h m = letterOf Endpoints.fracLetters m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ) :
    ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW (toepEllH h μ s B₀ C₀) μ.period x * letterOf Endpoints.fracLetters (x - y) =
          -letterOf Endpoints.fracLetters (2 * μ.period + s - y) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWords hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hneg : ∀ k, k < 0 → h k = 0 := fun k hk => by
    rw [hag k (by omega)]; exact letterOf_of_neg _ hk
  have hCs : ∀ c, c ∈ ordCp μ t ∪ ordCm μ ↔ ∃ j, C₀ j = c := fun c => by
    rw [← hCr]; simp
  have hbd : ∀ b ∈ ordBp μ ∪ ordBm μ, ∀ c ∈ ordCp μ t ∪ ordCm μ,
      h (b - c) = letterOf Endpoints.fracLetters (b - c) := fun b hb c hc => by
    apply hag
    rcases Finset.mem_union.mp hb with h1 | h1
    · rw [mem_ordBp] at h1
      rcases Finset.mem_union.mp hc with h2 | h2
      · rw [mem_ordCp] at h2; omega
      · rw [mem_ordCm] at h2; omega
    · rw [mem_ordBm] at h1
      rcases Finset.mem_union.mp hc with h2 | h2
      · rw [mem_ordCp] at h2; omega
      · rw [mem_ordCm] at h2; omega
  have hker : KerTriv h (Finset.univ.image B₀) (ordCp μ t ∪ ordCm μ) := by
    rw [hBr]
    exact kerTriv_congr hbd (ordKerTriv hμ hW hca hph)
  have hdet := det_valueMatrix_ne_zero h B₀ C₀ hB _ hCs hker
  have hu := isUnit_det_fixedBlock h μ.period.toNat B₀ C₀ hdet
  have key : ∀ y ∈ toeplitzCols μ.period (ordCp μ t ∪ ordCm μ) (ordCp μ t),
      ∑ x ∈ toeplitzRows μ.period (ordBp μ) (ordBp μ ∪ ordBm μ),
        toeplitzW (toepEllH h μ s B₀ C₀) μ.period x * h (x - y) =
          -h (2 * μ.period + s - y) := by
    refine toeplitz_left_solve h hneg μ.period s (ordBp μ) (ordBp μ ∪ ordBm μ)
      (ordCp μ t ∪ ordCm μ) (ordCp μ t) ?_ ?_ Finset.subset_union_left Finset.subset_union_left
      (toepEllH h μ s B₀ C₀) ?_ ?_
    · intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · rw [mem_ordBp] at h; omega
      · rw [mem_ordBm] at h; omega
    · intro c hc
      rcases Finset.mem_union.mp hc with h | h
      · rw [mem_ordCp] at h; omega
      · rw [mem_ordCm] at h; omega
    · intro n hn c hc
      obtain ⟨j, rfl⟩ := (hCs c).mp hc
      have := rowRecordAt_coeff_equation h μ.period.toNat s B₀ C₀ hB hu n j
      rw [hBr] at this
      simpa only [toepEllH, hrz] using this
    · intro b hb hbp
      have hbm : b ∈ ordBm μ := by
        rcases Finset.mem_union.mp hb with h | h
        · exact absurd h hbp
        · exact h
      refine rowRecordAt_coeff_zero_private h μ.period.toNat s B₀ C₀ hB hu (ordBp μ) (ordBm μ)
        (ordCm μ) hBr ?_ (fun c hc => (hCs c).mp (Finset.mem_union_right _ hc)) ?_ ?_
        (kerTriv_congr (fun b hb c hc => hbd b (Finset.mem_union_right _ hb) c
          (Finset.mem_union_right _ hc)) (ordKerTriv_m hμ hW hca hph)) b hbm
      · rw [Finset.disjoint_left]
        intro x hx hx'
        rw [mem_ordBp] at hx; rw [mem_ordBm] at hx'; omega
      · intro b' hb' c hc
        rw [mem_ordBp] at hb'; rw [mem_ordCm] at hc
        exact hneg _ (by omega)
      · intro c hc
        rw [mem_ordCm] at hc
        exact hneg _ (by omega)
  intro y hy
  have hy0 := toeplitzCols_nonneg hμ hW hca hph y hy
  have := key y hy
  rw [Finset.sum_congr rfl fun x hx => by
    rw [hag (x - y) (by have := toeplitzRows_le hμ hW hca hph x hx; omega)]] at this
  rw [hag (2 * μ.period + s - y) (by omega)] at this
  exact this

/-- **`toep_left_coframe` for an alphabet agreeing with the letters of `Z` through `2r + v`.** -/
theorem toep_left_coframe_h (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m ≤ 2 * μ.period + μ.width → h m = letterOf Endpoints.fracLetters m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ) :
    toepNormOf μ s (toepEllH h μ s B₀ C₀) ≠ 0 ∧
      toepNormOf μ s (toepEllH h μ s B₀ C₀) *
        mixedGt (SkewGluing.rotate (twoCopy μ)) (μ.widthZ - s) = 1 ∧
      ∀ b ∈ ordBm μ, mixedGt (SkewGluing.rotate (twoCopy μ)) (2 * μ.period + μ.width - b) =
        -toepEllH h μ s B₀ C₀ b 2 / toepNormOf μ s (toepEllH h μ s B₀ C₀) :=
  toep_left_coframe_gen hμ hW hca hph (toepEllH h μ s B₀ C₀)
    (toep_system_h hμ hW hca hph h hag B₀ C₀ hB hBr hCr)

/-- **`toep_borderLeft_private` for an alphabet agreeing with the letters of `Z`.** -/
theorem toep_borderLeft_private_h (h : ℤ → FractionRing Lambda)
    (hag : ∀ m, m ≤ 2 * μ.period + μ.width → h m = letterOf Endpoints.fracLetters m)
    {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hB : Function.Injective B₀)
    (hBr : Finset.univ.image B₀ = ordBp μ ∪ ordBm μ)
    (hCr : Finset.univ.image C₀ = ordCp μ t ∪ ordCm μ)
    (Dm : Matrix (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕
      (Fin (ordBp μ).card ⊕ Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card) (FractionRing Lambda))
    (hunit : IsUnit Dm.det)
    (hentry : ∀ x y, Dm x y = letterOf Endpoints.fracLetters
      (tcRow μ s (Sum.inl x) - tcCol μ t (Sum.inl y)))
    {b : ℤ} (hb : b ∈ ordBm μ)
    (x : (((Fin (ordBp μ).card ⊕ Fin (ordBm μ).card) ⊕ (Fin (ordBp μ).card ⊕
      Fin (ordBm μ).card)) ⊕ Fin (ordBp μ).card)) (hx : tcRow μ s (Sum.inl x) = b) :
    borderLeft Dm (valc Endpoints.fracLetters (tcRow μ s) (tcCol μ t)) (Sum.inl x) =
      -toepEllH h μ s B₀ C₀ b 2 :=
  toep_borderLeft_private_gen hμ hW hca hph (toepEllH h μ s B₀ C₀)
    (toep_system_h hμ hW hca hph h hag B₀ C₀ hB hBr hCr) Dm hunit hentry hb x hx

end Main

end SkewRibbonRecognition
