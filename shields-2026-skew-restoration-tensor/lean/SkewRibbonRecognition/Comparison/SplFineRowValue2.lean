-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineRowValue2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineRowValue2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineRowValue2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineRowValue

/-!
# The fine row value

`fineE_eq_zero`: if the outside gradient of `E_m = T_m + G'_{(m-τ)r+δ+t}` vanishes for
`m ≤ N + 1` and the weight `(m - τ) r + δ` is nonzero for `m ≤ N`, then `E_m = 0` for `m ≤ N`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSFRV2 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- Every partial of `E_m` other than the clock partial vanishes. -/
theorem partialField_fineE_of_ne_clock (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hm : FineMates L s t) (hr : 0 < L.μ.period.toNat) {β : ℤ} (hb0 : 0 ≤ β)
    (hbr : β < L.μ.period.toNat) (hbs : β ≠ s) (τ : ℕ) (N : ℕ)
    (hOut : ∀ m ≤ N + 1, ∀ j, partialField (inFine L j)
      (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) = 0)
    (m : ℕ) (hmN : m ≤ N) (c : FineCoords L) (hc : c ≠ clockCoord L s) :
    partialField c (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) = 0 := by
  have hrec : ∀ m' : ℕ, fineRec L t L.μ.period.toNat s B₀ C₀ β m' =
      coeffZ (m' : ℤ) (kindF true (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ) δ B₀ C₀
        (β + δ)) :=
    fun m' => rowRecord_eq_coeffZ (alphabet (fineH L t)) L.μ.period.toNat hr (s : ℤ) δ B₀ C₀
      hb0 hbr hbs m'
  have hidx : (((m + 1 : ℕ) : ℤ) - τ) * L.μ.period.toNat + δ + t
      = (((m : ℤ) - τ) * L.μ.period.toNat + δ + t) + L.μ.period.toNat := by push_cast; ring
  unfold fineE
  rw [map_add]
  rcases c with (p | g) | w | k₀ | k₀
  · have := hOut m (by omega) (.inl p)
    unfold fineE at this
    simpa [inFine] using this
  · have := hOut m (by omega) (.inr g)
    unfold fineE at this
    simpa [inFine] using this
  · rw [show fineRec L t L.μ.period.toNat s B₀ C₀ β m = _ from hrec m,
      partialField_kindF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]),
      partialField_fineGz_nonG _ (by simp [gSet])]
    simp
  · by_cases hk : k₀ ∈ lowPPositions L
    · have hks : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
      obtain ⟨p, hp⟩ := hm.lowP k₀ hk hks
      have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
        (partial_P_lowP hk) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)) n)
      have hP1 := serDer_partialField_fineH_P (t := t) (outPC p : FineCoords L) p.val.toNat
        (partial_P_outP p) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)) n)
      rw [hp] at hP1
      have hal := partialField_rowRecord_alias (s := s) hl hD (lowPC k₀ : FineCoords L)
        (outPC p) k₀ _ hP0 hP1 hr hb0 hbr hbs m
      have h1 := hOut (m + 1) (by omega) (.inl p)
      unfold fineE at h1
      rw [map_add, partialField_fineGz_nonG (inFine L (.inl p))
        (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p)), add_zero] at h1
      rw [partialField_fineGz_nonG _ (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk)),
        add_zero]
      unfold fineRec at h1 ⊢
      rw [← hal]
      exact h1
    · rw [show fineRec L t L.μ.period.toNat s B₀ C₀ β m = _ from hrec m,
        partialField_kindF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
          (by simp [gSet]),
        partialField_fineGz_nonG _ (by simp [gSet])]
      simp
  · by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ := hm.lowG k₀ hk
      have hP0 := serDer_partialField_fineH_G (t := t) (lowGC k₀ : FineCoords L) k₀
        (fun n => partial_P_of_not_mem _ (lowGC_not_mem_eulerSet k₀) n) (partial_G_lowG hk)
      have hP1 := serDer_partialField_fineH_G (t := t) (outGC g : FineCoords L) g.val.toNat
        (fun n => partial_P_of_not_mem _ (outGC_not_mem_eulerSet g) n) (partial_G_outG g)
      rw [hg] at hP1
      have hal := partialField_rowRecord_alias (s := s) hl hD (lowGC k₀ : FineCoords L)
        (outGC g) k₀ _ hP0 hP1 hr hb0 hbr hbs m
      have h1 := hOut (m + 1) (by omega) (.inr g)
      unfold fineE at h1
      rw [map_add, show inFine L (.inr g) = (outGC g : FineCoords L) from rfl,
        partialField_fineGz_outG, hidx] at h1
      rw [partialField_fineGz_lowG hk]
      unfold fineRec at h1 ⊢
      rw [← hal]
      have e : (((m : ℤ) - τ) * L.μ.period.toNat + δ + t + L.μ.period.toNat = (g.val.toNat : ℤ))
          ↔ (((m : ℤ) - τ) * L.μ.period.toNat + δ + t = (k₀ : ℤ)) := by
        have : (g.val.toNat : ℤ) = L.μ.period.toNat + k₀ := by exact_mod_cast hg
        omega
      by_cases hz : ((m : ℤ) - τ) * L.μ.period.toNat + δ + t = (k₀ : ℤ)
      · rw [if_pos (e.mpr hz)] at h1; rw [if_pos hz]; exact h1
      · rw [if_neg (fun h => hz (e.mp h))] at h1; rw [if_neg hz]; exact h1
    · rw [show fineRec L t L.μ.period.toNat s B₀ C₀ β m = _ from hrec m,
        partialField_kindF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
          (by simp [gSet]; exact fun h => hk h),
        partialField_fineGz_nonG _ (by simp [gSet]; exact fun h => hk h)]
      simp

/-- **The fine row value.** -/
theorem fineE_eq_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hm : FineMates L s t) (hs : s ∈ lowPPositions L) (hr : 0 < L.μ.period.toNat) {β : ℤ}
    (hb0 : 0 ≤ β) (hbr : β < L.μ.period.toNat) (hbs : β ≠ s) (τ : ℕ)
    (hβ : β = (s : ℤ) - δ + τ * L.μ.period.toNat) (N : ℕ)
    (hw : ∀ m ≤ N, ((m : ℤ) - τ) * L.μ.period.toNat + δ ≠ 0)
    (hOut : ∀ m ≤ N + 1, ∀ j, partialField (inFine L j)
      (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) = 0) :
    ∀ m ≤ N, fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m = 0 := by
  intro m hmN
  have hpar := partialField_fineE_of_ne_clock hl hD hm hr hb0 hbr hbs τ N hOut m hmN
  have hrec : fineRec L t L.μ.period.toNat s B₀ C₀ β m =
      coeffZ (m : ℤ) (kindF true (alphabet (fineH L t)) L.μ.period.toNat (s : ℤ) δ B₀ C₀
        (β + δ)) :=
    rowRecord_eq_coeffZ (alphabet (fineH L t)) L.μ.period.toNat hr (s : ℤ) δ B₀ C₀
      hb0 hbr hbs m
  have hEul : fineEuler L (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) = 0 := by
    unfold fineE
    rw [map_add, hrec, fineEuler_kindF_true hD, fineEuler_fineGz, add_zero]
  have hclk : partialField (clockCoord L s)
      (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) = 0 := by
    rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
    · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
    · intro c _ hc
      rw [hpar c hc, mul_zero]
    · intro hn
      exact absurd (clockCoord_mem_eulerSet hs) hn
  obtain ⟨q, hq⟩ := exists_rat_of_partialField_eq_zero
    (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m) fun c => by
    by_cases hc : c = clockCoord L s
    · rw [hc]; exact hclk
    · exact hpar c hc
  have hwt : fineWeight L t (fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m)
      = ((((m : ℤ) - τ) * L.μ.period.toNat + δ : ℤ) : CoordField (FineCoords L)) *
          fineE L t L.μ.period.toNat s δ B₀ C₀ β τ m := by
    unfold fineE
    rw [map_add, hrec, fineWeight_kindF hD, fineWeight_fineGz, ← hrec]
    have e1 : ((s : ℤ) - (β + δ - δ) + L.μ.period.toNat * (m : ℤ))
        = ((m : ℤ) - τ) * L.μ.period.toNat + δ := by rw [hβ]; ring
    have e2 : (((m : ℤ) - τ) * L.μ.period.toNat + δ + t - t) = ((m : ℤ) - τ) * L.μ.period.toNat + δ := by
      ring
    rw [e1, e2]
    ring
  rw [hq, fineWeight_rat] at hwt
  have hne : ((((m : ℤ) - τ) * L.μ.period.toNat + δ : ℤ) : CoordField (FineCoords L)) ≠ 0 := by
    have := charZero_coordField (FineCoords L)
    exact_mod_cast hw m hmN
  rw [hq]
  exact (mul_eq_zero.mp hwt.symm).resolve_left hne

end SkewRibbonRecognition.Comparison
