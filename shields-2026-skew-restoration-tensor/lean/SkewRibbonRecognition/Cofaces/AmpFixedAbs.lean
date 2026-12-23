-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AmpFixedAbs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AmpFixedAbs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AmpFixedAbs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FixedSystemOrd
import SkewRibbonRecognition.Cofaces.LandingSupportGen

/-!
# An abstract fixed-word solution over an arbitrary field of letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart`: the fixed-word solve of
`fixed_solution_ord`, stated for an arbitrary row set `Rw` and a family of column sets `Cf n`
(the unknown columns when the denominator is normalized at `n`) satisfying the interlacing counts.
It is used for the extended system of the amplified chart, whose rows and columns reach degree
`2r + v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison
open scoped Matrix

section Ord

variable {K : Type*} [Field K] (hk : ℤ → K)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
include hdetK

theorem fixed_solution_abs (Rw : Finset ℤ) (Cf : ℤ → Finset ℤ) (Y : Finset ℤ)
    (hcnt : ∀ n ∈ Y, (Cf n).card = Rw.card ∧ ∀ θ, cnt (Cf n) θ ≤ cnt Rw θ)
    (h0Y : (0 : ℤ) ∈ Y)
    (hnC0 : ∀ n ∈ Y, n ≠ 0 → n ∈ Cf 0)
    (hcolsE : ∀ n ∈ Y, n ≠ 0 → (Cf 0).erase n = (Cf n).erase 0)
    (hnC : ∀ n ∈ Y, n ∉ Cf n) {n : ℤ} (hn : n ∈ Y) :
    ∃ g : ℤ → K, (∀ y, y ∉ Cf n → g y = 0) ∧
      (∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Cf n, g y * hk (x - y) = 0) ∧
      (n ≠ 0 → g 0 ≠ 0) := by
  classical
  obtain ⟨hcard, hcount⟩ := hcnt n hn
  set ξ := decEnum Rw rfl with hξdef
  set ζ := decEnum (Cf n) hcard
  have hξ : StrictAnti ξ := decEnum_strictAnti Rw rfl
  have hζ : StrictAnti ζ := decEnum_strictAnti (Cf n) hcard
  have hle : ∀ i, ζ i ≤ ξ i := decEnum_le_of_count rfl hcard hcount
  have hdet := hdetK hξ hζ hle
  have hR : ∀ y, y ∈ Rw ↔ ∃ i, ξ i = y := fun y =>
    ⟨fun h => exists_decEnum _ rfl h, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩
  have hζmem : ∀ j, ζ j ∈ Cf n := fun j => decEnum_mem _ hcard j
  have hsumζ : ∀ (F : ℤ → K), ∑ j, F (ζ j) = ∑ y ∈ Cf n, F y :=
    fun F => sum_decEnum _ hcard F
  clear_value ξ ζ
  set b : Fin _ → K := fun i => hk (ξ i - n)
  set w := -((jtK hk ξ ζ)⁻¹ *ᵥ b) with hwdef
  have hsolve : jtK hk ξ ζ *ᵥ w = -b := by
    rw [hwdef, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  obtain ⟨g, hgζ, hg0⟩ : ∃ g : ℤ → K, (∀ j, g (ζ j) = w j) ∧
      ∀ y, y ∉ Cf n → g y = 0 := by
    refine ⟨fun y => if h : ∃ j, ζ j = y then w h.choose else 0, fun j => ?_, fun y hy => ?_⟩
    · have hex : ∃ j', ζ j' = ζ j := ⟨j, rfl⟩
      simp only [dite_eq_left hex]
      rw [hζ.injective hex.choose_spec]
    · exact dite_eq_right fun ⟨j, hj⟩ => hy (hj ▸ hζmem j)
  have hrow : ∀ x ∈ Rw, hk (x - n) + ∑ y ∈ Cf n, g y * hk (x - y) = 0 := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hR x).mp hx
    rw [← hsumζ (fun y => g y * hk (ξ i - y))]
    have e := congrFun hsolve i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.neg_apply, b] at e
    simp only [hgζ]
    change hk (ξ i - n) + ∑ j, w j * hk (ξ i - ζ j) = 0
    rw [show ∑ j, w j * hk (ξ i - ζ j) =
        ∑ j, hk (ξ i - ζ j) * w j from
      Finset.sum_congr rfl fun j _ => mul_comm _ _]
    linear_combination e
  refine ⟨g, hg0, hrow, fun hn0 hgz => ?_⟩
  -- the system normalized at `0`
  obtain ⟨hcard0, hcount0⟩ := hcnt 0 h0Y
  have hle0 : ∀ i, decEnum (Cf 0) hcard0 i ≤ ξ i := by
    rw [hξdef]; exact decEnum_le_of_count rfl hcard0 hcount0
  set ζ0 := decEnum (Cf 0) hcard0
  have hζ0 : StrictAnti ζ0 := decEnum_strictAnti _ hcard0
  have hdet0 := hdetK hξ hζ0 hle0
  have hsum0 : ∀ (F : ℤ → K), ∑ j, F (ζ0 j) = ∑ y ∈ Cf 0, F y :=
    fun F => sum_decEnum _ hcard0 F
  have hnC0' : n ∈ Cf 0 := hnC0 n hn hn0
  obtain ⟨j₀, hj₀⟩ : ∃ j, ζ0 j = n := exists_decEnum _ hcard0 hnC0'
  clear_value ζ0
  have hcols := hcolsE n hn hn0
  have hnCn := hnC n hn
  obtain ⟨W, hWn, hWo⟩ : ∃ W : ℤ → K, W n = 1 ∧ ∀ y, y ≠ n → W y = g y :=
    ⟨fun y => if y = n then 1 else g y, by simp, fun y hy => by simp [hy]⟩
  have hnull : jtK hk ξ ζ0 *ᵥ (fun j => W (ζ0 j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, jtK,
      Matrix.of_apply, Pi.zero_apply]
    change ∑ j, hk (ξ i - ζ0 j) * W (ζ0 j) = 0
    rw [hsum0 (fun y => hk (ξ i - y) * W y),
      ← Finset.add_sum_erase _ _ hnC0', hcols]
    have hrw := hrow (ξ i) ((hR _).mpr ⟨i, rfl⟩)
    have h0C : (0 : ℤ) ∈ Cf n ∨ (0 : ℤ) ∉ Cf n := em _
    have hsum : ∑ y ∈ Cf n, g y * hk (ξ i - y) =
        ∑ y ∈ (Cf n).erase 0, g y * hk (ξ i - y) := by
      rcases h0C with h0 | h0
      · rw [← Finset.add_sum_erase _ _ h0, hgz, zero_mul, zero_add]
      · rw [Finset.erase_eq_of_notMem h0]
    rw [hsum] at hrw
    have hW : ∀ y ∈ (Cf n).erase 0,
        hk (ξ i - y) * W y = g y * hk (ξ i - y) :=
      fun y hy => by
        have hyn : y ≠ n := fun h => by subst h; exact hnCn (Finset.mem_of_mem_erase hy)
        rw [hWo y hyn]; ring
    rw [Finset.sum_congr rfl hW, hWn, mul_one]
    exact hrw
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet0 hnull
  have h1 : W (ζ0 j₀) = 0 := congrFun hz j₀
  rw [hj₀, hWn] at h1
  exact one_ne_zero h1

end Ord

end SkewRibbonRecognition
