-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdFlagsH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdFlagsH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdFlagsH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdWordsH
import SkewRibbonRecognition.Cofaces.ThetaOneFlagsG
import SkewRibbonRecognition.Cofaces.LandingThetaOrd

/-!
# The row and column flags and the first-order residual, ordinary or empty

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-flags`, `ph:first-response`:
the flags of `J` of a case-(a) finer with phases `HasPhases s t`, in the form consumed by
`ThetaOneFlagsG`, the equal numbers of private rows and columns, and the first-order residual of
`Θ_d` as the left coframe paired with the letters.

* `ordinary_flagsH`, `ordinary_private_countH`, `thetaOne_ordinary_detH`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Flags

variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hca : μ.case = .a) (hph : μ.HasPhases s t)
include hμ hca hph

/-- **The flags of `J`**: rows positive, `s` not a row, the rows from `r` on are `r + W`, every mark
row shifts into `X`, and the low columns other than `t` shift into `Y`. -/
theorem ordinary_flagsH :
    (∀ x ∈ betaX μ.E, 0 < x) ∧ s ∉ betaX μ.E ∧
      (∀ x ∈ betaX μ.E, (μ.period : ℤ) ≤ x → ∃ w ∈ ordMarkRows μ s, x = μ.period + w) ∧
      (∀ w ∈ ordMarkRows μ s, μ.period + w ∈ betaX μ.E) ∧
      (∀ y ∈ betaY μ.E, 0 ≤ y → y < μ.period → y ≤ μ.width → y ≠ t →
        μ.period + y ∈ betaY μ.E) := by
  rcases hph with ⟨hW, hs0, ht0⟩ | ⟨hW, hphi⟩
  · have hv0 : μ.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hW
    have hJ : IsConnectedSkew μ.E := hμ.1.1
    obtain ⟨hr, hsp⟩ := period_span hμ
    have hsp' : (span μ.E : ℤ) = μ.period + μ.width := hsp
    have hwz : (μ.width : ℤ) = 0 := by rw [hv0]; rfl
    have hXr : μ.period ∈ betaX μ.E := by
      have : (span μ.E : ℤ) = μ.period := by rw [hsp', hwz]; ring
      rw [← this, span_eq_xi_zero hJ]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    subst hs0 ht0
    have hmark : ∀ w, w ∈ ordMarkRows μ 0 ↔ w = 0 := fun w => by
      rw [mem_ordMarkRows]
      constructor
      · rintro (h | ⟨hx, hxv⟩)
        · exact h
        · have := betaX_pos hx; omega
      · intro h; exact Or.inl h
    refine ⟨fun x hx => betaX_pos hx, fun h => by have := betaX_pos h; omega, fun x hx hrx => ?_,
      fun w hw => ?_, fun y hy hy0 hyr hyv hyt => by omega⟩
    · have := ((mem_betaX_iff_Xw hJ x).1 hx).2.1
      exact ⟨0, (hmark 0).2 rfl, by omega⟩
    · rw [(hmark w).1 hw, add_zero]; exact hXr
  · obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hphi
    have hcol := ordinary_col_flag hμ hW hca hphi
    refine ⟨hXlow, hsX, fun x hx hrx => hXhigh x hx ?_, hWX, hcol⟩
    rcases eq_or_lt_of_le hrx with h | h
    · exact absurd (h ▸ hx) hXr
    · exact h

/-- The private rows and private columns of a case-(a) finer are equinumerous. -/
theorem ordinary_private_countH :
    ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card =
      ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
  have hJ : IsConnectedSkew μ.E := hμ.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, hXr, hcopy, hXs, hXN, hYr, hcopyY, hYt, hYv, hh1,
    hh2, -⟩ := ordWordsH hμ hca hph
  have hspan : ((span μ.E : ℕ) : ℤ) = μ.period + μ.width := hsp
  have hsub := hwd_sub μ.E (k₁ := μ.width) (k₂ := μ.period - 1) (by omega) (by omega)
  rw [hh1, hh2, sub_self, Finset.sum_sub_distrib] at hsub
  have hXb : ∀ i ∈ Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1),
      Xw μ.E i = if i ∈ betaX μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaX_iff_Xw hJ i
    rw [hspan] at hmem
    rcases Xw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]; exact (if_pos (hmem.2 ⟨by omega, by omega, h⟩)).symm
  have hYb : ∀ i ∈ Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1),
      Yw μ.E i = if i ∈ betaY μ.E then 1 else 0 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have hmem := mem_betaY_iff_Yw hJ i
    rw [hspan] at hmem
    rcases Yw_bit hJ (k := i) (by omega) (by rw [hspan]; omega) with h | h
    · rw [h]; exact (if_neg fun hh => by have := (hmem.1 hh).2.2; omega).symm
    · rw [h]; exact (if_pos (hmem.2 ⟨by omega, by omega, h⟩)).symm
  rw [Finset.sum_congr rfl hXb, Finset.sum_congr rfl hYb, Finset.sum_boole, Finset.sum_boole] at hsub
  have e1 : (Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1)).filter (· ∈ betaX μ.E) =
      (betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, by omega, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨by omega, by omega⟩, c⟩
  have e2 : (Finset.Icc ((μ.width : ℤ) + 1) (μ.period - 1)).filter (· ∈ betaY μ.E) =
      (betaY μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨c, by omega, by omega⟩
    · rintro ⟨c, a, b⟩; exact ⟨⟨by omega, by omega⟩, c⟩
  rw [e1, e2] at hsub
  exact_mod_cast (sub_eq_zero.mp hsub.symm).symm

end Flags

section Gen

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hca : μ.case = .a) (hph : μ.HasPhases s t)
include hμ hca hph hneg

/-- **The first-order residual of an ordinary finer is the left coframe paired with the letters**,
for `d > v`. -/
theorem thetaOne_ordinary_detH {k : ℕ} (B₀ C₀ : Fin k → ℤ) (hBi : Function.Injective B₀)
    (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (d : ℤ) (hd : (μ.width : ℤ) < d) :
    PowerSeries.coeff 1 (thetaSeries hk μ.period.toNat s B₀ C₀ d) =
      (∑ x ∈ betaX μ.E, cfK hk (cellProfile μ.E).2 x * hk (x - d)) /
        cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) := by
  classical
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, -⟩ := ordWordsH hμ hca hph
  obtain ⟨hXlow, hsX, hXhigh, hWX, hcol⟩ := ordinary_flagsH hμ hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hcard : Fintype.card {b : Fin k // (μ.width : ℤ) < B₀ b} =
      Fintype.card {c : Fin k // (μ.width : ℤ) < C₀ c} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun b : Fin k => (μ.width : ℤ) < B₀ b).card =
        ((betaX μ.E).filter fun x => (μ.width : ℤ) < x ∧ x < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hBi]
      congr 1; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b', hb', rfl⟩
        obtain ⟨hx, -, hr⟩ := (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
        exact ⟨hx, hb', hr⟩
      · rintro ⟨hx, hv, hr⟩
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 ((hB x).2 ⟨hx, by omega, hr⟩)
        exact ⟨b', hv, rfl⟩
    have h2 : (Finset.univ.filter fun c : Fin k => (μ.width : ℤ) < C₀ c).card =
        ((betaY μ.E).filter fun y => (μ.width : ℤ) < y ∧ y < μ.period).card := by
      rw [← Finset.card_image_of_injective _ hCi]
      congr 1; ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨hy, -, hr, -⟩ := (hC _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ c'))
        exact ⟨hy, hc', hr⟩
      · rintro ⟨hy, hv, hr⟩
        obtain ⟨c', -, rfl⟩ := Finset.mem_image.1
          ((hC y).2 ⟨hy, by omega, hr, by omega⟩)
        exact ⟨c', hv, rfl⟩
    rw [h1, h2]
    exact ordinary_private_countH hμ hca hph
  have hcf : ∀ y ∈ betaY μ.E, y ≠ 0 →
      ∑ x ∈ betaX μ.E, cfK hk (cellProfile μ.E).2 x * hk (x - y) = 0 := by
    intro y hy hy0
    obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hy
    have hk' : k' ≠ Fin.last _ := fun h => hy0 (by rw [h, Profile.zeta_last])
    obtain ⟨k'', rfl⟩ := Fin.exists_castSucc_eq.2 hk'
    exact cfK_relation_det hk _ hdetT k''
  have key := thetaOne_of_flagsG hk hneg μ.period.toNat s t μ.width (by omega) hsv
    (by omega) hs1 (betaX μ.E) (betaY μ.E) (ordMarkRows μ s) hXlow
    (by rw [hrz]; exact hXhigh) (by rw [hrz]; exact hWX)
    (fun w => mem_ordMarkRows) hsX B₀ C₀ hBi (by rw [hrz]; exact hB) (by rw [hrz]; exact hC)
    (by rw [hrz]; exact hcol) h0 hcard (cfK hk (cellProfile μ.E).2) hcf (by rw [hrz]; exact hcf0)
    d hd
  rw [hrz] at key
  exact key


end Gen

end SkewRibbonRecognition
