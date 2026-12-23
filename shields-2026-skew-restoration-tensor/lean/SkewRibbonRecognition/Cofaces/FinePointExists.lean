-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FinePointExists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FinePointExists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FinePointExists.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.FinePointAlphabet
import SkewRibbonRecognition.Cofaces.FinePointCoframe
import SkewRibbonRecognition.Cofaces.RowRecordCofaceF
import SkewRibbonRecognition.Cofaces.BaseSpec
import SkewRibbonRecognition.Cofaces.MixedNormalization

/-!
# A fine point of the ordinary chart over `Frac Λ` reproducing the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the point
`finePoint` built from the coframe of `J` over the letters of `Λ`, with no returned coefficients
and no waves, has the denominator `G' = G_J / G_J(t)` and an alphabet agreeing with the letters of
`Λ` below the span of `J`.

* `fine_point_ordinary`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Exists

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

omit hc hW hph in
theorem cofaceGK_hΛ_eq {n : ℕ} (P : Profile n) (j : Fin n) :
    cofaceGK hΛ P j = cofaceG P j := by
  unfold cofaceGK cofaceG
  rw [jtK_hΛ_eq_jtF]
  rfl

/-- **The fine point of the ordinary chart.** -/
theorem fine_point_ordinary :
    ∃ c : LandingCoords L → FractionRing Lambda,
      (∀ g : OutsideG L.μ.E L.μ.width, c (landingGC L g) =
        gfullK hΛ (cellProfile L.μ.E).2 g.val / gfullK hΛ (cellProfile L.μ.E).2 t) ∧
      gfullK hΛ (cellProfile L.μ.E).2 t ≠ 0 ∧
      (∀ m : ℕ, c (.inr (.inr (.inr m))) = 0) ∧
      (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0 ∧
      ∀ n : ℤ, 0 ≤ n → n < span L.μ.E → pointAlphabet c s.toNat t.toNat n = hΛ n := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -, -, -, -, -, -, hYt, -⟩ := ordWords hl hW hc hph
  set P := (cellProfile L.μ.E).2 with hP
  have hdet : (jtK hΛ (properRows P) (properCols P)).det ≠ 0 := by
    rw [jtK_hΛ_eq_jtF]
    exact det_jtF_ne_zero (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => P.zeta_le_xi_succ i)
  have hYmem : ∀ y, y ∈ betaY L.μ.E ↔ ∃ i, P.zeta i = y := fun y => Endpoints.mem_betaY_iff
  have hXmem : ∀ x, x ∈ betaX L.μ.E ↔ ∃ i, P.xi i = x := fun x => Endpoints.mem_betaX_iff
  have htY : t ∈ betaY L.μ.E := (mem_betaY_iff_Yw hJ t).mpr ⟨ht0, by omega, hYt⟩
  have hgt : gfullK hΛ P t ≠ 0 := by
    by_cases ht : t = 0
    · rw [ht, gfullK_zero]; exact one_ne_zero
    · obtain ⟨i, hi⟩ := (hYmem t).mp htY
      have hne : i ≠ Fin.last _ := fun h => ht (by rw [← hi, h, Profile.zeta_last])
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hne
      rw [← hi, gfullK_castSucc, cofaceGK_hΛ_eq]
      exact cofaceG_ne_zero P j
  set Gp : ℤ → FractionRing Lambda := fun y => gfullK hΛ P y / gfullK hΛ P t with hGp
  have hGt : Gp t = 1 := div_self hgt
  have hGs : ∀ y, y ∉ betaY L.μ.E → Gp y = 0 := fun y hy => by
    simp only [hGp]
    rw [gfullK_eq_zero hΛ P y (fun i hi => hy ((hYmem y).mpr ⟨i, hi⟩)), zero_div]
  have hY0 : ∀ y ∈ betaY L.μ.E, 0 ≤ y := fun y hy => ((mem_betaY_iff_Yw hJ y).mp hy).1
  have h0 : Gp 0 ≠ 0 := by
    simp only [hGp, gfullK_zero]; exact div_ne_zero one_ne_zero hgt
  have hrows : ∀ x ∈ betaX L.μ.E, x < span L.μ.E →
      ∑ y ∈ betaY L.μ.E, Gp y * hΛ (x - y) = 0 := by
    intro x hx hxs
    obtain ⟨i, rfl⟩ := (hXmem x).mp hx
    have hi : i ≠ 0 := by
      rintro rfl
      rw [span_eq_xi_zero hJ] at hxs
      exact lt_irrefl _ hxs
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
    have hY : betaY L.μ.E = Finset.univ.image P.zeta := by
      ext y; rw [hYmem]; simp
    rw [hY]
    have := gfullK_row hΛ P hdet k
    simp only [hGp]
    calc ∑ y ∈ Finset.univ.image P.zeta, gfullK hΛ P y / gfullK hΛ P t * hΛ (P.xi k.succ - y)
        = (∑ y ∈ Finset.univ.image P.zeta, gfullK hΛ P y * hΛ (P.xi k.succ - y)) /
            gfullK hΛ P t := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = 0 := by rw [this, zero_div]
  have hneg : ∀ m < 0, hΛ m = 0 := fun m hm => by simp [hΛ, hh_of_neg hm]
  refine ⟨finePoint L hΛ Gp, fun g => rfl, hgt, fun m => rfl, ?_, ?_⟩
  · rw [coeff_chartBaseG_finePoint hc hW hph hΛ Gp hGt hGs]; simpa using h0
  · intro n hn0 hn
    exact pointAlphabet_finePoint hc hW hph hΛ Gp hneg hGt hGs hY0 (by simpa using h0) hrows n hn0 hn

end Exists

end SkewRibbonRecognition
