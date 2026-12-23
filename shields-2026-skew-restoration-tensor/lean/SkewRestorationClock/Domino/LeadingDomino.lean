/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/LeadingDomino.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Domino.LeadingColors

/-!
# The leading levels of two Schur-equal domino charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The two leading levels»): "Suppose both colors occur.  Write `h, b` for the greatest
upper reaches of `Z, B_0` ... their supports in frequency differences are nonempty disjoint unions
of order packets not containing zero.  Every sum of a red and a blue frequency is colored."

`leadBase_domino`: the transformed differences `D = P₁ - P₃`, `B = P₁ - P₄` of the four strips of
`lem_skew_domino` satisfy `LeadBase` over every field `K'` of characteristic zero with a primitive
`p`-th root of unity.  `colorData_domino`: if both colors occur, `ColorData p` is derived with
`red`, `blue` the supports of the greatest levels of `D`, `B`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

universe u

theorem lam_coeff_zero_ne {K L : Type*} [Field K] [Field L] [Algebra K L] {ζ : L}
    (hζ : ζ ≠ 0) (w : ℕ) {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (i : ℕ) :
    (lam L ζ w W i).coeff 0 ≠ 0 := by
  unfold lam
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, coeff_evalAt]
  simp only [lt_self_iff_false, ite_false, Int.natAbs_zero, mul_zero, pow_zero, one_mul]
  refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ hζ)) ?_
  rw [coeff_zero_eq_constantCoeff_apply]
  exact (map_ne_zero (algebraMap K L)).mpr hW

/-- **The greatest reach exists** when some level is nonzero. -/
theorem exists_greatest_reach {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ}
    (D : Fin p → Fin p → K⟦X⟧) (h : ∃ a < p, levelPoly (constMat D) p a ≠ 0) :
    ∃ r < p, levelPoly (constMat D) p r ≠ 0 ∧
      ∀ a, r < a → a < p → levelPoly (constMat D) p a = 0 := by
  classical
  let S := (Finset.range p).filter fun a => levelPoly (constMat D) p a ≠ 0
  obtain ⟨a, ha, hne⟩ := h
  have hS : S.Nonempty := ⟨a, by simp [S, ha, hne]⟩
  refine ⟨S.max' hS, ?_, ?_, ?_⟩
  · have := S.max'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at this
    exact this.1
  · have := S.max'_mem hS
    simp only [S, Finset.mem_filter] at this
    exact this.2
  · intro c hc hcp
    by_contra hne'
    have : c ∈ S := by simp [S, hcp, hne']
    exact absurd (S.le_max' c this) (by omega)

theorem leadBase_domino {r p w : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        LeadBase ζ (fun a b => (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b)
          (fun a b => (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b)
          (fun i : Fin p => lam K' ζ w (jtSeries * (S₁.û * S₂.û)) i) := by
  obtain ⟨S₁, S₂, S₃, S₄, hall⟩ := lem_skew_domino hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h2 => ?_⟩
  obtain ⟨hsk, hdiag, hcol, hdisj⟩ := hall K' ζ hζ hpK
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hHc : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hW1 : constantCoeff (jtSeries * (S₁.û * S₂.û)) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero hHc (mul_ne_zero (S₁.û_const_ne (by omega)) (S₂.û_const_ne (by omega)))
  exact
    { lam_ord := fun i => ordGe_lam ζ w _ i
      lam_ne := fun i => lam_coeff_zero_ne hζ0 w hW1 i
      skewD := fun i j => (hsk i j).1
      skewB := fun i j => (hsk i j).2
      diagD := fun j => (hdiag h2 j).1
      diagB := fun j => (hdiag h2 j).2
      disj := hdisj h2
      col := hcol }

/-- **The color data of the two leading levels, derived for two Schur-equal domino charts.**  If
both colors occur (some level of `D` and some level of `B` is nonzero), then with `h`, `b` the
greatest reaches, `ColorData p` holds with `red`, `blue` the supports of the levels `h`, `b`. -/
theorem colorData_domino {r p w : ℕ} [NeZero p] {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hp : 2 ≤ p) (hw : w < p)
    (hNF : span F = 2 * p + w) (hNH : span H = 2 * p + w)
    (hVF : (diagramVariesSet F p).card ≤ 2) (hVH : (diagramVariesSet H p).card ≤ 2)
    {PF PH : Profile (r + 1)} (hcF : cellProfile F = ⟨r + 1, PF⟩)
    (hcH : cellProfile H = ⟨r + 1, PH⟩) (hS : PF.schur = PH.schur) :
    ∃ S₁ _S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      ∀ (K' : Type u) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 →
        (∃ a < p, levelPoly (constMat (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b)) p a ≠ 0) →
        (∃ a < p, levelPoly (constMat (fun a b =>
          (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b)) p a ≠ 0) →
        ∃ (cd : ColorData p) (h b : ℕ), h < p ∧ b < p ∧
          (∀ a, h < a → a < p → levelPoly (constMat (fun a b =>
            (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b)) p a = 0) ∧
          (∀ a, b < a → a < p → levelPoly (constMat (fun a b =>
            (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b)) p a = 0) ∧
          cd.red = levelSupport ζ (constMat (fun a b =>
            (cycProj S₁.L jtSeries S₁.û - cycProj S₃.L jtSeries S₃.û) a b)) p h ∧
          cd.blue = levelSupport ζ (constMat (fun a b =>
            (cycProj S₁.L jtSeries S₁.û - cycProj S₄.L jtSeries S₄.û) a b)) p b := by
  obtain ⟨S₁, S₂, S₃, S₄, hbase⟩ := leadBase_domino hF hH hp hw hNF hNH hVF hVH hcF hcH hS
  refine ⟨S₁, S₂, S₃, S₄, fun K' _ _ ζ hζ hpK h2 hD hB => ?_⟩
  obtain ⟨h, hh, -, hDr⟩ := exists_greatest_reach (L := K') _ hD
  obtain ⟨b, hb, hBne, hBr⟩ := exists_greatest_reach (L := K') _ hB
  have hbase' := hbase K' ζ hζ hpK h2
  have hLH := LeadHyp.mk hbase' hDr hBr
  exact ⟨colorDataOfLeadHyp (σ := ℕ+) hζ hpK hLH hh hb hBne, h, b, hh, hb, hDr, hBr, rfl, rfl⟩

end SkewRestorationClock.Domino
