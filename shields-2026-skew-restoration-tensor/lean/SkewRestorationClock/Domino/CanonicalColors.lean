/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/CanonicalColors.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2DominoMinimumStatement
import SkewRestorationClock.Domino.CanonicalStrips
import SkewRestorationClock.Domino.DominoSetup
import SkewRestorationClock.Domino.TildeGeneric
import SkewRestorationClock.Operators.ChartVaries

/-!
# Color comparisons for the prescribed strips

The color of a comparison is determined by the profiles, not by a choice of strip witness.
This gives the converse of `lem:register` for the supplied strips and the one-row case of
`prop:domino-minimum`.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix

private theorem const_projection_eq_of_unit {p : ℕ} (hp : 0 < p)
    (S : AnyStrip LambdaField p jtSeries) :
    constM (cycProj S.L jtSeries S.û) =
      toep p S.U⁻¹ * constM S.L * toep p (jtSeries * S.U) := by
  let V : LambdaField⟦X⟧ := C S.a * S.û
  have hU (k : ℕ) (hk : k < 2 * p) : coeff k S.U = coeff k V := by
    rw [show coeff k V = S.a * coeff k S.û by exact coeff_C_mul _ _ _, S.U_eq hp k hk]
  have hv : constantCoeff V ≠ 0 := by
    rw [show V = C S.a * S.û from rfl, map_mul, constantCoeff_C]
    exact mul_ne_zero (S.a_ne hp) (S.û_const_ne hp)
  have hu : constantCoeff S.U ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hU 0 (by omega), coeff_zero_eq_constantCoeff_apply]
    exact hv
  have hi : toep p S.U⁻¹ = toep p V⁻¹ := toep_congr fun k hk =>
    Ribbon.coeff_inv_congr (m := p - 1) hu hv (fun j hj => hU j (by omega)) k (by omega)
  have hprod : toep p (jtSeries * S.U) = toep p (jtSeries * V) :=
    toep_congr fun k hk => coeff_mul_congr_lt (N := 2 * p) (fun _ _ => rfl) hU k (by omega)
  have hscale : V⁻¹ = C S.a⁻¹ * S.û⁻¹ := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hv).2
    rw [show V = C S.a * S.û from rfl]
    calc
      _ = (C S.a⁻¹ * C S.a) * (S.û⁻¹ * S.û) := by ac_rfl
      _ = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (S.a_ne hp), map_one,
          PowerSeries.inv_mul_cancel _ (S.û_const_ne hp), mul_one]
  unfold cycProj
  rw [constM_mul, constM_mul]
  change toep p S.û⁻¹ * constM S.L * toep p (jtSeries * S.û) = _
  rw [hi, hprod, hscale, show jtSeries * V = C S.a * (jtSeries * S.û) by dsimp [V]; ac_rfl,
    toep_mul (C S.a⁻¹) S.û⁻¹, toep_mul (C S.a) (jtSeries * S.û), toep_C, toep_C,
    Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (S.a_ne hp), one_smul]

/-- The prescribed read of a connected diagram, stated on its literal profile without requiring
that the diagram have two rows. -/
def CanonicalRead (F : Diagram) {p : ℕ} (S : AnyStrip LambdaField p jtSeries) : Prop :=
  S.U = unitU (Prof.span (cellProfile F).2) (Prof.properPaddedInverse (cellProfile F).2) jtSeries ∧
  IsPaddedInverse (phaseMat p jtSeries) S.L (neutralC (cellProfile F).2 p)
    (neutralI (cellProfile F).2 p) ∧
  (S.isInp = true ↔ YDrop F p) ∧ HeadData (Prof.span (cellProfile F).2 - 2 * p) S

/-- The actual strip construction supplies a canonical read even on a one-row diagram. -/
theorem exists_canonical_read {F : Diagram} (hF : IsConnectedSkew F) {p w : ℕ} (hp : 2 ≤ p)
    (hw : w < p) (hN : span F = 2 * p + w) (hV : (diagramVariesSet F p).card ≤ 2) :
    ∃ S : AnyStrip LambdaField p jtSeries, CanonicalRead F S := by
  obtain ⟨S, hU, hL, hkind, hdata⟩ := exists_strip_kind hF hp hw hN hV
  have hwidth : Prof.span (cellProfile F).2 - 2 * p = w := by
    rw [span_cellProfile hF, hN]
    omega
  exact ⟨S, hU, hL, hkind, hwidth.symm ▸ hdata⟩

/-- Equal profiles give an empty color for any supplied canonical reads. -/
theorem canonical_read_color_empty {F H : Diagram} {p : ℕ} (hp : 0 < p)
    {S T : AnyStrip LambdaField p jtSeries} (hS : CanonicalRead F S)
    (hT : CanonicalRead H T) (he : cellProfile H = cellProfile F)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] (ζ : K') : RedEmpty ζ S T := by
  unfold CanonicalRead at hT
  rw [he] at hT
  have hL := hS.2.1.unique hT.2.1
  have hU := hS.1.trans hT.1.symm
  have h : constM (cycProj S.L jtSeries S.û) = constM (cycProj T.L jtSeries T.û) := by
    rw [const_projection_eq_of_unit hp S, const_projection_eq_of_unit hp T, hL, hU]
  intro i j
  apply ordGe_one_of_const_zero _ _ i j
  intro a b
  rw [Matrix.sub_apply, map_sub, sub_eq_zero]
  exact congrFun (congrFun h a) b

private theorem canonicalRead_rotate {r p : ℕ} {F : Diagram} (hF : IsConnectedSkew F)
    {P : Profile (r + 1)} (hc : cellProfile F = ⟨r + 1, P⟩)
    {S : AnyStrip LambdaField p jtSeries} (h : CanonicalRead (rotate F) S) :
    S.U = unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries ∧
      HeadData (Prof.span P - 2 * p) S := by
  have hr := cellProfile_rotate hF
  rw [hc] at hr
  unfold CanonicalRead at h
  rw [hr] at h
  exact ⟨h.1.trans (unitU_rotate P), by simpa only [span_rotate_eq] using h.2.2.2⟩

/-- Relate the diagram-level reads to the multirow package used in the appendix. -/
theorem canonicalStrips_of_reads {r p : ℕ} {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) {PF PH : Profile (r + 1)}
    (hcF : cellProfile F = ⟨r + 1, PF⟩) (hcH : cellProfile H = ⟨r + 1, PH⟩)
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (h₁ : CanonicalRead F S₁) (h₂ : CanonicalRead (rotate F) S₂)
    (h₃ : CanonicalRead H S₃) (h₄ : CanonicalRead (rotate H) S₄) :
    CanonicalStrips F H PF PH S₁ S₂ S₃ S₄ := by
  have ⟨hU₂, hD₂⟩ := canonicalRead_rotate hF hcF h₂
  have ⟨hU₄, hD₄⟩ := canonicalRead_rotate hH hcH h₄
  have hU₁ := h₁.1
  have hU₃ := h₃.1
  have hD₁ := h₁.2.2.2
  have hD₃ := h₃.2.2.2
  rw [hcF] at hU₁ hD₁
  rw [hcH] at hU₃ hD₃
  exact ⟨⟨⟨hU₁, hU₂, hU₃, hU₄⟩, h₁.2.1, h₂.2.1, h₃.2.1, h₄.2.1⟩,
    h₁.2.2.1, h₂.2.2.1, h₃.2.2.1, h₄.2.2.1, hD₁, hD₂, hD₃, hD₄⟩

/-- The diagram-level form of `prop:domino-minimum`, for all supplied canonical reads. -/
def DominoMinimumOnCharts : Prop :=
  ∀ (p : ℕ) (χ χ' : Chart), ChartedPair p χ χ' → IsDominoOuter χ.D → IsDominoOuter χ'.D →
    χ.IsSourceMinimal χ.parent →
    ∀ S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries,
      CanonicalRead χ.parent S₁ → CanonicalRead (rotate χ.parent) S₂ →
      CanonicalRead χ'.parent S₃ → CanonicalRead (rotate χ'.parent) S₄ →
      ∀ (K' : Type) [Field K'] [Algebra LambdaField K'] (ζ : K'), IsPrimitiveRoot ζ p →
        (p : K') ≠ 0 → (2 : K') ≠ 0 → RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄

/-- The multirow domino result extends to all charts: a one-row Schur mate is a translate,
so its supplied forward strip has the same constant projection. -/
theorem dominoMinimumOnCharts_of_multirow (hmin : PropDominoMinimumStatement) :
    DominoMinimumOnCharts := by
  intro p χ χ' hpair hdom hdom' hminimum S₁ S₂ S₃ S₄ h₁ h₂ h₃ h₄ K' _ _ ζ hζ hpK h2
  have hF := hpair.1.1.isConnectedSkew_parent_of (show χ.IsChartOf χ.parent from
    ⟨0, SkewGluing.translate_zero.symm⟩)
  have hH := hpair.2.1.1.isConnectedSkew_parent_of (show χ'.IsChartOf χ'.parent from
    ⟨0, SkewGluing.translate_zero.symm⟩)
  rcases rows_cases hF hH hpair.2.2 with ⟨r, PF, PH, hPF, hPH, hS⟩ | ⟨v, hv⟩
  · exact hmin p r PF PH χ χ' ⟨hpair, hdom, hdom', hPF, hPH, hS⟩ hminimum
      S₁ S₂ S₃ S₄ (canonicalStrips_of_reads hF hH hPF hPH h₁ h₂ h₃ h₄) K' ζ hζ hpK h2
  · refine Or.inl (canonical_read_color_empty ?_ h₁ h₃ ?_ ζ)
    · exact Nat.pos_of_ne_zero fun hp => hpK (by simp [hp])
    · rw [hv, cellProfile_translate hF]

/-- Settled inners give an empty color for the supplied reads, not just for replacement strips. -/
theorem register_converse_of_canonical_reads {p : ℕ} {χ χ' : Chart}
    (hpair : ChartedPair p χ χ') (hdom : IsDominoOuter χ.D) (hset : InnerSettled χ χ')
    {S₁ S₃ S₄ : AnyStrip LambdaField p jtSeries} (h₁ : CanonicalRead χ.parent S₁)
    (h₃ : CanonicalRead χ'.parent S₃) (h₄ : CanonicalRead (rotate χ'.parent) S₄)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] (ζ : K') :
    RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄ := by
  have hch : χ.IsChartOf χ.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have hF := hpair.1.1.isConnectedSkew_parent_of hch
  have hH := hpair.2.1.1.isConnectedSkew_parent_of hch'
  obtain ⟨_, _, _, hp, _⟩ := hpair.1.span_data hch
  rcases cellProfile_of_innerSettled hpair.1 hpair.2.1 hch hch' hpair.2.2 hdom hset with hp' | hp'
  · exact Or.inl (canonical_read_color_empty (by omega) h₁ h₃ hp' ζ)
  · refine Or.inr (canonical_read_color_empty (by omega) h₁ h₄ ?_ ζ)
    rw [cellProfile_rotate hH, hp', ← cellProfile_rotate (isConnectedSkew_rotate hF),
      SkewGluing.rotate_rotate]

/-- The empty-color equivalence for a fixed quadruple of canonical reads. -/
theorem register_iff_of_canonical_reads {p : ℕ} {χ χ' : Chart}
    (hpair : ChartedPair p χ χ') (hdom : IsDominoOuter χ.D) (hdom' : IsDominoOuter χ'.D)
    {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (h₁ : CanonicalRead χ.parent S₁) (h₂ : CanonicalRead (rotate χ.parent) S₂)
    (h₃ : CanonicalRead χ'.parent S₃) (h₄ : CanonicalRead (rotate χ'.parent) S₄)
    {K' : Type*} [Field K'] [Algebra LambdaField K'] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hpK : (p : K') ≠ 0) : (RedEmpty ζ S₁ S₃ ∨ BlueEmpty ζ S₁ S₄) ↔ InnerSettled χ χ' := by
  refine ⟨fun h => ?_, fun h => register_converse_of_canonical_reads hpair hdom h h₁ h₃ h₄ ζ⟩
  obtain ⟨w, hp, hw, hNF, hNH, hwF, hwH⟩ := domino_numerics hpair.1 hpair.2.1 hpair.2.2 hdom hdom'
  have hch : χ.IsChartOf χ.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, SkewGluing.translate_zero.symm⟩
  have hF := hpair.1.1.isConnectedSkew_parent_of hch
  have hH := hpair.2.1.1.isConnectedSkew_parent_of hch'
  rcases rows_cases hF hH hpair.2.2 with ⟨r, PF, PH, hcF, hcH, hS⟩ | ⟨v, hv⟩
  · have hC := canonicalStrips_of_reads hF hH hcF hcH h₁ h₂ h₃ h₄
    have hV := Operators.varies_le_two_chart hpair.1
    have hV' := Operators.varies_le_two_chart hpair.2.1
    rcases h with h | h
    · exact lem_register_forward_of hF hH hp hw hNF hNH hV hV' hcF hcH hS hpair.1.1
        hpair.2.1.1 hch hch' hpair.1.2 hpair.2.1.2 hwF hwH S₁ S₂ S₃ S₄ hC.1.1 hζ hpK h
    · exact lem_register_forward_blue_of hF hH hp hw hNF hNH hV hV' hcF hcH hS
        hpair.1.1 hpair.2.1.1 hch hch' hpair.1.2 hpair.2.1.2 hwF hwH
        S₁ S₂ S₃ S₄ hC.1.1 hζ hpK h
  · exact innerSettled_of_translate hF hH hpair.1.1 hpair.2.1.1 hch hch'
      hpair.1.2 hpair.2.1.2 hwF hwH hp hw hNF hNH hv

end SkewRestorationClock.Domino
