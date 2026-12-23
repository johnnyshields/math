/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.SpanHeadFinal
import SkewRestorationClock.Operators.SpanHeadResidue

/-!
# The residue of the spanning mate head on a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:neighbors`).

`span_head_residue_final` has the hypotheses of `lem_span_head_final` and concludes the expansion of the
principal `𝒦`-block of the spanning head, `φ + T⁻¹ [i = 0 ∧ j = w]`; with `span_head_last_col` the last
column of the head of the projection is `T⁻¹ e_0` plus a regular term.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The residue of the spanning mate head on a chart**, one occurrence: the principal `𝒦`-block
of the head at the window `[t p, t p + w]` has expansion `φ + T⁻¹ [i = 0 ∧ j = w]`.  The hypotheses
are those of `lem_span_head_final`. -/
theorem span_head_residue_final {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {n : ℕ} (P : Profile n) (hspanP : Prof.span P = χ.ω.width) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
    (hw : t * p + (Prof.span P + 1) ≤ Prof.span PF + 1)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (γ : PowerSeries KK)
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    -- the other reading of the mate is regular at the pole; the source sum has residue `e ⊗ e_w`
    (hnon : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
          winEmb (t * p) (Prof.span P) hw j ∈ CH'))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1))
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
      kOp (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1)) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))
    : ∀ i j : Fin (Prof.span P + 1), ∃ φ : PowerSeries KK,
      ι (kOp (blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (Prof.span P + 1))
          (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries)
          (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) i j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0))
:= by
  have hwpos : 0 < Prof.span P := Prof.span_pos' P
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS ht
  obtain ⟨_, -, ⟨c0, c0', c0a, c0a'⟩⟩ :=
    chart_head_cuts hchart hF' hD PF PH v hFeq hS (show 0 < span χ.D by omega)
  have e : t * p + χ.ω.width + 1 = t * p + (Prof.span P + 1) := by omega
  have e0 : 0 * p + χ.ω.width + 1 = Prof.span P + 1 := by omega
  rw [e] at cF' cFa' cH' cHa'
  rw [e0] at c0' c0a'
  have hw0 : Prof.span P + 1 ≤ Prof.span PF + 1 := by omega
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hcut0 : IsCut (hm ▸ Prof.properPaddedInverse PH) (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0'
  have hcut0a : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0a'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
  have hagree := unitU_blk_agree (H := jtSeries) (hm ▸ Prof.properPaddedInverse PH)
    (w := Prof.span P) hw0 c0'
  have hagreea := unitU_blk_agree (H := jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
    (w := Prof.span P) hw0 c0a'
  -- regularity of the jt coefficients and entries
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have hMjt : ∀ i j : Fin (Prof.span P + 1), Regular (ι (mulMat (Prof.span P) jtSeries i j)) := by
    intro i j
    rw [mulMat_jtSeries_apply, hι]
    exact regular_of_expand _ _ _
  -- the gauges
  have hUc : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUc' : constantCoeff (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have h0₀ : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 (Prof.span P) (by omega) j ∈ CH) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H (by simpa [winEmb] using this)
  have h0₀a : (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
      winEmb 0 (Prof.span P) (by omega) j ∈ IH.map Fin.revPerm.toEmbedding) := by
    intro hmem
    have := (Finset.mem_filter.mp hmem).2
    exact h0H' (by simpa [winEmb] using this)
  have hLreg := paddedInv_regular_window hwpos ι c hι hL₀ h0₀
  have hLrega := paddedInv_regular_window hwpos ι c hι hL₀a h0₀a
  have hUloc : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF)
      (hm ▸ Prof.properPaddedInverse PH) jtSeries))) := by
    intro k hk
    rw [hagree k hk]
    exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)
  have hUloca : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (Prof.span PF)
      (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries))) := by
    intro k hk
    rw [hagreea k hk]
    exact regular_unitU ι _ jtSeries hLrega (fun j => hjt j) k (by omega)
  have hUi := regular_inv_coeff_le ι _ hUc (Prof.span P) hUloc
  have hUia := regular_inv_coeff_le ι _ hUc' (Prof.span P) hUloca
  -- the entries of the proper inverse and the border vectors
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  have hLpreg := paddedInv_regular_window hwpos ι c hι hLp (Prof.properPadded_zero_notMem P)
  have hY : ∀ i j, Regular (ι (kOp (blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p)
      (Prof.span P + 1)) (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
      (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) i j)) := by
    have hLt := isPaddedInverse_blk hH' (a := t * p) (w := Prof.span P) hw cHa cHa'
    have h0t := hnon _ _ hH'
    have hBreg := paddedInv_regular_window hwpos ι c hι hLt h0t
    intro i j
    unfold kOp
    exact regular_matrix_mul ι _ _ (regular_matrix_mul ι _ _
      (regular_mulMat_entries (N := Prof.span P) ι _ hUia) hBreg)
      (regular_mulMat_entries (N := Prof.span P) ι _ hUi) i j
  choose π hπ using fun i k => regular_mulMat_entries (N := Prof.span P) ι _ hUi i k
  choose q hq using fun i k => regular_mulMat_entries (N := Prof.span P) ι _ hUia i k
  choose lam hlam using fun k l => hLpreg k l
  choose υ hυ using fun k => regular_borderU ι (Prof.properPaddedInverse P) hLpreg
    (fun j => hjt j) k
  choose ω hω using fun l => regular_borderW ι (Fin.last (Prof.span P))
    (Prof.properPaddedInverse P) hLpreg hMjt l
  exact span_head_residue P ι hw hH hF h0H h0F hlH hlF hK cF cF' cFa cFa' cH cH' cHa cHa'
    (hC CH IH hH) (hI CH IH hH) π q lam υ ω γ (fun i k => (hπ i k).symm)
    (fun i k => (hq i k).symm) (fun k l => (hlam k l).symm) (fun k => (hυ k).symm)
    (fun l => (hω l).symm) hχ hγ hY hZ

end SkewRestorationClock.Operators
