/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadFinal.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadChart
import SkewRestorationClock.Operators.SpanHeadReg
import SkewRestorationClock.Operators.ChiPole

/-!
# `lem:span-head` with the regularity data discharged

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`lem_span_head_final` is `lem_span_head_chart_init` with the regularity of the gauges, of the
proper inverse and of the border vectors derived: the initial local boards of the two readings omit
column zero, so their entries are free of the top letter (`paddedInv_regular_window`); the gauges
agree with them through degree `w` (`unitU_blk_agree`).  The remaining named inputs are the
expansion of `χ` (`hχ`, `hγ`), the hypothesis that the other mate reading does not select the
column `0` of the window (`hnon`, which gives its regularity), and the residue of the source sum
(`hZ`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- `lem:span-head`, one occurrence, reading `σ`. -/
theorem lem_span_head_final {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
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
    : ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ Prof.span PF + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH 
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
  refine ⟨CH, IH, hH, fun j => ⟨hw0, ?_⟩⟩
  have hmain := lem_span_head P ι c hι hw hH hF h0H h0F hlH hlF hK cF cF' cFa cFa' cH cH' cHa cHa'
    hhead (hC CH IH hH) (hI CH IH hH) hUloc hUi π q lam υ ω γ (fun i k => (hπ i k).symm)
    (fun i k => (hq i k).symm) (fun k l => (hlam k l).symm) (fun k => (hυ k).symm)
    (fun l => (hω l).symm) hχ hγ hY hZ hL₀ (fun s hs => hagree s hs) j
  simpa using hmain

/-- **`lem:span-head`, one occurrence, reading `σ`, for a head with at least two rows**: the
expansion `ι` and `ι(χ) = T` (`γ = 1`) come from `exists_pole_expansion`.  The remaining named inputs
are the head's identification with `P` (`hhead`, `hC`, `hI`), the hypothesis that the other mate reading does not select the column `0` of the window (`hnon`) and
the residue of the source sum (`hZ`). -/
theorem lem_span_head_final2 {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {n : ℕ} (P : Profile (n + 1)) (hspanP : Prof.span P = χ.ω.width)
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
    -- the other reading of the mate is regular at the pole; the source sum has residue `e ⊗ e_w`
    (hnon : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
          winEmb (t * p) (Prof.span P) hw j ∈ CH'))
    (hZ : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) →
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1))
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
      kOp (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1)) (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
        (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))
    : ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      ∀ j : Fin (n + 1), ∃ h : Prof.span P + 1 ≤ Prof.span PF + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH 
:= by
  obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion P
  exact lem_span_head_final hchart hF' hD PF PH v hFeq hS ht hm P hspanP ι c hι hw hhead hC hI 1
    hχ (by simp) hnon (hZ c ι hι hχ)

end SkewRestorationClock.Operators
