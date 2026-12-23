/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadMain.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadFinal
import SkewRestorationClock.Operators.SpanHeadTwo
import SkewRestorationClock.Operators.ProfileWindow

/-!
# `lem:span-head`, both readings spanning, on a chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`lem_span_head_two` is `two_reading_poles` on the four boards of a chart: the cuts and the common
sum are discharged by `chart_head_cuts` and `span_head_boards`, the regularity of the gauges by the
initial local boards (`paddedInv_regular_window`, `unitU_blk_agree`), and the expansion of the
plus-reading component by `exists_pole_expansion`.  The two components `P`, `P'` are the profiles of
the spanning head in the two readings; the equality of their terminal Schur complements, the
identification of the selections of the two heads with `P`, `P'` and the residue `2 e ⊗ e_w` of the
source sum are named inputs.  The conclusion is the support inclusion in both readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The pole expansion of a profile with any number of rows. -/
theorem exists_pole_expansion_any {n : ℕ} (P : Profile n) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) ∧
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
  cases n with
  | zero => exact exists_pole_expansion_zero P
  | succ n => exact exists_pole_expansion P

/-- **`lem:span-head`, two occurrences, both readings.** -/
theorem lem_span_head_two {F : Diagram} {χ : Chart} {p : ℕ} (hchart : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) {t : ℕ} (ht : t < span χ.D)
    (hm : Prof.span PH = Prof.span PF)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hspanP : Prof.span P = χ.ω.width)
    (hs : Prof.span P' = Prof.span P)
    (hw : t * p + (Prof.span P + 1) ≤ Prof.span PF + 1)
    (hC : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (hCm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ CH') =
      insert 0 (Prof.selC P' (Prof.span P)))
    (hIm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' →
      (Finset.univ.filter fun j => winEmb (t * p) (Prof.span P) hw j ∈ IH') =
      insert (Fin.last (Prof.span P)) (Prof.selI P' (Prof.span P)))
    -- the terminal Schur complements of the two components agree
    (hχeq : coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      coeff (Prof.span P) (valueV (Prof.span P) (hs ▸ Prof.properPaddedInverse P') jtSeries))
    -- the source sum has residue `2 e ⊗ e_w`
    (hZ : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) →
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk (Prof.properPaddedInverse PF) (t * p) (t * p)
          (Prof.span P + 1)) (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) +
        kOp (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1))
          (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries)
          (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries)) i j) =
        ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (2 * (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ Prof.span PF + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH) ∧
      (∀ x ∈ Prof.selC P' (Prof.span P), ∃ h : Prof.span P + 1 ≤ Prof.span PF + 1,
        winEmb 0 (Prof.span P) (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hwpos : 0 < Prof.span P := Prof.span_pos' P
  obtain ⟨c, ι, hι, hχp⟩ := exists_pole_expansion_any P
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
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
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
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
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
  -- the two component boards
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  obtain ⟨hLm, h0m, hlm⟩ := Prof.window_data P' hs
  have hχm : ι (borderChi (mulMat (Prof.span P) jtSeries) (hs ▸ Prof.properPaddedInverse P') 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [borderChi_eq_coeff, ← hχeq, ← borderChi_eq_coeff]
    exact hχp
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hcore := two_reading_poles (m := Prof.span PF) (a := t * p) hwpos hw hH hH' h0H h0H'
    cH cH' cHa cHa' hLp (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P)
    hLm h0m hlm (hC CH IH hH) (hI CH IH hH) (hCm _ _ hH') (hIm _ _ hH') ι c hι hχp hχm hχeq
    hUloc hUloca hsum.symm (hZ c ι hι hχp)
  refine ⟨CH, IH, hH, fun j => ⟨hw0, ?_⟩, fun x hx => ⟨hw0, ?_⟩⟩
  · have hmem := Prof.profile_support_inclusion P ι c hι hL₀ (fun j => by
      have h1 : coeff (Prof.properCol P j : ℕ)
          (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
            (Prof.properCol P j) := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, hcore.1 (Prof.properCol P j),
        ← hagree _ (Nat.lt_succ_iff.mp (Prof.properCol P j).2)]) j
    exact (Finset.mem_filter.mp hmem).2
  · have hmem := Prof.profile_support_inclusion_window P' hs hwpos ι c hι hL₀a (fun x _ => by
      have h1 : coeff (x : ℕ) (unitU (Prof.span P) (hs ▸ Prof.properPaddedInverse P') jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (hs ▸ Prof.properPaddedInverse P') 0 x := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, hcore.2 x, ← hagreea _ (Nat.lt_succ_iff.mp x.2)]) x hx
    exact (Finset.mem_filter.mp hmem).2

end SkewRestorationClock.Operators
