/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedWindow.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadDich

/-!
# `lem:span-head` on an arbitrary cut window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:tied`): the support inclusion of a spanning mate head on a window
`[t p, t p + w]` whose cuts are given as hypotheses (`WinCuts`), the window length `w` being
arbitrary rather than the width of the cap.  This is the statement used on the leading interval
`[t p, t p + d]` of `lem:tied`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The four boards `L_F`, `antiT L_F`, `L_H`, `antiT L_H` of the profiles have cuts at `a` and `b`. -/
def WinCuts {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) (a b : ℕ) : Prop :=
  (IsCut (Prof.properPaddedInverse PF) a ∧ IsCut (Prof.properPaddedInverse PF) b ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) a ∧
      IsCut (antiT (Prof.properPaddedInverse PF)) b) ∧
    (IsCut (hm ▸ Prof.properPaddedInverse PH) a ∧ IsCut (hm ▸ Prof.properPaddedInverse PH) b ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) a ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) b)

/-- **`lem:span-head`, two occurrences, both readings.** -/
theorem lem_span_head_two_win (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hcuts : WinCuts PF PH hm (t * p) (t * p + (Prof.span P + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (Prof.span P + 1))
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
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨-, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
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


/-- `lem:span-head`, one occurrence, reading `σ`. -/
theorem lem_span_head_final_win (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF)
    {n : ℕ} (P : Profile n) (hcuts : WinCuts PF PH hm (t * p) (t * p + (Prof.span P + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (Prof.span P + 1)) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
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
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨-, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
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


/-- **`lem:span-head`** on a chart, with the plus head of the mate spanning. -/
theorem lem_span_head_main_win (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    -- the plus head spans with no start inside
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    -- the other reading omits column `0`, or spans with no start inside
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the terminal Schur complements of the two head profiles agree
    (hχeq : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries))
    -- the residue of the source sum at the pole of the plus head: one occurrence (the other
    -- reading omits column `0`)
    (hZ1 : ∀ {n : ℕ} (P : Profile n) (hs : Prof.span P = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      (∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) CH' IH' →
        (0 : Fin (w + 1)) ∉ winSel (t * p) w hw CH') →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidue PF (t * p) w 1 ι)
    -- and two occurrences
    (hZ2 : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      SourceResidue PF (t * p) w 2 ι) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile hw0 hw hH cH cH' hp0 hpl hpstart
  by_cases h0m : (0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding)
  · -- both readings span
    obtain ⟨hml, hmstart⟩ := hspanm _ _ hH' h0m
    obtain ⟨n', P', hs', hheadm, hCms, hIms⟩ := window_profile hw0 hw hH' cHa cHa' h0m hml hmstart
    have hχ0 := hχeq P P' hs hs' hhead hheadm
    have hZ0 := hZ2 P P' hs hs' hhead hheadm
    subst hs
    obtain ⟨CH₂, IH₂, hH₂, hp, hq⟩ := lem_span_head_two_win p PF PH hS t hm P P' hcuts hcuts0 hs' hw
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').1]; exact hCms)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').2]; exact hIms)
      hχ0 hZ0
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_, ?_⟩
    · intro x hx0 hx
      have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
        rw [← Prof.selC_self P, ← hCs]; exact hx
      rcases Finset.mem_insert.mp hx' with h | h
      · exact absurd h hx0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
        exact hp j
    · intro _ x hx0 hx
      have hx' : x ∈ insert 0 (Prof.selC P' (Prof.span P)) := by rw [← hCms]; exact hx
      rcases Finset.mem_insert.mp hx' with h | h
      · exact absurd h hx0
      · exact hq x h
  · -- the other reading omits column `0`
    have hnon : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
        IsPaddedInverse (mulMat (Prof.span PF) jtSeries)
          (antiT (hm ▸ Prof.properPaddedInverse PH)) CH' IH' →
        (0 : Fin (w + 1)) ∉ (Finset.univ.filter fun j => winEmb (t * p) w hw j ∈ CH') := by
      intro CH' IH' h'
      rw [(padded_sel_unique h' hH').1]
      exact h0m
    have hZ0 := hZ1 P hs hhead hnon
    subst hs
    obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion_any P
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_final_win p PF PH hS t hm P hcuts hcuts0
      ι c hι hw hhead
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      1 hχ (by simp) hnon
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 c ι hι hχ i j
        exact ⟨φ, by rw [hφ, one_mul]⟩)
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_, fun h => absurd h h0m⟩
    intro x hx0 hx
    have hx' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx
    rcases Finset.mem_insert.mp hx' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j


/-- **The corners of the two source heads and the two mate heads form the same unordered pair.**
For a chart of a ribbon outer, the corner of the principal block at the window `t p` of the source
board `L_F` and of its turn `antiT L_F`, and of the mate board `L_H` and its turn, satisfy
`{a, b} = {c, d}`: the sum is the common sum of the `𝒦`-blocks (`head_common_sum`) and each corner
is `0` or the inverse of a terminal Schur complement of derivative one (`corner_sq`). -/
theorem source_mate_corner_data_win (p : ℕ) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1) :
    let a := blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let b := blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let c := blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w)
    let d := blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0
      (Fin.last w)
    ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      CornerDich (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1)) ∧
      CornerDich (blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1)) := by
  intro a b c d
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH2, h0H2, -⟩ := board_antiT hH h0H hlH
  obtain ⟨Dr, hDr⟩ := exists_letter_derivation w w hw0 le_rfl
  have hsum := head_common_sum hw hF hH h0F h0H hlF hlH hK cF cF' cFa cFa' cH cH' cHa cHa'
  have hUF : constantCoeff (unitU (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)
  have hUF' : constantCoeff (unitU (Prof.span PF) (antiT (Prof.properPaddedInverse PF))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hF2.row_eq_zero 0 h0F2)
  have hUH : constantCoeff (unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUH' : constantCoeff (unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
      jtSeries) = 1 := constantCoeff_unitU _ _ (hH2.row_eq_zero 0 h0H2)
  have hcorner := congrFun (congrFun hsum 0) (Fin.last w)
  simp only [Matrix.add_apply] at hcorner
  rw [kOp_corner _ _ _ hUF hUF', kOp_corner _ _ _ hUF' hUF, kOp_corner _ _ _ hUH hUH',
    kOp_corner _ _ _ hUH' hUH] at hcorner
  have sqa := corner_sq hw0 (isPaddedInverse_blk hF hw cF cF') Dr hDr
  have sqb := corner_sq hw0 (isPaddedInverse_blk hF2 hw cFa cFa') Dr hDr
  have sqc := corner_sq hw0 (isPaddedInverse_blk hH hw cH cH') Dr hDr
  have sqd := corner_sq hw0 (isPaddedInverse_blk hH2 hw cHa cHa') Dr hDr
  exact ⟨corner_pair_eq Dr sqa sqb sqc sqd hcorner,
    window_corner_dichotomy hw0 (isPaddedInverse_blk hF hw cF cF'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hF2 hw cFa cFa'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hH hw cH cH'),
    window_corner_dichotomy hw0 (isPaddedInverse_blk hH2 hw cHa cHa')⟩

/-- **Exactly one source head spans when the minus mate head has corner `0`.**  If the plus head of
the mate is the full padded inverse of `P` and the corner of the minus head of the mate is `0`, then
one of the two source heads is the full padded inverse of a profile with the terminal Schur
complement of `P`, and the corner of the other is `0`. -/
theorem source_corners_one_spans_win (p : ℕ) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {n : ℕ} (P : Profile n) (hs : Prof.span P = w)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) =
      hs ▸ Prof.fullPaddedInverse P)
    (hd0 : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) =
      0) :
    ((∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w),
        blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) =
          hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0) ∨
    (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w) = 0 ∧
      ∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w),
        blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) =
          hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) := by
  obtain ⟨hpair, da, db, -, -⟩ :=
    source_mate_corner_data_win p PF PH hS t hm hcuts hcuts0 hw0 hw
  have hc := corner_of_spanning hhead
  have hne := inv_ne_zero (chi_ne_zero P hw0 hs)
  rw [← hc] at hne
  have key : ∀ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      CornerDich B → B 0 (Fin.last w) =
        blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) →
      ∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w), B = hs' ▸ Prof.fullPaddedInverse PS ∧
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) := by
    intro B hB heq
    rcases hB with h0 | ⟨n', PS, hs', hPS⟩
    · exact absurd (h0 ▸ heq) (Ne.symm hne)
    · refine ⟨n', PS, hs', hPS, ?_⟩
      have h1 := corner_of_spanning hPS
      rw [h1, hc] at heq
      exact inv_injective heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨key _ da h1, h2.trans hd0⟩
  · exact Or.inr ⟨h1.trans hd0, key _ db h2⟩


/-- **Both source heads span when both mate heads span.**  If both heads of the mate are full
padded inverses (of `P`, `P'`), both source heads are full padded inverses of profiles whose
terminal Schur complements are those of `P` and `P'`, in one order or the other. -/
theorem source_corners_both_span_win (p : ℕ) {r r' : ℕ}
    (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ) (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w) (hs' : Prof.span P' = w)
    (hhead : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) =
      hs ▸ Prof.fullPaddedInverse P)
    (hheadm : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
      hs' ▸ Prof.fullPaddedInverse P') :
    ∃ (m₁ m₂ : ℕ) (S₁ : Profile m₁) (S₂ : Profile m₂) (h₁ : Prof.span S₁ = w)
      (h₂ : Prof.span S₂ = w),
      blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) = h₁ ▸ Prof.fullPaddedInverse S₁ ∧
      blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) =
        h₂ ▸ Prof.fullPaddedInverse S₂ ∧
      ((coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) ∧
        coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) ∨
      (coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
          coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) ∧
        coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
          coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries))) := by
  obtain ⟨hpair, da, db, -, -⟩ :=
    source_mate_corner_data_win p PF PH hS t hm hcuts hcuts0 hw0 hw
  have hc := corner_of_spanning hhead
  have hd := corner_of_spanning hheadm
  have key : ∀ (B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      CornerDich B → ∀ {m' : ℕ} (Q : Profile m') (hq : Prof.span Q = w),
      B 0 (Fin.last w) = (coeff w (valueV w (hq ▸ Prof.properPaddedInverse Q) jtSeries))⁻¹ →
      ∃ (m₁ : ℕ) (S : Profile m₁) (h₁ : Prof.span S = w), B = h₁ ▸ Prof.fullPaddedInverse S ∧
        coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S) jtSeries) =
          coeff w (valueV w (hq ▸ Prof.properPaddedInverse Q) jtSeries) := by
    intro B hB m' Q hq heq
    rcases hB with h0 | ⟨n₁, PS, hs₁, hPS⟩
    · exact absurd (h0 ▸ heq) (Ne.symm (inv_ne_zero (chi_ne_zero Q hw0 hq)))
    · refine ⟨n₁, PS, hs₁, hPS, ?_⟩
      rw [corner_of_spanning hPS] at heq
      exact inv_injective heq
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨m₁, S₁, k₁, e₁, x₁⟩ := key _ da P hs (h1.trans hc)
    obtain ⟨m₂, S₂, k₂, e₂, x₂⟩ := key _ db P' hs' (h2.trans hd)
    exact ⟨m₁, m₂, S₁, S₂, k₁, k₂, e₁, e₂, Or.inl ⟨x₁, x₂⟩⟩
  · obtain ⟨m₁, S₁, k₁, e₁, x₁⟩ := key _ da P' hs' (h1.trans hd)
    obtain ⟨m₂, S₂, k₂, e₂, x₂⟩ := key _ db P hs (h2.trans hc)
    exact ⟨m₁, m₂, S₁, S₂, k₁, k₂, e₁, e₂, Or.inr ⟨x₁, x₂⟩⟩


/-- **`lem:span-head`** on a chart with the plus head of the mate spanning, the source residue
derived.  The named inputs are the source inclusions `hsrcIncl` and, when both mate heads span, the
equality `hchieq` of their terminal Schur complements. -/
theorem lem_span_head_main_src_win (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    -- the inclusions of `lem:include` for the source selections, both readings
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    -- the terminal Schur complements of the two mate heads agree when both span
    (hchieq : ∀ {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
      (hs' : Prof.span P' = w),
      blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) = hs ▸ Prof.fullPaddedInverse P →
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) =
        hs' ▸ Prof.fullPaddedInverse P' →
      coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := id hcuts0
  obtain ⟨hF2, h0F2, -⟩ := board_antiT hF h0F hlF
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hIn := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by omega
  have key : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK)
      (hι : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q)
      (kp km : KK)
      (hcp : ι (blk (Prof.properPaddedInverse PF) (t * p) (t * p) (w + 1) 0 (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C kp))
      (hcm : ι (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (w + 1) 0
        (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C km)),
      SourceResidue PF (t * p) w (kp + km) ι := fun c ι hι kp km hcp hcm =>
    source_residue PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1 hIn.2.2.1
      hIn.2.2.2 ι c hι kp km hcp hcm
  refine lem_span_head_main_win p PF PH hS t hm hcuts hcuts0 hw0 hw hspanp hspanm hchieq
    ?_ ?_
  · intro n P hs hhead hnon c ι hι hχ
    have hd0 := corner_zero_of_omit hw hH' (hnon _ _ hH') (Fin.last w)
    rcases source_corners_one_spans_win p PF PH hS t hm hcuts hcuts0 hw0 hw P hs hhead
      hd0 with ⟨⟨n', PS, hs'', hblk, hchi⟩, hb⟩ | ⟨ha0, ⟨n', PS, hs'', hblk, hchi⟩⟩
    · have := key c ι hι 1 0
        (srcSpans_corner P hs ⟨n', PS, hs'', hblk, hchi⟩ ι hχ) (by rw [hb]; simp)
      rwa [add_zero] at this
    · have := key c ι hι 0 1 (by rw [ha0]; simp)
        (srcSpans_corner P hs ⟨n', PS, hs'', hblk, hchi⟩ ι hχ)
      rwa [zero_add] at this
  · intro n n' P P' hs hs' hhead hheadm c ι hι hχ
    have hPP := hchieq P P' hs hs' hhead hheadm
    obtain ⟨m₁, m₂, S₁, S₂, h₁, h₂, e₁, e₂, hcases⟩ :=
      source_corners_both_span_win p PF PH hS t hm hcuts hcuts0 hw0 hw P P' hs hs' hhead
        hheadm
    have hc1 : coeff w (valueV w (h₁ ▸ Prof.properPaddedInverse S₁) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) ∧
      coeff w (valueV w (h₂ ▸ Prof.properPaddedInverse S₂) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact ⟨x₁, x₂.trans hPP.symm⟩
      · exact ⟨x₁.trans hPP.symm, x₂⟩
    have := key c ι hι 1 1
      (srcSpans_corner P hs ⟨m₁, S₁, h₁, e₁, hc1.1⟩ ι hχ)
      (srcSpans_corner P hs ⟨m₂, S₂, h₂, e₂, hc1.2⟩ ι hχ)
    rwa [one_add_one_eq_two] at this


/-- **`lem:span-head`** on a chart with the plus head of the mate spanning: the dichotomy of the two
colors.  When the other reading omits column `0`, or spans in an associate color, this is
`lem_span_head_main_src_win`; when it spans in a color that is not associate, the minus head is regular
at the pole of the plus head and conversely, and both support inclusions hold.  The named inputs
are the source inclusions `hsrcIncl`. -/
theorem lem_span_head_main_src_dich_win (p : ℕ) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (hS : PF.schur = PH.schur) (t : ℕ)
    (hm : Prof.span PH = Prof.span PF)
    {w : ℕ} (hcuts : WinCuts PF PH hm (t * p) (t * p + (w + 1))) (hcuts0 : WinCuts PF PH hm (0 * p) (w + 1)) (hw0 : 0 < w) (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hspanp : ∀ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH →
      (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH ∧ Fin.last w ∈ winSel (t * p) w hw IH ∧
        NoStart (winSel (t * p) w hw CH) (winSel (t * p) w hw IH))
    (hspanm : ∀ CH' IH' : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (antiT (hm ▸ Prof.properPaddedInverse PH))
        CH' IH' → (0 : Fin (w + 1)) ∈ winSel (t * p) w hw CH' →
      Fin.last w ∈ winSel (t * p) w hw IH' ∧
        NoStart (winSel (t * p) w hw CH') (winSel (t * p) w hw IH'))
    (hsrcIncl : ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (t * p) (by omega) hw CF IF ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (t * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding)) :
    ∃ CH IH : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH ∧
      (∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH) ∧
      ((0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
        ∃ h : w + 1 ≤ Prof.span PF + 1,
          winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ := id hcuts
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hp0, hpl, hpstart⟩ := hspanp CH IH hH
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile hw0 hw hH cH cH' hp0 hpl hpstart
  by_cases h0m : (0 : Fin (w + 1)) ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding)
  swap
  · refine lem_span_head_main_src_win p PF PH hS t hm hcuts hcuts0 hw0 hw hspanp hspanm
      hsrcIncl ?_
    intro n₁ n₂ P₁ P₂ hs₁ hs₂ h₁ h₂
    exfalso
    have hz := corner_zero_of_omit hw hH' h0m (Fin.last w)
    have := (corner_of_spanning h₂).symm.trans hz
    exact inv_ne_zero (chi_ne_zero P₂ hw0 hs₂) this
  obtain ⟨hml, hmstart⟩ := hspanm _ _ hH' h0m
  obtain ⟨n', P', hs', hheadm, hCms, hIms⟩ := window_profile hw0 hw hH' cHa cHa' h0m hml hmstart
  by_cases hass : Associated P.schur P'.schur
  · refine lem_span_head_main_src_win p PF PH hS t hm hcuts hcuts0 hw0 hw hspanp hspanm
      hsrcIncl ?_
    intro n₁ n₂ P₁ P₂ hs₁ hs₂ h₁ h₂
    have e1 : coeff w (valueV w (hs₁ ▸ Prof.properPaddedInverse P₁) jtSeries) =
        coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) :=
      inv_injective ((corner_of_spanning h₁).symm.trans (corner_of_spanning hhead))
    have e2 : coeff w (valueV w (hs₂ ▸ Prof.properPaddedInverse P₂) jtSeries) =
        coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries) :=
      inv_injective ((corner_of_spanning h₂).symm.trans (corner_of_spanning hheadm))
    rw [e1, e2]
    exact chi_eq_of_associated P P' hs hs' hw0 hass
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
  obtain ⟨hF2, h0F2, hlF2⟩ := board_antiT hF h0F hlF
  have hIn := hsrcIncl CF IF hF
  have ha : t * p + (w + 1) + (Prof.span PF + 1 - (t * p + (w + 1))) = Prof.span PF + 1 := by
    omega
  obtain ⟨m₁, m₂, S₁, S₂, h₁, h₂, e₁, e₂, hcases⟩ :=
    source_corners_both_span_win p PF PH hS t hm hcuts hcuts0 hw0 hw P P' hs hs' hhead
      hheadm
  -- the plus head: the pole of `χ_P`
  have plusPart : ∃ CH₂ IH₂ : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH₂ IH₂ ∧
      ∀ x : Fin (w + 1), x ≠ 0 → x ∈ winSel (t * p) w hw CH₂ →
        ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ CH₂ := by
    subst hs
    obtain ⟨c, ι, hι, hχ, hfor⟩ := exists_pole_expansion_foreign_any P
    have hnz := hfor P'.schur (irreducible_schur _ P') hass
    have hι' : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) =
        expandHom ⟨Prof.span P, hw0⟩ c q := hι
    have hBreg : ∀ i j : Fin (Prof.span P + 1), Regular (ι (blk (antiT (hm ▸
        Prof.properPaddedInverse PH)) (t * p) (t * p) (Prof.span P + 1) i j)) := fun i j => by
      rw [hheadm]
      exact fullPadded_regular_foreign P' hw0 hs' ι c hι' hnz i j
    have hx : ι (coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P)
        jtSeries)) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
      rw [← borderChi_eq_coeff]; exact hχ
    have hy := chi_inv_regular_foreign P' hw0 hs' ι c hι' hnz
    have hpair : ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (Prof.properPaddedInverse P) jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (hs' ▸ Prof.properPaddedInverse P') jtSeries))⁻¹) ∨
        ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (hs' ▸ Prof.properPaddedInverse P') jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P + 1) 0
          (Fin.last (Prof.span P))) = (coeff (Prof.span P) (valueV (Prof.span P)
            (Prof.properPaddedInverse P) jtSeries))⁻¹) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact Or.inl ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
      · exact Or.inr ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
    have hcorner := pole_corner_pair ι hx hy hpair
    have hZ0 := source_residue_reg PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1
      hIn.2.2.1 hIn.2.2.2 ι c hι' 1 hcorner
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_abs_reg (m := Prof.span PF) (a := t * p)
      (LF := Prof.properPaddedInverse PF) (LH := hm ▸ Prof.properPaddedInverse PH)
      hF hH h0F h0H hlF hlH hK P ι c hι hw cF cF' cFa cFa' cH cH' cHa cHa' c0' c0a' hhead
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).1, ← Prof.selC_self P]; exact hCs)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH).2, ← Prof.selI_self P]; exact hIs)
      1 hχ (by simp) hBreg
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 i j
        exact ⟨φ, by rw [hφ, one_mul]⟩)
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
    refine ⟨CH₂, IH₂, hH₂, ?_⟩
    intro x hx0 hx'
    have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P)) := by
      rw [← Prof.selC_self P, ← hCs]; exact hx'
    rcases Finset.mem_insert.mp hx'' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j
  -- the minus head: the pole of `χ_{P'}`
  have minusPart : ∀ x : Fin (w + 1), x ≠ 0 →
      x ∈ winSel (t * p) w hw (IH.map Fin.revPerm.toEmbedding) →
      ∃ h : w + 1 ≤ Prof.span PF + 1, winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding := by
    subst hs'
    obtain ⟨c, ι, hι, hχ, hfor⟩ := exists_pole_expansion_foreign_any P'
    have hnz := hfor P.schur (irreducible_schur _ P) (fun h => hass h.symm)
    have hι' : ∀ q : Lambda, ι (algebraMap Lambda LambdaField q) =
        expandHom ⟨Prof.span P', hw0⟩ c q := hι
    have hBreg : ∀ i j : Fin (Prof.span P' + 1), Regular (ι (blk (antiT (antiT (hm ▸
        Prof.properPaddedInverse PH))) (t * p) (t * p) (Prof.span P' + 1) i j)) := fun i j => by
      rw [antiT_antiT, hhead]
      exact fullPadded_regular_foreign P hw0 hs ι c hι' hnz i j
    have hx : ι (coeff (Prof.span P') (valueV (Prof.span P') (Prof.properPaddedInverse P')
        jtSeries)) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
      rw [← borderChi_eq_coeff]; exact hχ
    have hy := chi_inv_regular_foreign P hw0 hs ι c hι' hnz
    have hpair : ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (Prof.properPaddedInverse P') jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹) ∨
        ((blk (Prof.properPaddedInverse PF) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹ ∧
        (blk (antiT (Prof.properPaddedInverse PF)) (t * p) (t * p) (Prof.span P' + 1) 0
          (Fin.last (Prof.span P'))) = (coeff (Prof.span P') (valueV (Prof.span P')
            (Prof.properPaddedInverse P') jtSeries))⁻¹) := by
      rcases hcases with ⟨x₁, x₂⟩ | ⟨x₁, x₂⟩
      · exact Or.inr ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
      · exact Or.inl ⟨(corner_of_spanning e₁).trans (by rw [x₁]),
          (corner_of_spanning e₂).trans (by rw [x₂])⟩
    have hcorner := pole_corner_pair ι hx hy hpair
    have hZ0 := source_residue_reg PF hw0 ha hF h0F hlF cF cF' f0' cFa cFa' f0a' hIn.1 hIn.2.1
      hIn.2.2.1 hIn.2.2.2 ι c hι' 1 hcorner
    obtain ⟨CH₂, IH₂, hH₂, hp⟩ := lem_span_head_abs_reg (m := Prof.span PF) (a := t * p)
      (LF := antiT (Prof.properPaddedInverse PF))
      (LH := antiT (hm ▸ Prof.properPaddedInverse PH)) hF2 hH' h0F2 h0H' hlF2 hlH'
      (by
        simp only [antiT_antiT]
        exact (add_comm _ _).trans (hK.trans (add_comm _ _)))
      P' ι c hι hw cFa cFa' (by rw [antiT_antiT]; exact cF) (by rw [antiT_antiT]; exact cF')
      cHa cHa' (by rw [antiT_antiT]; exact cH) (by rw [antiT_antiT]; exact cH') c0a'
      (by rw [antiT_antiT]; exact c0') hheadm
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').1, ← Prof.selC_self P']; exact hCms)
      (fun CH₂ IH₂ h₂ => by
        rw [(padded_sel_unique h₂ hH').2, ← Prof.selI_self P']; exact hIms)
      1 hχ (by simp) hBreg
      (by
        intro i j
        obtain ⟨φ, hφ⟩ := hZ0 i j
        refine ⟨φ, ?_⟩
        simp only [antiT_antiT]
        rw [add_comm, hφ, one_mul])
    obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH'
    intro x hx0 hx'
    have hx'' : x ∈ insert 0 (Finset.univ.image (Prof.properCol P')) := by
      rw [← Prof.selC_self P', ← hCms]; exact hx'
    rcases Finset.mem_insert.mp hx'' with h | h
    · exact absurd h hx0
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
      exact hp j
  obtain ⟨CH₂, IH₂, hH₂, hplus⟩ := plusPart
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
  exact ⟨CH₂, IH₂, hH₂, hplus, fun _ => minusPart⟩


/-- The cuts of a chart at the head windows are `WinCuts` with the width of the cap. -/
theorem winCuts_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hD : IsRibbon χ.D) {r r' : ℕ} (PF : Profile (r + 1))
    (PH : Profile (r' + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {i : ℕ} (hi : i < span χ.D) :
    WinCuts PF PH hm (i * p) (i * p + (χ.ω.width + 1)) := by
  obtain ⟨_, hFc, hHc⟩ := chart_head_cuts hχ hF hD PF PH v hFeq hS hi
  exact ⟨hFc, hHc⟩

end SkewRestorationClock.Operators
