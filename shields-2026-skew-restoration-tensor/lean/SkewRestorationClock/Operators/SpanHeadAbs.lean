/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadAbs.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadFinal

/-!
# `lem:span-head` for abstract boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`lem_span_head_abs` is the one-occurrence statement of `lem_span_head_final` for two abstract boards
`LF`, `LH` (padded inverses omitting column `0` and the last row, with the same common `𝒦`-sum, cut
at both ends of the windows `0` and `a`).  Applied to `antiT LF`, `antiT LH` it gives the reading
in which the other mate reading is the spanning one (`antiT_antiT`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem antiT_antiT {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : antiT (antiT A) = A := by
  ext i j
  simp only [antiT_apply, Fin.rev_rev]

/-- `lem:span-head`, one occurrence, for abstract boards. -/
theorem lem_span_head_abs_reg {m a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    {n : ℕ} (P : Profile n) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
    (hw : a + (Prof.span P + 1) ≤ m + 1)
    (cF : IsCut LF a) (cF' : IsCut LF (a + (Prof.span P + 1)))
    (cFa : IsCut (antiT LF) a) (cFa' : IsCut (antiT LF) (a + (Prof.span P + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (Prof.span P + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (Prof.span P + 1)))
    (c0' : IsCut LH (Prof.span P + 1)) (c0a' : IsCut (antiT LH) (Prof.span P + 1))
    (hhead : blk LH a a (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (γ : PowerSeries KK)
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    -- the other reading of the mate is regular at the pole
    (hBreg : ∀ i j : Fin (Prof.span P + 1), Regular (ι (blk (antiT LH) a a (Prof.span P + 1) i j)))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk LF a a (Prof.span P + 1))
        (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a (Prof.span P + 1)) (unitU m (antiT LF) jtSeries)
        (unitU m LF jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0))) :
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH ∧
      ∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ m + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH := by
  have hwpos : 0 < Prof.span P := Prof.span_pos' P
  have hw0 : Prof.span P + 1 ≤ m + 1 := by omega
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hcut0 : IsCut LH (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0'
  have hcut0a : IsCut (antiT LH) (0 + (Prof.span P + 1)) := by
    rw [zero_add]; exact c0a'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
  have hagree := unitU_blk_agree (H := jtSeries) LH
    (w := Prof.span P) hw0 c0'
  have hagreea := unitU_blk_agree (H := jtSeries) (antiT LH)
    (w := Prof.span P) hw0 c0a'
  -- regularity of the jt coefficients and entries
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have hMjt : ∀ i j : Fin (Prof.span P + 1), Regular (ι (mulMat (Prof.span P) jtSeries i j)) := by
    intro i j
    rw [mulMat_jtSeries_apply, hι]
    exact regular_of_expand _ _ _
  -- the gauges
  have hUc : constantCoeff (unitU (m) LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUc' : constantCoeff (unitU (m) (antiT LH)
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
  have hUloc : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (m)
      LH jtSeries))) := by
    intro k hk
    rw [hagree k hk]
    exact regular_unitU ι _ jtSeries hLreg (fun j => hjt j) k (by omega)
  have hUloca : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU (m)
      (antiT LH) jtSeries))) := by
    intro k hk
    rw [hagreea k hk]
    exact regular_unitU ι _ jtSeries hLrega (fun j => hjt j) k (by omega)
  have hUi := regular_inv_coeff_le ι _ hUc (Prof.span P) hUloc
  have hUia := regular_inv_coeff_le ι _ hUc' (Prof.span P) hUloca
  -- the entries of the proper inverse and the border vectors
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  have hLpreg := paddedInv_regular_window hwpos ι c hι hLp (Prof.properPadded_zero_notMem P)
  have hY : ∀ i j, Regular (ι (kOp (blk (antiT LH) (a) (a)
      (Prof.span P + 1)) (unitU (m) (antiT LH) jtSeries)
      (unitU (m) LH jtSeries) i j)) := by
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


/-- `lem:span-head`, one occurrence, for abstract boards, the other reading omitting column `0`. -/
theorem lem_span_head_abs {m a : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : (0 : Fin (m + 1)) ∉ CF) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    {n : ℕ} (P : Profile n) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
    (hw : a + (Prof.span P + 1) ≤ m + 1)
    (cF : IsCut LF a) (cF' : IsCut LF (a + (Prof.span P + 1)))
    (cFa : IsCut (antiT LF) a) (cFa' : IsCut (antiT LF) (a + (Prof.span P + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (Prof.span P + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (Prof.span P + 1)))
    (c0' : IsCut LH (Prof.span P + 1)) (c0a' : IsCut (antiT LH) (Prof.span P + 1))
    (hhead : blk LH a a (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : ∀ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH →
      (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (γ : PowerSeries KK)
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    (hnon : ∀ CH' IH' : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) (antiT LH) CH' IH' →
        (0 : Fin (Prof.span P + 1)) ∉ (Finset.univ.filter fun j =>
          winEmb a (Prof.span P) hw j ∈ CH'))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk LF a a (Prof.span P + 1))
        (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a (Prof.span P + 1)) (unitU m (antiT LF) jtSeries)
        (unitU m LF jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0))) :
    ∃ CH IH : Finset (Fin (m + 1)),
      IsPaddedInverse (mulMat m jtSeries) LH CH IH ∧
      ∀ j : Fin n, ∃ h : Prof.span P + 1 ≤ m + 1,
        winEmb 0 (Prof.span P) (by omega) (Prof.properCol P j) ∈ CH := by
  have hwpos : 0 < Prof.span P := Prof.span_pos' P
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hLt := isPaddedInverse_blk hH' (a := a) (w := Prof.span P) hw cHa cHa'
  exact lem_span_head_abs_reg hF hH h0F h0H hlF hlH hK P ι c hι hw cF cF' cFa cFa' cH cH' cHa cHa'
    c0' c0a' hhead hC hI γ hχ hγ (paddedInv_regular_window hwpos ι c hι hLt (hnon _ _ hH')) hZ

end SkewRestorationClock.Operators
