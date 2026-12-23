/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SwapChart.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.InitTurned
import SkewRestorationClock.Domino.ZeroCornerSplit
import SkewRestorationClock.Operators.HeadsSwapBoards
import SkewRestorationClock.Operators.HeadsSourceShift
import SkewRestorationClock.Operators.HeadsXZero
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Operators.SpanHeadInclMinus
import SkewRestorationClock.Operators.HeadsEdgePair

/-!
# `hswap` on the boards of a chart from the agreement of the inputs of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:transverse`).

`hswap_plain_of_uAgree`: for a profile pair with a spanning internal head `s₀` of the mate and
`UAgreeBelow p PF PH` (the plain orientation of the mate), the reference `A = B_{s₀}^+ - c E_0`
agrees with the head `F_1^+` of the source modulo `K E_0`.  All the inputs of `hswap_of_rows` are
produced: the rows below the first of the mate heads at `s₀` and `M - s₀` and of the source heads at
`1` (`proj_blk_row_eq`, with the inclusions of `lem_span_head_incl[_minus]` and `hsrcIncl`), the
equal
initial blocks of the two readings (`initBlock_plain_of_uAgree`, `initBlock_turned_of_uAgree`), the
shift of the source head `F_{M-1}^+` (`blk_projOp_sub_E0`), the star duality, and the series `W` of
the source and the mate agreeing through degree `w` (`wAgree_plain_of_uAgree`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Windows

set_option maxHeartbeats 3200000 in
/-- **`hswap` for the plain orientation of the mate.** -/
theorem hswap_plain_of_uAgree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by have := hwin i hi; omega)
        (by have := hwin i hi; omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0
      (Fin.last w) ≠ 0)
    (hU : UAgreeBelow p PF PH) (hwp : w < p) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let LF := Prof.properPaddedInverse PF
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Fp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1)
    ∃ c' : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W =
      Fp 1 + c' • E0 w W := by
  intro L LF m W Bp Fp
  classical
  have hMj : 2 ≤ M := by omega
  have hmwa : ∀ i, i < M → i * p + (w + 1) + (M - i) * p = m + 1 := fun i hi => by
    have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlF
  have hcutsAll : ∀ i, i < M →
      (IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧ IsCut (antiT LF) (i * p) ∧
        IsCut (antiT LF) (i * p + (w + 1))) ∧
      (IsCut L (i * p) ∧ IsCut L (i * p + (w + 1)) ∧ IsCut (antiT L) (i * p) ∧
        IsCut (antiT L) (i * p + (w + 1))) := by
    intro i hi
    obtain ⟨_, hF2, hH2⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at hF2 hH2
    exact ⟨hF2, hH2⟩
  have hU1 : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU1' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W]; rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU1) hU1'
  have hUF : constantCoeff (unitU m LF jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF.row_eq_zero 0 h0F)]; exact one_ne_zero
  have hUF' : constantCoeff (unitU m (antiT LF) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hF'.row_eq_zero 0 h0F')]; exact one_ne_zero
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) W
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, ⟨c0, c0', c0a, c0a'⟩⟩ := hcutsAll 0 (by omega)
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a' c0' c0a'
  -- the series `W` of the source and of the mate agree through degree `w`
  have hWagE : ∀ n ≤ w, coeff n (jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries) =
      coeff n W := fun n hn => wAgree_plain_of_uAgree PF PH hm hwp hU n hn
  have hE0F : E0 w (unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries)) = E0 w W :=
    E0_congr fun n hn => by
      rw [show unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries) =
        jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries by ring]
      exact hWagE n hn
  -- the shift of the source head `F_{M-1}^+` from `F_1^+`
  have hP : ∃ c : LambdaField, Fp (M - 1) = Fp 1 + c • E0 w W := by
    have hM1 : 1 ≤ M - 1 := by omega
    have hM2 : M - 1 < M := by omega
    obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll (M - 1) hM2
    obtain ⟨⟨d1, d2, -, -⟩, -⟩ := hcutsAll 1 (by omega)
    obtain ⟨⟨i1, i2⟩, -, ⟨i3, i4⟩, -⟩ := hsrcIncl (M - 1) hM1 hM2 CF IF hF
    obtain ⟨⟨j1, j2⟩, -, ⟨j3, j4⟩, -⟩ := hsrcIncl 1 le_rfl (by omega) CF IF hF
    have hA : (M - 1) * p + (w + 1) + 1 * p = m + 1 := by
      have := hmwa (M - 1) hM2
      rwa [show M - (M - 1) = 1 by omega] at this
    have hB : 1 * p + (w + 1) + (M - 1) * p = m + 1 := by
      have := hmwa 1 (by omega)
      exact this
    have key := blk_projOp_sub_E0 (m := m) (w := w) (a := (M - 1) * p) (b := 1 * p) (a' := 1 * p)
      (b' := (M - 1) * p) hF hF' h0F h0F' hA hB c1 c2 d1 d2 f0' f0a' i1 i2 j1 j2 j3 j4 i3 i4
    refine ⟨blk LF ((M - 1) * p) ((M - 1) * p) (w + 1) 0 (Fin.last w) -
      blk LF (1 * p) (1 * p) (w + 1) 0 (Fin.last w), ?_⟩
    have : Fp (M - 1) - Fp 1 = _ := key
    rw [hE0F] at this
    exact sub_eq_iff_eq_add'.mp this
  -- the star duality of the source heads with the common `W`
  have hstarSrc : Fp (M - 1) = adj (gram w W) (blk (projOp m (antiT LF) jtSeries) (1 * p) (1 * p)
      (w + 1)) := by
    have hM2 : M - 1 < M := by omega
    obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll (M - 1) hM2
    have h1M : M - (M - 1) = 1 := by omega
    obtain ⟨⟨-, -, k1, k2⟩, -⟩ := hcutsAll (M - (M - 1)) (by omega)
    have h := blk_projOp_antiT_adj (hmwa (M - 1) hM2) c1 c2 k1 k2 hUF hUF'
    rw [gram_congr hWagE, h1M] at h
    change _ = adj (gram w W) (blk (projOp m (antiT LF) jtSeries) (1 * p) (1 * p) (w + 1))
    rw [h, adj_adj hGu hsym]
  -- the mate head at `s₀`: the plain inclusions and the minus inclusions at `M - s₀`
  have hcorK : blk (antiT L) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
    have hmw : s₀ * p + (w + 1) + (M - s₀) * p = Prof.span PF + 1 := hmwa s₀ hs2
    have := corner_blk_antiT (a := s₀ * p) (a' := (M - s₀) * p) (w := w) hmw L
    rw [this]; exact hcorner
  obtain ⟨CH₁, IH₁, hH₁, i1, -, -⟩ := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0
    (hwin s₀ hs2) hconjF hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  obtain ⟨e1, e2⟩ := padded_sel_unique hH₁ hH
  subst e1 e2
  obtain ⟨hI1, hC1⟩ := i1
  have hM1' : 1 ≤ M - s₀ := by omega
  have hM2' : M - s₀ < M := by omega
  obtain ⟨CH₂, IH₂, hH₂, -, j3, -⟩ := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 hM1' hM2' hm
    hw0 (hwin (M - s₀) hM2') hconjF hconjH hcorK (hsrcIncl (M - s₀) hM1' hM2')
  obtain ⟨e3, e4⟩ := padded_sel_unique hH₂ hH
  subst e3 e4
  obtain ⟨hI2, hC2⟩ := j3
  obtain ⟨⟨c1, c2, -, -⟩, ⟨d1, d2, d3, d4⟩⟩ := hcutsAll s₀ hs2
  obtain ⟨-, ⟨-, -, k1, k2⟩⟩ := hcutsAll (M - s₀) hM2'
  have hBs : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Bp s₀ i j =
      blk (projOp m L jtSeries) 0 0 (w + 1) i j :=
    proj_blk_row_eq hH hH' h0H h0H' (hwin s₀ hs2) d1 d2 c0' hI1 hC1
  have hadj : blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) =
      adj (gram w W) (Bp s₀) :=
    blk_projOp_antiT_adj (hmwa s₀ hs2) d1 d2 k1 k2 hU1 hU1'
  have hBs' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, adj (gram w W) (Bp s₀) i j =
      blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) i j := by
    intro i hi j
    rw [← hadj]
    exact proj_blk_row_eq hH' (by rw [antiT_antiT]; exact hH) h0H' h0H (hwin (M - s₀) hM2') k1 k2
      c0a' hI2 hC2 i hi j
  -- the source heads at `1`
  obtain ⟨⟨e1', e2', e3', e4'⟩, -⟩ := hcutsAll 1 (by omega)
  obtain ⟨⟨s1, s2⟩, -, ⟨s3, s4⟩, -⟩ := hsrcIncl 1 le_rfl (by omega) CF IF hF
  have hF1 : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, Fp 1 i j =
      blk (projOp m LF jtSeries) 0 0 (w + 1) i j :=
    proj_blk_row_eq hF hF' h0F h0F' (hwin 1 (by omega)) e1' e2' f0' s1 s2
  have hF1' : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      blk (projOp m (antiT LF) jtSeries) (1 * p) (1 * p) (w + 1) i j =
      blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) i j :=
    proj_blk_row_eq hF' (by rw [antiT_antiT]; exact hF) h0F' h0F (hwin 1 (by omega)) e3' e4' f0a'
      s3 s4
  have hwF : w < Prof.span PF := by have := hwin 1 (by omega); omega
  have hinit : blk (projOp m L jtSeries) 0 0 (w + 1) = blk (projOp m LF jtSeries) 0 0 (w + 1) :=
    initBlock_plain_of_uAgree PF PH hS hm hwp hwF hU (by simpa using c0') (by simpa using f0')
      (by omega)
  have hinit' : blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) =
      blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) :=
    initBlock_turned_of_uAgree PF PH hS hm hwp hwF hU (by simpa using c0a')
      (by simpa using f0a') (by omega)
  exact hswap_of_rows hW (corner (Bp s₀) / constantCoeff W) (Bp s₀)
    (blk (projOp m L jtSeries) 0 0 (w + 1)) (blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    (blk (projOp m LF jtSeries) 0 0 (w + 1)) (blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
    Fp (fun j => blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (w + 1)) hBs hBs' hF1 hF1'
    hinit hinit' hP hstarSrc

end SkewRestorationClock.Domino
