/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SwapChartTurned.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SwapChart
import SkewRestorationClock.Operators.ConjFromCorner
import SkewRestorationClock.Operators.HeadsHalfTurn
import SkewRestorationClock.Operators.HeadsPairChart
import SkewRestorationClock.Operators.HeadsReflect

/-!
# `hswap` on the boards of a chart, turned orientation

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

`hswap_turned_of_uAgree`: the plain theorem `hswap_plain_of_uAgree` applied to the half-turn
`PH.rotate` of the mate at the head `M - s₀`.  The proper board of `PH.rotate` is `antiT L`
(`properPaddedInverse_rotate`), the series `W` is unchanged, the plus block of `PH.rotate` at
`(M - s₀) p` is the adjoint of the plus block of `PH` at `s₀ p` (`blk_projOp_antiT_adj`), and the
adjoint fixes `E_0` (`adj_E0`).  Under `UAgreeBelow p PF PH.rotate` the reference `A` of the mate
agrees with the minus head `F_1^-` of the source modulo `K E_0`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Operators SkewRestorationClock.Windows

set_option maxHeartbeats 3200000 in
/-- **`hswap` for the turned orientation of the mate.** -/
theorem hswap_turned_of_uAgree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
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
    (hU : UAgreeBelow p PF PH.rotate) (hwp : w < p) :
    let L := hm ▸ Prof.properPaddedInverse PH
    let LF := Prof.properPaddedInverse PF
    let m := Prof.span PF
    let W := jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries
    let Bp : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m L jtSeries) (j * p) (j * p) (w + 1)
    let Fm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
      fun j => blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (w + 1)
    ∃ c' : LambdaField, Bp s₀ - (corner (Bp s₀) / constantCoeff W) • E0 w W =
      Fm 1 + c' • E0 w W := by
  intro L LF m W Bp Fm
  classical
  have hMj : 2 ≤ M := by omega
  have hmwa : ∀ i, i < M → i * p + (w + 1) + (M - i) * p = m + 1 := fun i hi => by
    have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    change _ = Prof.span PF + 1
    omega
  have hS' : PF.schur = PH.rotate.schur := hS.trans (Profile.schur_rotate PH).symm
  have hm' : Prof.span PH.rotate = Prof.span PF := (span_rotate_eq PH).trans hm
  have hL' : hm' ▸ Prof.properPaddedInverse PH.rotate = antiT L := by
    have key : ∀ (k : ℕ) (h1 : Prof.span PH = k) (h2 : Prof.span PH.rotate = k),
        h2 ▸ Prof.properPaddedInverse PH.rotate = antiT (h1 ▸ Prof.properPaddedInverse PH) := by
      intro k h1 h2
      subst h1
      exact Operators.properPaddedInverse_rotate PH
    exact key _ hm hm'
  have hs1' : 1 ≤ M - s₀ := by omega
  have hs2' : M - s₀ < M := by omega
  have hcor' : blk (hm' ▸ Prof.properPaddedInverse PH.rotate) ((M - s₀) * p) ((M - s₀) * p)
      (w + 1) 0 (Fin.last w) ≠ 0 := by
    rw [hL', corner_blk_antiT (hmwa s₀ hs2) L]; exact hcorner
  obtain ⟨-, hconjH'⟩ := Operators.conj_of_corner PF PH.rotate hS' hm' hw0
    (hwin (M - s₀) hs2') hcor'
  have hT := hswap_plain_of_uAgree PF PH.rotate hS' hp hspan h1 h2 hm' hw0 hwin hconjF hconjH'
    hsrcIncl hs1' hs2' hcor' hU hwp
  -- the boards of the source and of the mate, with their cuts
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
  have hWW : jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries = W := by
    simp only [W]; ring
  have hWagE : ∀ n ≤ w, coeff n (jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries) =
      coeff n W := by
    intro n hn
    have := wAgree_plain_of_uAgree PF PH.rotate hm' hwp hU n hn
    rw [hL', antiT_antiT, hWW] at this
    exact this
  have hE0F : E0 w (unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries)) = E0 w W :=
    E0_congr fun n hn => by
      rw [show unitU m (antiT LF) jtSeries * (jtSeries * unitU m LF jtSeries) =
        jtSeries * unitU m LF jtSeries * unitU m (antiT LF) jtSeries by ring]
      exact hWagE n hn
  obtain ⟨⟨f0, f0', f0a, f0a'⟩, -⟩ := hcutsAll 0 (by omega)
  have e0' : 0 * p + (w + 1) = w + 1 := by omega
  rw [e0'] at f0' f0a'
  -- the source heads at `1` and `M - 1`: the shift and the star duality
  have hP : ∃ c : LambdaField, blk (projOp m LF jtSeries) ((M - 1) * p) ((M - 1) * p) (w + 1) =
      blk (projOp m LF jtSeries) (1 * p) (1 * p) (w + 1) + c • E0 w W := by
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
    rw [hE0F] at key
    exact sub_eq_iff_eq_add'.mp key
  have hstarSrc : blk (projOp m LF jtSeries) ((M - 1) * p) ((M - 1) * p) (w + 1) =
      adj (gram w W) (blk (projOp m (antiT LF) jtSeries) (1 * p) (1 * p) (w + 1)) := by
    have hM2 : M - 1 < M := by omega
    obtain ⟨⟨c1, c2, -, -⟩, -⟩ := hcutsAll (M - 1) hM2
    have h1M : M - (M - 1) = 1 := by omega
    obtain ⟨⟨-, -, k1, k2⟩, -⟩ := hcutsAll (M - (M - 1)) (by omega)
    have h := blk_projOp_antiT_adj (hmwa (M - 1) hM2) c1 c2 k1 k2 hUF hUF'
    rw [gram_congr hWagE, h1M] at h
    rw [h, adj_adj hGu hsym]
  -- the plus block of the half-turn mate at `M - s₀` is the adjoint of that of the mate at `s₀`
  have hadj : blk (projOp m (antiT L) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) =
      adj (gram w W) (Bp s₀) := by
    obtain ⟨⟨-, -, -, -⟩, ⟨d1, d2, -, -⟩⟩ := hcutsAll s₀ hs2
    obtain ⟨-, ⟨-, -, k1, k2⟩⟩ := hcutsAll (M - s₀) hs2'
    exact blk_projOp_antiT_adj (hmwa s₀ hs2) d1 d2 k1 k2 hU1 hU1'
  dsimp only at hT
  obtain ⟨c', h'⟩ := hT
  rw [hL', antiT_antiT, hWW, hadj] at h'
  have h'' := congrArg (adj (gram w W)) h'
  rw [adj_sub, adj_smul, adj_E0 hW, adj_adj hGu hsym, adj_add, adj_smul, adj_E0 hW] at h''
  obtain ⟨c, hc⟩ := hP
  have hFm : adj (gram w W) (blk (projOp m LF jtSeries) (1 * p) (1 * p) (w + 1)) =
      blk (projOp m (antiT LF) jtSeries) (1 * p) (1 * p) (w + 1) - c • E0 w W := by
    have h2' := congrArg (adj (gram w W)) hc
    rw [hstarSrc, adj_adj hGu hsym, adj_add, adj_smul, adj_E0 hW] at h2'
    exact eq_sub_of_add_eq h2'.symm
  rw [hFm] at h''
  generalize corner (adj (gram w W) (Bp s₀)) / constantCoeff W = κ' at h''
  generalize corner (Bp s₀) / constantCoeff W = κ
  generalize Bp s₀ = B at h'' ⊢
  refine ⟨c' - c + (κ' - κ), ?_⟩
  rw [sub_eq_iff_eq_add] at h''
  rw [h'']
  simp only [add_smul, sub_smul]
  abel

end SkewRestorationClock.Domino
