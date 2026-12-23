/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsPairChart.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsPairActual
import SkewRestorationClock.Operators.SpanHeadInclMinus

/-!
# `hpair` at the actual boards of a profile pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `eq:head-split`, `lem:span-head`): "The paired sum at every internal index similarly
differs from `A + B` by a multiple of `E_0`".

`hpair_chartfree`: let `PF`, `PH` be profiles with the same Schur function and `s₀` an internal
index
at which the plus head of the mate has a nonzero corner (a spanning head).  The plus block at `s₀`
and the minus block at `M - s₀` differ from the initial blocks in the first row only
(`lem_span_head_incl`, `lem_span_head_incl_minus`; the corner of the minus block at `M - s₀` is that
of the plus block at `s₀`, `blk_antiT`).  Then, for every `c`, the paired sum at every internal
index
is `A + A^* + μ E_0` with `A = B_{s₀}^+ - c E_0` (`hpair_actual`).  The inputs are the heights of
the
source word at the window boundaries and the source inclusions of `lem:include` at every internal
index, in both readings.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem corner_blk_antiT {m w a a' : ℕ} (h : a + (w + 1) + a' = m + 1)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    blk (antiT L) a' a' (w + 1) 0 (Fin.last w) = blk L a a (w + 1) 0 (Fin.last w) := by
  rw [blk_antiT L h, antiT_apply]
  simp

set_option maxHeartbeats 1600000 in
/-- **`hpair` on the boards of a profile pair.** -/
theorem hpair_chartfree {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (h1 : ∀ j, j < M → heightB PF.cells (j * p + w) = 1)
    (h2 : ∀ j, j < M → heightB PF.cells ((j + 1) * p - 1) = 1)
    (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hwin : ∀ i, i < M → i * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hsrcIncl : ∀ i, 1 ≤ i → ∀ hi : i < M, ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi) CF IF ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega) CF IF ∧
      Incl w (i * p) (by have := hwin i hi; omega) (hwin i hi)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) ∧
      Incl w (Prof.span PF + 1 - (i * p + (w + 1))) (by omega) (by omega)
        (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding))
    {s₀ : ℕ} (hs1 : 1 ≤ s₀) (hs2 : s₀ < M)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (s₀ * p) (s₀ * p) (w + 1) 0
      (Fin.last w) ≠ 0) (c : LambdaField) :
    ∀ i, 1 ≤ i → i < M → ∃ μ : LambdaField,
      blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (i * p) (i * p)
          (w + 1) +
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (i * p)
          (i * p) (w + 1) =
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (s₀ * p) (s₀ * p)
          (w + 1) - c • E0 w (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH)
            jtSeries * unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH))
              jtSeries)) +
        adj (gram w (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
            unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries))
          (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (s₀ * p)
            (s₀ * p) (w + 1) - c • E0 w (jtSeries * unitU (Prof.span PF)
              (hm ▸ Prof.properPaddedInverse PH) jtSeries * unitU (Prof.span PF)
                (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)) +
        μ • E0 w (jtSeries * unitU (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries *
          unitU (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) := by
  have hjp : ∀ j, j < M → j * p + p ≤ M * p := fun j hj => by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  have hχ := (span_head_boards_chi PF PH hS hm)
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ := hχ
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH
  have hcuts : ∀ i, i < M →
      (IsCut (Prof.properPaddedInverse PF) (i * p) ∧
        IsCut (Prof.properPaddedInverse PF) (i * p + (w + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PF)) (i * p + (w + 1))) ∧
      (IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p) ∧
        IsCut (hm ▸ Prof.properPaddedInverse PH) (i * p + (w + 1)) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p) ∧
        IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (i * p + (w + 1))) := by
    intro i hi
    obtain ⟨_, hF', hH'⟩ := head_cuts_of_heights PF PH hS hp hspan h1 h2 hi
    have e : i * p + w + 1 = i * p + (w + 1) := by omega
    rw [e] at hF' hH'
    exact ⟨hF', hH'⟩
  have hc0 := hcuts 0 (by omega)
  simp only [zero_mul, zero_add] at hc0
  have hcorM : blk (antiT (hm ▸ Prof.properPaddedInverse PH)) ((M - s₀) * p) ((M - s₀) * p)
      (w + 1) 0 (Fin.last w) ≠ 0 := by
    have hmwa : s₀ * p + (w + 1) + (M - s₀) * p = Prof.span PF + 1 := by
      have : (M - s₀) * p + s₀ * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    rw [corner_blk_antiT hmwa]; exact hcorner
  have hp1 := lem_span_head_incl PF PH hS hp hspan h1 h2 hs1 hs2 hm hw0 (hwin s₀ hs2) hconjF
    hconjH hcorner (hsrcIncl s₀ hs1 hs2)
  have hM1 : 1 ≤ M - s₀ := by omega
  have hM2 : M - s₀ < M := by omega
  have hwM : (M - s₀) * p + (w + 1) ≤ Prof.span PF + 1 := hwin _ hM2
  have hp2 := lem_span_head_incl_minus PF PH hS hp hspan h1 h2 hM1 hM2 hm hw0 hwM hconjF hconjH
    hcorM (hsrcIncl (M - s₀) hM1 hM2)
  obtain ⟨CH₁, IH₁, hH₁, -, -, hC, -⟩ := hp1
  obtain ⟨CH₂, IH₂, hH₂, -, -, -, hD⟩ := hp2
  have he : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
    rw [coeffVec_one_eq_single]; rfl
  rw [he] at hC hD
  refine hpair_actual (m := Prof.span PF) (M := M) (p := p) (w := w) hspan hp hF hH h0F h0H hlF
    hlH hχ (fun i hi => hwin i hi) (fun i hi1 hi2 => (hcuts i hi2).1) (fun i hi1 hi2 => (hcuts i
      hi2).2)
    ⟨hc0.1.2.1, hc0.1.2.2.2, hc0.2.2.1, hc0.2.2.2.2⟩ ?_ (exists_variation (Prof.span PF)) hs1 hs2 c
    (r₁ := blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (s₀ * p)
      (s₀ * p) (w + 1) 0) (r₂ := blk (projOp (Prof.span PF) (antiT (hm ▸
        Prof.properPaddedInverse PH)) jtSeries) ((M - s₀) * p) ((M - s₀) * p) (w + 1) 0)
    hC hD
  intro i hi1 hi2
  have := hsrcIncl i hi1 hi2 _ _ hF
  exact ⟨this.1, this.2.2.1⟩

end SkewRestorationClock.Operators
