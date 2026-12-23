/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadInclLocal.lean (dependency closure of the cell admission)
import SkewRestorationClock.Operators.SpanHeadRows
import SkewRestorationClock.Operators.SpanHeadIncl
import SkewRestorationClock.Operators.SpanHeadRowsLocal
import SkewRestorationClock.Ribbon.HeadCutsLocal

/-!
# `lem:span-head`, inclusions: the local form

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

The statement of `lem_span_head_incl` with the heights `H_B(jp + w) = H_B((j + 1) p - 1) = 1` at
every head
`j < M` replaced by the six heights it consumes: at the first window `H_B(w)` and `H_B(Mp - 1)`, and
at the
head window `t` the heights `H_B(tp - 1)`, `H_B(tp + w)` and their reflections `H_B((M - t)p + w)`,
`H_B((M - t)p - 1)` (`head_cuts_of_local_heights`).  The proof is that of `lem_span_head_incl`, with
`lem_span_head_rows_local` for the rows.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The inclusions `Incl` for both readings at a spanning internal head.** -/
theorem lem_span_head_incl_local {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) {M p w t : ℕ} (hp : 1 ≤ p) (hspan : Prof.span PF = M * p + w)
    (hA : heightB PF.cells w = 1) (hB : heightB PF.cells (M * p - 1) = 1)
    (hC : heightB PF.cells (t * p - 1) = 1) (hD : heightB PF.cells (t * p + w) = 1)
    (hE : heightB PF.cells ((M - t) * p + w) = 1)
    (hF' : heightB PF.cells ((M - t) * p - 1) = 1)
    (ht1 : 1 ≤ t) (htM : t < M) (hm : Prof.span PH = Prof.span PF) (hw0 : 0 < w)
    (hw : t * p + (w + 1) ≤ Prof.span PF + 1)
    (hconjF : ∃ s, conjN PF = s + 1) (hconjH : ∃ s, conjN PH = s + 1)
    (hcorner : blk (hm ▸ Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0)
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
      Incl w (t * p) (by omega) hw CH IH ∧
      Incl w (t * p) (by omega) hw (IH.map Fin.revPerm.toEmbedding)
        (CH.map Fin.revPerm.toEmbedding) ∧
      (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
          (w + 1) -
        blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) (t * p) (t * p)
            (w + 1) 0)) ∧
      (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) (t * p)
          (t * p) (w + 1) -
        blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries) 0 0
          (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
            (t * p) (t * p) (w + 1) 0)) := by
  have htp1 : 1 ≤ t * p := Nat.mul_pos ht1 hp
  have hjp : t * p + p ≤ M * p := by
    have := Nat.mul_le_mul_right p (show t + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  obtain ⟨CF, IF, CH, IH, hF, hH, h0F, h0H, hlF, hlH, hK⟩ := span_head_boards PF PH hS hm
  obtain ⟨_, ⟨cF, cF', cFa, cFa'⟩, ⟨cH, cH', cHa, cHa'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan htM (fun _ => hC) hD (fun _ => hE) hF'
  obtain ⟨_, ⟨_, f0', _, f0a'⟩, ⟨_, c0', _, c0a'⟩⟩ :=
    head_cuts_of_local_heights PF PH hS hp hspan (show 0 < M by omega) (fun h => absurd h (lt_irrefl
      0)) (by simpa using hA) (fun h => absurd h (lt_irrefl 0)) (by simpa using hB)
  have e : t * p + w + 1 = t * p + (w + 1) := by omega
  rw [e] at cH' cF' cFa' cHa'
  have e0 : 0 * p + w + 1 = w + 1 := by omega
  rw [e0] at f0' f0a' c0' c0a'
  obtain ⟨n, P, hs, hhead, hCs, hIs⟩ := window_profile_of_corner hw0 hw hH cH cH' hcorner
  obtain ⟨i1, i2, i3, i4⟩ := hsrcIncl CF IF hF
  have hcols := span_head_cols_abs (m := Prof.span PF) (a := t * p)
    (a' := Prof.span PF + 1 - (t * p + (w + 1))) (w := w) hw0 (by omega) hF hH h0F h0H hlF hlH hK
    cF cF' cFa cFa' cH cH' cHa cHa' f0' f0a' c0' c0a' P hs hhead ⟨i1, i2, i3, i4⟩
  obtain ⟨CH₂, IH₂, hH₂, hrows⟩ := lem_span_head_rows_local PF PH hS hp hspan hA hB hC hD hE hF' ht1
    htM hm hw0 hw
    hconjF hconjH hcorner hsrcIncl
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hH₂ hH
  have hI : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IH₂) ⊆
      Finset.univ.filter fun j => winEmb (t * p) w hw j ∈ IH₂ := hrows
  have hC : (Finset.univ.filter fun j => winEmb (t * p) w hw j ∈ CH₂) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CH₂) := by
    intro x hx
    by_cases h0 : x = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · exact Finset.mem_insert_of_mem (mem_winSel_iff (by omega) CH₂ x |>.mpr (by
        have := hcols x h0 hx
        exact (mem_natSet_iff CH₂ _).mpr this))
  obtain ⟨e', he'⟩ := exists_sorted_pairing (padded_card_eq hH₂)
  have hweak := padded_col_le_row hH₂ e' he'
  have hvar := exists_variation (Prof.span PF)
  obtain ⟨CFx, IFx, CHx, IHx, hFx, hHx, hχ⟩ :=
    span_head_boards_chi PF PH hS hm
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hFx hF
  obtain ⟨rfl, rfl⟩ := padded_sel_unique hHx hH₂
  refine ⟨CHx, IHx, hH₂, ⟨hrows, hC⟩, ?_, ?_⟩
  · exact incl_minus_of_plus he' hweak hF hH₂ h0F h0H hlF hlH hχ hw cF cF' f0' cFa cFa' f0a' cH cH'
      c0' cHa cHa' c0a' i1.1 i1.2 i3.1 i3.2 htp1 hvar hI hC
  · have hE := enter_zero_of_plus he' hweak hF hH₂ h0F h0H hlF hlH hχ hw cF cF' f0' cFa cFa' f0a'
      cH cH' c0' cHa cHa' c0a' i1.1 i1.2 i3.1 i3.2 htp1 hvar hI hC
    exact ⟨hE.1, hE.2⟩

end SkewRestorationClock.Operators
