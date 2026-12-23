/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsBothCorner.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.HeadsBothPole
import SkewRestorationClock.Operators.ChiPole
import SkewRestorationClock.Operators.SpanHeadColsAbs

/-!
# The pole of a spanning head exists

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): the spanning head has a pole at the root of its monic
`χ`.

A window block with nonzero corner is `fullPaddedInverse P` of a profile `P` of span `w`
(`window_profile_of_corner`), and its corner is `χ_P⁻¹` (`fullPadded_corner_window`).  The expansion
`ι` at the pole of `h_w` with `c = R / a` of `ChiPole` (`exists_pole_expansion`,
`exists_pole_expansion_zero`) has `ι χ_P = T`, so `ι(corner) = T⁻¹`, which is not a power series in
`T`
(`not_regular_single_neg`).  Hence `proj_eq_of_corner`: `proj_eq_of_pole` with `hpole` replaced by
the
nonzero corner of the plain head at `s`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix PowerSeries

theorem not_regular_single_neg : ¬ Regular (HahnSeries.single (-1 : ℤ) (1 : KK)) := by
  rintro ⟨F, hF⟩
  have := congrArg (fun f : LaurentSeries KK => f.coeff (-1)) hF
  simp only [HahnSeries.coeff_single_same] at this
  rw [ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range] at this
  · exact one_ne_zero this.symm
  · rintro ⟨n, hn⟩
    simp at hn

/-- **A window block with nonzero corner has a pole at some expansion point.** -/
theorem exists_pole_of_window {w : ℕ} (hw0 : 0 < w) {n : ℕ} (P : Profile n) (hs : Prof.span P = w) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p) ∧
      ¬ Regular (ι ((hs ▸ Prof.fullPaddedInverse P) 0 (Fin.last w))) := by
  subst hs
  have key : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p) →
      ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
        (Fin.last (Prof.span P))) = HahnSeries.single (1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK (1 : PowerSeries KK) →
      ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
        (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨Prof.span P, hw0⟩ c p) ∧
        ¬ Regular (ι ((Eq.refl (Prof.span P) ▸ Prof.fullPaddedInverse P) 0 (Fin.last (Prof.span
          P)))) := by
    intro c ι hι hχ
    refine ⟨c, ι, hι, ?_⟩
    have := corner_of_profile hw0 P P rfl rfl rfl rfl ι hχ
    rw [this]
    exact not_regular_single_neg
  cases n with
  | zero =>
    obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion_zero P
    exact key c ι hι hχ
  | succ m =>
    obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion P
    exact key c ι hι hχ

/-- **`lem:neighbors`, third case, plain reading**: `proj_eq_of_pole` with the pole replaced by the
nonzero corner of the plain head at `s`. -/
theorem proj_eq_of_corner {m w a s : ℕ} (hw0 : 0 < w)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : a + s + (w + 1) ≤ m + 1) (hs' : s + (w + 1) ≤ m + 1) (hs1 : 1 ≤ s)
    (c1 : Cuts4 LF LH s) (c2 : Cuts4 LF LH (s + (w + 1))) (c3 : Cuts4 LF LH a)
    (c4 : Cuts4 LF LH (a + s + (w + 1))) (c5 : Cuts4 LF LH (a + (w + 1)))
    (c6 : Cuts4 LF LH (a + s)) (c0 : Cuts4 LF LH (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    -- the end windows of the mate are doubly nonspanning
    (zk : blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zk' : blk (projOp m (antiT LH) jtSeries) (a + s) (a + s) (w + 1) 0 (Fin.last w) = 0)
    (zj : blk (projOp m LH jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zj' : blk (projOp m (antiT LH) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    -- the head at `s`: a pole in the plain read, corner zero in the other
    (hcor : blk LH s s (w + 1) 0 (Fin.last w) ≠ 0)
    (zs' : blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0 (Fin.last w) = 0)
    -- the source blocks at the end windows (corner zero) agree in both reads
    (zF : blk (projOp m LF jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (zF' : blk (projOp m (antiT LF) jtSeries) a a (w + 1) 0 (Fin.last w) = 0)
    (hFeq : blk (projOp m LF jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m LF jtSeries) a a (w + 1))
    (hFeq' : blk (projOp m (antiT LF) jtSeries) (a + s) (a + s) (w + 1) =
      blk (projOp m (antiT LF) jtSeries) a a (w + 1))
    -- plain inclusions at `s` (rows below the first of the head are those of the initial block)
    (hIH : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IH) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ IH)
    (hCH : (Finset.univ.filter fun j => winEmb s w hs' j ∈ CH) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CH))
    (hIF : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ IF)
    (hCF : (Finset.univ.filter fun j => winEmb s w hs' j ∈ CF) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF))
    (hIF' : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
      Finset.univ.filter fun j => winEmb s w hs' j ∈ CF.map Fin.revPerm.toEmbedding)
    (hCF' : (Finset.univ.filter fun j => winEmb s w hs' j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
      insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
        IF.map Fin.revPerm.toEmbedding)) :
    blk (projOp m LH jtSeries) a a (w + 1) = blk (projOp m LH jtSeries) (a + s) (a + s) (w + 1)  :=
      by
  obtain ⟨n, P, hs, hhead, -, -⟩ := window_profile_of_corner hw0 (by omega : s + (w + 1) ≤ m + 1) hH
    c1.2.2.1 c2.2.2.1 hcor
  obtain ⟨c, ι, hι, hpole⟩ := exists_pole_of_window hw0 P hs
  refine proj_eq_of_pole hw0 ι c hι hF hH h0F h0H hlastF hlastH hχ hws hs' hs1 c1 c2 c3 c4 c5 c6 c0
    hvar zk zk' zj zj' ?_ zs' zF zF' hFeq hFeq' hIH hCH hIF hCF hIF' hCF'
  rw [corner_projOp_blk hH h0H (by omega : s + (w + 1) ≤ m + 1) c1.2.2.1 c2.2.2.1, hhead]
  exact hpole

end SkewRestorationClock.Operators
