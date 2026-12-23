/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Init.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2Eq

/-!
# The selected columns of a tied window lie among the columns of the window at `0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Evaluation of the initial gauge gives the intrinsic coframe of the leading
component and hence its literal flags ... They are contained in the initial support pair."

`win_cols_init_b`: on explicit boards `LF`, `LH` with the common full sum (`BoardSum`), if the plus and
minus heads of the window `[a, a + w]` are the full padded inverses of profiles `P`, `P'` of span `w`
with equal terminal Schur complements and the source sum has residue `e ⊗ ρ` there
(`SourceResidueRowB`), the selected columns of `P` are columns of the window at `0` of `LH`, and the
selected columns of `P'` are columns of the window at `0` of the turned board.  The comparison is through
the global gauge: both pole values equal those of `U` (`win_pole_core_b`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The selected columns of the window profiles lie among the columns of the window at `0`.** -/
theorem win_cols_init_b {m a w : ℕ} {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlF : Fin.last m ∉ IF) (hlH : Fin.last m ∉ IH)
    (hK : BoardSum LF LH) {n n' : ℕ} (P : Profile n) (P' : Profile n') (hs : Prof.span P = w)
    (hs' : Prof.span P' = w) (hw0 : 0 < w)
    (hcuts : WinCutsB LF LH a (a + (w + 1))) (hcuts0 : WinCutsB LF LH 0 (w + 1))
    (hw : a + (w + 1) ≤ m + 1)
    (hCs : winSel a w hw CH = insert 0 (Prof.selC P w))
    (hIs : winSel a w hw IH = insert (Fin.last w) (Prof.selI P w))
    (hCms : winSel a w hw (IH.map Fin.revPerm.toEmbedding) = insert 0 (Prof.selC P' w))
    (hIms : winSel a w hw (CH.map Fin.revPerm.toEmbedding) = insert (Fin.last w) (Prof.selI P' w))
    (hχeq : coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries) =
      coeff w (valueV w (hs' ▸ Prof.properPaddedInverse P') jtSeries))
    (hZ : ∀ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ q : Lambda, ι (algebraMap Lambda LambdaField q) = expandHom ⟨w, hw0⟩ c q) →
      SourceResidueRowB LF a w ι) :
    (∀ x ∈ Prof.selC P w, winEmb 0 w (by omega) x ∈ CH) ∧
      (∀ x ∈ Prof.selC P' w, winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  subst hs
  obtain ⟨c, ι, hι, hχp⟩ := exists_pole_expansion_any P
  have core := win_pole_core_b hF hH h0F h0H hlF hlH hK P P' rfl hs' hw0 hcuts hcuts0 hw hCs hIs
    hCms hIms hχeq c ι hι hχp (hZ c ι hι)
  obtain ⟨-, ⟨c0, c0', c0a, c0a'⟩⟩ := id hcuts0
  have hw1 : Prof.span P + 1 ≤ m + 1 := by omega
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlH
  have hcut0 : IsCut LH (0 + (Prof.span P + 1)) := by rw [zero_add]; exact c0'
  have hcut0a : IsCut (antiT LH) (0 + (Prof.span P + 1)) := by rw [zero_add]; exact c0a'
  have hL₀ := isPaddedInverse_blk hH (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0
  have hL₀a := isPaddedInverse_blk hH' (a := 0) (w := Prof.span P) (by omega)
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) hcut0a
  have hagree := unitU_blk_agree (H := jtSeries) LH (w := Prof.span P) hw1 c0'
  have hagreea := unitU_blk_agree (H := jtSeries) (antiT LH) (w := Prof.span P) hw1 c0a'
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hmem := Prof.profile_support_inclusion_window P rfl hw0 ι c hι hL₀ (fun x _ => by
      have h1 : coeff (x : ℕ) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0 x := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, core.1 x, ← hagree _ (Nat.lt_succ_iff.mp x.2)]) x hx
    exact (Finset.mem_filter.mp hmem).2
  · have hmem := Prof.profile_support_inclusion_window P' hs' hw0 ι c hι hL₀a (fun x _ => by
      have h1 : coeff (x : ℕ) (unitU (Prof.span P) (hs' ▸ Prof.properPaddedInverse P') jtSeries) =
          borderU (mulMat (Prof.span P) jtSeries) (hs' ▸ Prof.properPaddedInverse P') 0 x := by
        rw [borderU_eq_unitU]; rfl
      rw [h1, core.2 x, ← hagreea _ (Nat.lt_succ_iff.mp x.2)]) x hx
    exact (Finset.mem_filter.mp hmem).2

end SkewRestorationClock.Operators
