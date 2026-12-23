/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SourceResidue.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SourceBlock
import SkewRestorationClock.Operators.SpanHeadChartMain

/-!
# The residue of the source sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`) and «The two readings of the Jacobi--Trudi determinant»
(`sec:clock`, after `eq:flags`): the sum of the principal `𝒦`-blocks of the two source heads at the
window is regular off the corner `(0, w)`, and its corner is `1/χ` for each spanning head and `0`
for each nonspanning one.

`Incl` is the inclusion of `lem:include` between the window `b` and the initial window.
`source_residue` combines `source_residue_of_corner` with the corners of the two heads, given as
`k_+ T⁻¹` and `k_- T⁻¹` (`srcSpans_corner`, `corner_zero_of_omit`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

/-- The inclusion of `lem:include` between the window at `b` and the initial window of a
selection `(C, I)`: `I_0 ⊆ I_b` and `C_b ⊆ C_0 ∪ {0}`. -/
def Incl {m : ℕ} (w b : ℕ) (hw0 : 0 + (w + 1) ≤ m + 1) (hb : b + (w + 1) ≤ m + 1)
    (C I : Finset (Fin (m + 1))) : Prop :=
  winSel 0 w hw0 I ⊆ winSel b w hb I ∧ winSel b w hb C ⊆ insert 0 (winSel 0 w hw0 C)

/-- **The residue of the source sum** (`lem:span-head`, source side). -/
theorem source_residue {r : ℕ} (PF : Profile (r + 1)) {a a' w : ℕ} (hw0 : 0 < w)
    (ha : a + (w + 1) + a' = Prof.span PF + 1) {CF IF : Finset (Fin (Prof.span PF + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF)
    (h0F : (0 : Fin (Prof.span PF + 1)) ∉ CF) (hlF : Fin.last (Prof.span PF) ∉ IF)
    (cF : IsCut (Prof.properPaddedInverse PF) a)
    (cF' : IsCut (Prof.properPaddedInverse PF) (a + (w + 1)))
    (c0 : IsCut (Prof.properPaddedInverse PF) (w + 1))
    (cFa : IsCut (antiT (Prof.properPaddedInverse PF)) a)
    (cFa' : IsCut (antiT (Prof.properPaddedInverse PF)) (a + (w + 1)))
    (c0a : IsCut (antiT (Prof.properPaddedInverse PF)) (w + 1))
    (hIp : Incl w a (by omega) (by omega) CF IF) (hIp' : Incl w a' (by omega) (by omega) CF IF)
    (hIm : Incl w a (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
      (CF.map Fin.revPerm.toEmbedding))
    (hIm' : Incl w a' (by omega) (by omega) (IF.map Fin.revPerm.toEmbedding)
      (CF.map Fin.revPerm.toEmbedding))
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (kp km : KK)
    (hcp : ι (blk (Prof.properPaddedInverse PF) a a (w + 1) 0 (Fin.last w)) =
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C kp))
    (hcm : ι (blk (antiT (Prof.properPaddedInverse PF)) a a (w + 1) 0 (Fin.last w)) =
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C km)) :
    SourceResidue PF a w (kp + km) ι := by
  obtain ⟨hF', h0F', -⟩ := board_antiT hF h0F hlF
  have := source_residue_of_corner hw0 ha hF hF' h0F h0F' cF cF' c0 cFa cFa' c0a ι c hι
    hIp.1 hIp.2 hIp'.1 hIp'.2 hIm.1 hIm.2 hIm'.1 hIm'.2 (kp + km)
    ⟨0, by
      rw [map_add, hcp, hcm, ← mul_add, ← map_add, ← map_add]
      simp⟩
  exact this

/-- The head block `L` on a window of length `w + 1` is `fullPaddedInverse` of a profile whose
terminal Schur complement is that of `P` (a profile of span `w`). -/
def SrcSpans {w : ℕ} (L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) {n : ℕ} (P : Profile n)
    (hs : Prof.span P = w) : Prop :=
  ∃ (n' : ℕ) (PS : Profile n') (hs' : Prof.span PS = w), L = hs' ▸ Prof.fullPaddedInverse PS ∧
    coeff w (valueV w (hs' ▸ Prof.properPaddedInverse PS) jtSeries) =
      coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)

/-- The corner of a spanning source head with the terminal Schur complement of `P` is `T⁻¹` at the
pole of `P`. -/
theorem srcSpans_corner {w : ℕ} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {n : ℕ} (P : Profile n) (hs : Prof.span P = w) (hsp : SrcSpans L P hs)
    (ι : LambdaField →+* LaurentSeries KK)
    (hχ : ι (borderChi (mulMat w jtSeries) (hs ▸ Prof.properPaddedInverse P) 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK)) :
    ι (L 0 (Fin.last w)) =
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C (1 : KK)) := by
  obtain ⟨n', PS, hsF, hL, hS⟩ := hsp
  rw [hL, fullPadded_corner_window PS hsF, hS]
  have hχ' : ι (coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK) := by
    rw [← borderChi_eq_coeff]; exact hχ
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  rw [map_inv₀, hχ', h1, mul_one]
  have h2 : (HahnSeries.single (1 : ℤ) (1 : KK))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : KK) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp
  rw [h2]
  simp

theorem srcSpans_corner_value {w : ℕ}
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {n : ℕ} (P : Profile n)
    (hs : Prof.span P = w) (hsp : SrcSpans L P hs) :
    L 0 (Fin.last w) = (coeff w (valueV w (hs ▸ Prof.properPaddedInverse P) jtSeries))⁻¹ := by
  obtain ⟨n', PS, hsF, hL, hS⟩ := hsp
  rw [hL, fullPadded_corner_window PS hsF, hS]

theorem omit_corner {m a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (w + 1)) ∉ winSel a w hw C)
    (ι : LambdaField →+* LaurentSeries KK) :
    ι (blk L a a (w + 1) 0 (Fin.last w)) =
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (PowerSeries.C (0 : KK)) := by
  rw [corner_zero_of_omit hw hL h0, map_zero, map_zero, map_zero, mul_zero]

end SkewRestorationClock.Operators
