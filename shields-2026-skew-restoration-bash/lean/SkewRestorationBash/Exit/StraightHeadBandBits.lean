/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBandWordsBC

/-!
# The closed band words of a composite depend only on the coarse bits

For a nonempty legal mark, the closed words of `ω.compose A` on the band `[jp, jp + w]` are
functions of the mark and of the two coarse bits `Xw A j`, `Yw A j`: two grids with the same bits
carry the same band words (`a27geometry:head-table`).
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

theorem band_words_eq_of_bits {ω : MarkedInner} (h : ω.IsLegalNonempty) {s t : ℤ}
    (hphase : ω.IsPhases s t) (hf : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A)
    {j j' x : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ)) (hj' : 0 ≤ j') (hjm' : j' ≤ (span A : ℤ))
    (hx : 0 ≤ x) (hw : x ≤ ω.widthZ) (hX : Xw A j = Xw A j') (hY : Yw A j = Yw A j') :
    Xw (ω.compose A) (j * ω.period + x) = Xw (ω.compose A) (j' * ω.period + x) ∧
      Yw (ω.compose A) (j * ω.period + x) = Yw (ω.compose A) (j' * ω.period + x) := by
  rcases hcase : ω.case with _ | _ | _ | _
  · have a1 := terminal_ordinary_native_band_words h hcase hphase hf hA hj hjm hx hw
    have a2 := terminal_ordinary_native_band_words h hcase hphase hf hA hj' hjm' hx hw
    rw [a1.1, a1.2, a2.1, a2.2, hX, hY]
    exact ⟨rfl, rfl⟩
  · have a1 := terminal_vertical_native_band_words h hcase hphase hf hA hj hjm hx hw
    have a2 := terminal_vertical_native_band_words h hcase hphase hf hA hj' hjm' hx hw
    rw [a1.1, a1.2, a2.1, a2.2, hX, hY]
    exact ⟨rfl, rfl⟩
  · have a1 := terminal_mixed_c_native_band_words h hcase hphase hf hA hj hjm hx hw
    have a2 := terminal_mixed_c_native_band_words h hcase hphase hf hA hj' hjm' hx hw
    rw [a1.1, a1.2, a2.1, a2.2, hX, hY]
    exact ⟨rfl, rfl⟩
  · have a1 := terminal_mixed_native_band_words h hcase hphase hf hA hj hjm hx hw
    have a2 := terminal_mixed_native_band_words h hcase hphase hf hA hj' hjm' hx hw
    rw [a1.1, a1.2, a2.1, a2.2, hX, hY]
    exact ⟨rfl, rfl⟩

end SkewRestorationBash
