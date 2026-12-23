/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.SpanHeadMain
import SkewRestorationClock.Operators.SourceBlock
import SkewRestorationClock.Cell.PairN17

/-!
# The corner of a spanning window block has a simple pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): the upper corner of a spanning head is `1/χ_C`, which has a simple
pole at the prime `χ_C`.

`exists_pole_expansion_any` (`SpanHeadMain`) gives, for every profile `P` with any number of rows,
an expansion `ι` at the pole coordinate of the top letter `h_w`, `w = span P` (the full `hι` of
`PoleRegular`), with `ι(χ_P) = T`, `χ_P` the Schur complement `borderChi`.  Here the corner
`L[0, w]` of the full padded inverse of the window block `hs ▸ fullPaddedInverse P` is `χ_P⁻¹`
(`fullPadded_corner_window`), so `ι(corner) = T⁻¹` exactly (`exists_corner_expansion`).

The hypotheses of the statement are `0 < w` and `span P = w` only.  The leading coefficient of the
Schur function in `h_w` is `±` the proper determinant, which is nonzero and free of `h_w` for every
profile, so there is no profile for which the expansion fails to exist.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon HahnSeries

/-- **The corner of the window block of a profile of span `w` is `T⁻¹`** at the pole coordinate of
`h_w`, for an expansion with the full `hι`. -/
theorem exists_corner_expansion {w : ℕ} (hw0 : 0 < w) {n : ℕ} (P : Profile n)
    (hs : Prof.span P = w) :
    ∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p) ∧
      ι ((hs ▸ Prof.fullPaddedInverse P) 0 (Fin.last w)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) := by
  subst hs
  obtain ⟨c, ι, hι, hχ⟩ := exists_pole_expansion_any P
  refine ⟨c, ι, hι, ?_⟩
  show ι (Prof.fullPaddedInverse P 0 (Fin.last (Prof.span P))) = _
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  rw [fullPadded_corner, map_inv₀, ← borderChi_eq_coeff, hχ, h1, mul_one]
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [HahnSeries.single_mul_single]
  simp

end SkewRestorationClock.Operators

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **Instances at the `N = 17` pair**: the corner of the full window block of `n17Mate` and of
`n17Partner` (span `17`, pole of `h_{17}`) is `T⁻¹` for an expansion with the full `hι`. -/
theorem n17_corner_expansion :
    (∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨17, by norm_num⟩ c p) ∧
      ι ((n17Mate_span ▸ Prof.fullPaddedInverse n17Mate) 0 (Fin.last 17)) =
        HahnSeries.single (-1 : ℤ) (1 : KK)) ∧
    (∃ (c : KK) (ι : LambdaField →+* LaurentSeries KK),
      (∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨17, by norm_num⟩ c p) ∧
      ι ((n17Partner_span ▸ Prof.fullPaddedInverse n17Partner) 0 (Fin.last 17)) =
        HahnSeries.single (-1 : ℤ) (1 : KK)) :=
  ⟨exists_corner_expansion (by norm_num) n17Mate n17Mate_span,
    exists_corner_expansion (by norm_num) n17Partner n17Partner_span⟩

end SkewRestorationClock.Cell
