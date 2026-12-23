/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulInj
import SkewRestorationBash.Exit.SingleCondensation

/-!
# The cleared response of a head is the cleared residue

The response of a head in the context `K = U ⋆ Y ⋆ W` is `0` for absence, `ε s_K / κ_K` for a
genuine unit and `ε s_{K⋆B} / (κ_K s_B)` for a positive head `B`.  After clearing the pole of
`κ_K = g^m u κ_W`, complete condensation at the block `Y` of whole `g` identifies the residue of
each case with the prefactor times `0`, `s̄_Q` or `Θ B`.
-/

namespace SkewRestorationBash

namespace Faithful

variable {R F β : Type*} [CommRing R] [Field F]

/-- The cleared response `g^m Ψ_K` of a head, with the pole already cancelled: `d = u κ_W`. -/
def clearedResponse (bar : R →+* F) (ε : F) (d sK : R) (sKB sB : β → R) : Head β → F
  | Head.absent => 0
  | Head.unit => ε * bar sK / bar d
  | Head.pos B => ε * bar (sKB B) / (bar d * bar (sB B))

/-- Wiring: the cleared response of every head equals `clearedResidue` with the prefactor
`ε s̄_P / \overline{κ_Y u κ_W}`, the unit value `s̄_Q`, and `Θ B = \overline{s_{Q⋆B}} / \overline{s_B}`. -/
theorem clearedResponse_eq_clearedResidue (bar : R →+* F) {g : R}
    (hker : ∀ x, bar x = 0 ↔ g ∣ x) (ε : F) {u κW κY sP sQ sK sZ₀ : R}
    (sKB sB sQB sZ : β → R)
    (hDJ : ∀ B, κY * sKB B = sP * sQB B - g * sZ B)
    (hDJ₁ : κY * sK = sP * sQ - g * sZ₀)
    (hκY : ¬ g ∣ κY) (hu : ¬ g ∣ u) (hκW : ¬ g ∣ κW) (hB : ∀ B, ¬ g ∣ sB B) (h : Head β) :
    clearedResponse bar ε (u * κW) sK sKB sB h =
      clearedResidue (ε * bar sP / bar (κY * u * κW)) (bar sQ)
        (fun B => bar (sQB B) / bar (sB B)) h := by
  cases h with
  | absent => simp [clearedResponse, clearedResidue]
  | unit =>
    have := PeriodBand.cleared_residue_formula bar hker ε (sB := 1) (sQB := sQ) (sZ := sZ₀) hDJ₁ hκY hu hκW
      (fun h => by
        have : bar 1 = 0 := (hker _).mpr h
        simp at this)
    simpa [clearedResponse, clearedResidue] using this
  | pos B =>
    exact PeriodBand.cleared_residue_formula bar hker ε (hDJ B) hκY hu hκW (hB B)

/-- `Θ B` is nonzero as soon as neither `s_{Q⋆B}` nor `s_B` is a multiple of `g`. -/
theorem theta_ne_zero (bar : R →+* F) {g : R} (hker : ∀ x, bar x = 0 ↔ g ∣ x) {sQB sB : R}
    (h1 : ¬ g ∣ sQB) (h2 : ¬ g ∣ sB) : bar sQB / bar sB ≠ 0 :=
  div_ne_zero (fun e => h1 ((hker _).mp e)) (fun e => h2 ((hker _).mp e))

end Faithful

end SkewRestorationBash
