-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinPhiPos.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinPhiPos.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinPhiPos.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OppDualityPos
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet

/-!
# The outside coordinates of `L.anti` against those of `L`, by position

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the outside numerators of
the antitranspose are the outside denominators of `J` at the same positions, and conversely.  These
are the position maps of the coordinate homomorphism from the coordinate field of `L.anti` to that
of `L` (`oppG` is the opposite direction on numerators).

* `antiPtoG`, `antiGtoP`: the position maps from the outside indices of `L.anti` to those of `L`.
* `antiPtoG_injective`, `antiPtoG_surjective`, `antiGtoP_injective`, `antiGtoP_surjective`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {L : LandingData}

/-- The outside denominator of `L` at the position of an outside numerator of `L.anti`. -/
noncomputable def antiPtoG (hW : L.μ.W.Nonempty)
    (p : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width) : OutsideG L.μ.E L.μ.width :=
  ⟨p.val, Eq.mp (congrArg (fun S : Finset ℤ => p.val ∈ S) (availableRows_anti hW)) p.property⟩

/-- The outside numerator of `L` at the position of an outside denominator of `L.anti`. -/
noncomputable def antiGtoP (hW : L.μ.W.Nonempty)
    (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) : OutsideP L.μ.E L.μ.width :=
  ⟨g.val, Eq.mp (congrArg (fun S : Finset ℤ => g.val ∈ S) (availableCols_anti hW)) g.property⟩

theorem antiPtoG_val (hW : L.μ.W.Nonempty) (p : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width) :
    ((antiPtoG hW p : OutsideG L.μ.E L.μ.width) : ℤ) = p := rfl

theorem antiGtoP_val (hW : L.μ.W.Nonempty) (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) :
    ((antiGtoP hW g : OutsideP L.μ.E L.μ.width) : ℤ) = g := rfl

theorem antiPtoG_injective (hW : L.μ.W.Nonempty) : Function.Injective (antiPtoG hW) :=
  fun a b h => Subtype.ext (by simpa [antiPtoG] using congrArg Subtype.val h)

theorem antiGtoP_injective (hW : L.μ.W.Nonempty) : Function.Injective (antiGtoP hW) :=
  fun a b h => Subtype.ext (by simpa [antiGtoP] using congrArg Subtype.val h)

theorem antiPtoG_surjective (hW : L.μ.W.Nonempty) : Function.Surjective (antiPtoG hW) :=
  fun g => ⟨⟨g.val, Eq.mpr (congrArg (fun S : Finset ℤ => g.val ∈ S) (availableRows_anti hW)) g.property⟩,
    Subtype.ext rfl⟩

theorem antiGtoP_surjective (hW : L.μ.W.Nonempty) : Function.Surjective (antiGtoP hW) :=
  fun p => ⟨⟨p.val, Eq.mpr (congrArg (fun S : Finset ℤ => p.val ∈ S) (availableCols_anti hW)) p.property⟩,
    Subtype.ext rfl⟩

/-- The numerator outside coordinate of `L.anti` at the position of a denominator coordinate of `L`
(the counterpart of `oppG`). -/
noncomputable def oppP (hW : L.μ.W.Nonempty) (g : OutsideG L.μ.E L.μ.width) :
    OutsideP (L.anti hW).μ.E (L.anti hW).μ.width :=
  ⟨g.val, Eq.mpr (congrArg (fun S : Finset ℤ => g.val ∈ S) (availableRows_anti hW)) g.property⟩

theorem oppP_val (hW : L.μ.W.Nonempty) (g : OutsideG L.μ.E L.μ.width) :
    ((oppP hW g : OutsideP (L.anti hW).μ.E (L.anti hW).μ.width) : ℤ) = g := rfl

theorem oppP_injective (hW : L.μ.W.Nonempty) : Function.Injective (oppP hW) :=
  fun a b h => Subtype.ext (by simpa [oppP] using congrArg Subtype.val h)

theorem oppP_surjective (hW : L.μ.W.Nonempty) : Function.Surjective (oppP hW) :=
  fun p => ⟨antiPtoG hW p, Subtype.ext rfl⟩

theorem antiPtoG_oppP (hW : L.μ.W.Nonempty) (g : OutsideG L.μ.E L.μ.width) :
    antiPtoG hW (oppP hW g) = g := Subtype.ext rfl

theorem oppG_antiGtoP (hW : L.μ.W.Nonempty) (g : OutsideG (L.anti hW).μ.E (L.anti hW).μ.width) :
    oppG hW (antiGtoP hW g) = g := Subtype.ext rfl

section Gen

open Classical

/-- **The images of the coordinate homomorphism `CoordField (LandingCoords L.anti) → CoordField
(LandingCoords L)` on the generators**, for the phases `(s, t)` of `L` (the transport
`G†'_a = (-1)^{a-s} P'_a / R_0`, `P†'_a = (-1)^{a-s} G'_a / R_0`, with `R_0 = P'_s` the clock):

* an outside numerator or denominator of `L.anti` goes to the outside denominator or numerator of
  `L` at the same position, with the sign and the factor `1 / R_0`, and the waves likewise at the
  same depth, with the sign of the wave position `(M - a) r + i`;
* the low numerator of `L.anti` at `k` goes to the low denominator of `L` at `k`, except at `k = t`
  (the normalized column, where `G'_t = 1`), which goes to `(-1)^{t-s} / R_0`;
* the low denominator of `L.anti` at `k` goes to the low numerator of `L` at `k`, except at the
  erased column `k = s` (where `G†'_s = 1`), which goes to the unused low denominator of `L` at `t`;
* the returned coefficient `R_m†` goes to `(-1)^{m r} R_m / R_0` for `m ≥ 1`, and `m = 0` stays. -/
noncomputable def phiGen (hW : L.μ.W.Nonempty) (s t : ℕ) (c : LandingCoords (L.anti hW)) :
    CoordField (LandingCoords L) :=
  let X : LandingCoords L → CoordField (LandingCoords L) := landingX L
  let R0 : CoordField (LandingCoords L) := X (.inr (.inr (.inl (.inl s))))
  let ε : ℤ → CoordField (LandingCoords L) := fun a => (-1) ^ ((a - s).natAbs)
  match c with
  | .inl (.inl p) => ε p.val * X (.inl (.inr (antiPtoG hW p))) / R0
  | .inl (.inr g) => ε g.val * X (.inl (.inl (antiGtoP hW g))) / R0
  | .inr (.inl (a, .inl p)) =>
      ε (((L.M : ℤ) - a.val) * L.μ.period.toNat + p.val) *
        X (.inr (.inl (a, .inr (antiPtoG hW p)))) / R0
  | .inr (.inl (a, .inr g)) =>
      ε (((L.M : ℤ) - a.val) * L.μ.period.toNat + g.val) *
        X (.inr (.inl (a, .inl (antiGtoP hW g)))) / R0
  | .inr (.inr (.inl (.inl k))) =>
      if k = t then ε t / R0 else ε k * X (.inr (.inr (.inl (.inr k)))) / R0
  | .inr (.inr (.inl (.inr k))) =>
      if k = s then X (.inr (.inr (.inl (.inr t))))
      else ε k * X (.inr (.inr (.inl (.inl k)))) / R0
  | .inr (.inr (.inr m)) =>
      if m = 0 then X (.inr (.inr (.inr 0)))
      else (-1) ^ (m * L.μ.period.toNat) * X (.inr (.inr (.inr m))) / R0

end Gen

end SkewRibbonRecognition.Comparison
