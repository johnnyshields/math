/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RotCast.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2RotData

/-!
# The half-turn boards: blocks, cuts and signatures

The proper board of the half-turn profile is the turn of the proper board
(`properPaddedInverse_rotate`), up to the cast along `Prof.span P.rotate = Prof.span P`.  Blocks, cuts and
initial signatures do not see the cast (`blk_cast`, `isCut_cast`, `readSig_cast`), so the plain board of
`P.rotate` has the blocks of the turned board of `P` and conversely (`blk_rot`, `blk_rot_anti`,
`readSig_rot`, `readSig_rot_anti`, and `blk_rot_mate` for a mate transported along `hm`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing SkewRestorationClock.Words

theorem blk_cast {m m' : ℕ} (e : m' = m) (X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (a a' l : ℕ) : blk (e ▸ X) a a' l = blk X a a' l := by
  subst e; rfl

theorem isCut_cast {m m' : ℕ} (e : m' = m) (X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (q : ℕ) : IsCut (e ▸ X) q ↔ IsCut X q := by
  subst e; exact Iff.rfl

theorem antiT_cast {m m' : ℕ} (e : m' = m) (X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField) :
    antiT (e ▸ X) = e ▸ antiT X := by
  subst e; rfl

theorem cast_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (X : Matrix (Fin (a + 1)) (Fin (a + 1)) LambdaField) :
    h2 ▸ h1 ▸ X = (h1.trans h2) ▸ X := by
  subst h1; subst h2; rfl

theorem readSig_cast {m m' : ℕ} (e : m' = m) (X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (a d : ℕ) : ReadSig (e ▸ X) a d ↔ ReadSig X a d := by
  subst e; exact Iff.rfl

theorem hasPosSig_cast {m m' : ℕ} (e : m' = m) (X : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField)
    (a w : ℕ) : HasPosSig (e ▸ X) a w ↔ HasPosSig X a w := by
  subst e; exact Iff.rfl

section Rot

variable {n : ℕ}

/-- The plain board of the half-turn has the blocks of the turned board. -/
theorem blk_rot (P : Profile n) (a a' l : ℕ) :
    blk (Prof.properPaddedInverse P.rotate) a a' l = blk (antiT (Prof.properPaddedInverse P)) a a' l := by
  rw [← properPaddedInverse_rotate P, blk_cast]

/-- The turned board of the half-turn has the blocks of the plain board. -/
theorem blk_rot_anti (P : Profile n) (a a' l : ℕ) :
    blk (antiT (Prof.properPaddedInverse P.rotate)) a a' l = blk (Prof.properPaddedInverse P) a a' l := by
  have h := properPaddedInverse_rotate P
  have h2 : (SkewRestorationClock.Domino.span_rotate_eq P) ▸ antiT (Prof.properPaddedInverse P.rotate) =
      Prof.properPaddedInverse P := by
    rw [← antiT_cast, h, antiT_antiT]
  rw [← h2, blk_cast]

theorem readSig_rot (P : Profile n) (a d : ℕ) :
    ReadSig (Prof.properPaddedInverse P.rotate) a d ↔ ReadSig (antiT (Prof.properPaddedInverse P)) a d := by
  rw [← properPaddedInverse_rotate P, readSig_cast]

theorem readSig_rot_anti (P : Profile n) (a d : ℕ) :
    ReadSig (antiT (Prof.properPaddedInverse P.rotate)) a d ↔ ReadSig (Prof.properPaddedInverse P) a d := by
  have h := properPaddedInverse_rotate P
  have h2 : (SkewRestorationClock.Domino.span_rotate_eq P) ▸ antiT (Prof.properPaddedInverse P.rotate) =
      Prof.properPaddedInverse P := by
    rw [← antiT_cast, h, antiT_antiT]
  rw [← h2, readSig_cast]

theorem hasPosSig_rot (P : Profile n) (a w : ℕ) :
    HasPosSig (Prof.properPaddedInverse P.rotate) a w ↔ HasPosSig (antiT (Prof.properPaddedInverse P)) a w := by
  rw [← properPaddedInverse_rotate P, hasPosSig_cast]

theorem isCut_rot (P : Profile n) (q : ℕ) :
    IsCut (Prof.properPaddedInverse P.rotate) q ↔ IsCut (antiT (Prof.properPaddedInverse P)) q := by
  rw [← properPaddedInverse_rotate P, isCut_cast]

end Rot

/-- **The mate of the half-turn, transported along the span equalities.** -/
theorem rot_mate_cast {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) (hm' : Prof.span PH.rotate = Prof.span PF.rotate) :
    (SkewRestorationClock.Domino.span_rotate_eq PF) ▸ (hm' ▸ Prof.properPaddedInverse PH.rotate) =
      antiT (hm ▸ Prof.properPaddedInverse PH) := by
  have h1 : (SkewRestorationClock.Domino.span_rotate_eq PF) ▸ (hm' ▸ Prof.properPaddedInverse PH.rotate) =
      hm ▸ ((SkewRestorationClock.Domino.span_rotate_eq PH) ▸ Prof.properPaddedInverse PH.rotate) := by
    rw [cast_trans, cast_trans]
  rw [h1, properPaddedInverse_rotate PH, antiT_cast]

theorem blk_rot_mate {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) (hm' : Prof.span PH.rotate = Prof.span PF.rotate)
    (a a' l : ℕ) :
    blk (hm' ▸ Prof.properPaddedInverse PH.rotate) a a' l =
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) a a' l := by
  have := blk_cast (SkewRestorationClock.Domino.span_rotate_eq PF)
    (hm' ▸ Prof.properPaddedInverse PH.rotate) a a' l
  rw [rot_mate_cast PF PH hm hm'] at this
  exact this.symm

theorem blk_rot_mate_anti {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hm : Prof.span PH = Prof.span PF) (hm' : Prof.span PH.rotate = Prof.span PF.rotate)
    (a a' l : ℕ) :
    blk (antiT (hm' ▸ Prof.properPaddedInverse PH.rotate)) a a' l =
      blk (hm ▸ Prof.properPaddedInverse PH) a a' l := by
  have := blk_cast (SkewRestorationClock.Domino.span_rotate_eq PF)
    (antiT (hm' ▸ Prof.properPaddedInverse PH.rotate)) a a' l
  rw [← antiT_cast, rot_mate_cast PF PH hm hm', antiT_antiT] at this
  exact this.symm

end SkewRestorationClock.Operators
