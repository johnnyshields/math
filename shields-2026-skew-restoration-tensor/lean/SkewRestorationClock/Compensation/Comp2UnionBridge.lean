/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2UnionBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2RotatedSolve
import SkewRestorationClock.Compensation.Comp2RiseSegments
import SkewRestorationClock.Domino.PrivateWalk3

/-!
# The permanent rises of a strip's union walk

`walkW d A B` of the permanent-rise theory is the union walk `unionWalk A B d` of the strip
templates, so the strict positivity of every prefix over a strip (`stripWalk_pos`) supplies the
first-period hypothesis of the rise theory and the existence of the rotated solve `Q_r`.

* `walkW_eq_unionWalk`: the two walks agree;
* `walkW_first_pos_strip`: first-period positivity for the masks of a strip;
* `exists_Qr_inverse_strip`: at a permanent rise `r` of the union walk of a strip, the rotated,
  rise-suppressed section on `q d` positions has a padded inverse.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewGluing Matrix

theorem walkW_eq_unionWalk (d : ℕ) (A B : Finset ℕ) (n : ℕ) :
    walkW d A B n = unionWalk A B d n := by
  rw [walkW_eq, unionWalk_eq]

variable {p : ℕ}

theorem walkW_first_pos_strip (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ}
    (hd : 0 < d) (hdp : d ≤ p) :
    ∀ s, 1 ≤ s → s ≤ d → 1 ≤ walkW d (StripMasks S d).1 (StripMasks S d).2 s := by
  intro s hs _
  rw [walkW_eq_unionWalk]
  have := stripWalk_pos hp S hd hdp s hs
  omega

theorem exists_Qr_inverse_strip (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) {d : ℕ}
    (hd : 0 < d) (hdp : d ≤ p) {r : ℕ}
    (hr : IsRise (walkW d (StripMasks S d).1 (StripMasks S d).2) r) {m q : ℕ} (hq : 1 ≤ q)
    (hqm : q * d ≤ m + 1) :
    ∃ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField,
      IsPaddedInverse (mulMat m jtSeries) L
        (qCols d (StripMasks S d).1 (StripMasks S d).2 m r (q * d))
        (qRows d (StripMasks S d).2 m r (q * d)) :=
  exists_Qr_inverse_period d _ _ hd (walkW_first_pos_strip hp S hd hdp) hr hq hqm

end SkewRestorationClock.Compensation
