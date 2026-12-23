/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CompCutsStrip.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Probes.MotionStrip
import SkewRestorationClock.Probes.CompEdgeBlock

/-!
# The compensated cuts and `eq:edge` from the strip restrictions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) with «Inputs of a marked strip» (`lem:strip`): "Every nongrid row of `P` below
`mp` agrees with the corresponding strip row and sees no input beyond its band.  The same row bound holds
for `𝒦`.  A column of `𝒦` of phase other than `w` whose reflected row lies below `mp` has no output in an
earlier band."

* `StripColsPriv`: the column bound for the private columns of a band in the reflected bands, which
  start at `q p + w + 1`: a column `q p + φ` with `φ > w` has no entry in the rows `k ≤ q p + w`, the
  head rows of its own band included.  This is the reflection of the row bound of the turned reading
  (`stripColsPriv_of_turn`); it is stronger than `Grid.StripBounds.colK` (`k < q p`) by the head rows.
* `compCuts_of_strip`: `Operators.CompCuts` on the private windows `I_i`, `I_{i+1}` from `StripRows` and
  `StripColsPriv` of `K = P N`.
* `edge_block_of_strip`: `eq:edge` between `I_i` and `I_{i+1}` from `StripRows`, `StripPeriodic`,
  `StripColsPriv`, the vanishing first row of `P` and a unit `N`.
-/

namespace SkewRestorationClock.Operators

open Matrix Finset PowerSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K] {m : ℕ}

/-- The column bound of `lem:strip` for private columns in the reflected bands: a column `q p + φ`,
`φ > w`, whose reflected row lies below `M p` has no entry in the rows `k ≤ q p + w`. -/
def StripColsPriv (Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w M : ℕ) : Prop :=
  ∀ k l, m - l < M * p → w < l % p → k ≤ l / p * p + w → ext Kmat k l = 0

/-- **The private-column bound is the reflection of the row bound of the turned reading.** -/
theorem stripColsPriv_of_turn (Kmat Ktr : Matrix (Fin (m + 1)) (Fin (m + 1)) K) {p w M : ℕ}
    (hp : 0 < p) (hm : m = M * p + w) (hw : w < p)
    (hrefl : ∀ k l, k ≤ m → l ≤ m → ext Ktr k l = ext Kmat (m - l) (m - k))
    (H : StripRows Ktr p M) : StripColsPriv Kmat p w M := by
  intro k l hl hphase hk
  by_cases hlm : l ≤ m
  swap
  · exact ext_of_ge_right _ (by omega) _
  by_cases hkm : k ≤ m
  swap
  · exact ext_of_ge_left _ (by omega) _
  have hr := hrefl (m - l) (m - k) (by omega) (by omega)
  rw [show m - (m - k) = k by omega, show m - (m - l) = l by omega] at hr
  rw [← hr]
  obtain ⟨q, hq⟩ : ∃ q, q = l / p := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = l % p := ⟨_, rfl⟩
  have hlφ : l = q * p + φ := by rw [hq, hφ]; exact (Nat.div_add_mod' l p).symm
  have hφp : φ < p := by rw [hφ]; exact Nat.mod_lt _ hp
  have hqM : q + 1 ≤ M := by
    by_contra hcon
    have : M * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨d, hd⟩ : ∃ d, M = q + 1 + d := ⟨M - (q + 1), by omega⟩
  have e1 : (q + 1 + d) * p = q * p + p + d * p := by ring
  have hml : m - l = d * p + (p + w - φ) := by
    subst hd
    omega
  have hk' : k ≤ q * p + w := by rw [hq]; exact hk
  rw [hml]
  refine H.band_zero hp (by omega) (by omega) (by omega) ?_
  have e2 : (d + 1) * p = d * p + p := by ring
  omega

/-- **`CompCuts` on the private windows `I_i`, `I_{i+1}` from the strip restrictions.** -/
theorem compCuts_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n : K⟦X⟧) {p w M i : ℕ}
    (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 2 ≤ M)
    (H1 : StripRows P p M) (hK : StripColsPriv (P * mulMat m n) p w M) :
    CompCuts P n p (p - (w + 1)) (i * p + (w + 1)) := by
  have hip : (i + 1) * p = i * p + p := by ring
  have hip3 : (i + 1 + 1) * p = i * p + p + p := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + i' = i * p + (w + 1 + i') by ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro i' k hi' hk
    rw [show i * p + (w + 1) + p + i' = (i + 1) * p + (w + 1 + i') by rw [hip]; ring]
    exact H1.band_zero hp (by omega) (by omega) (by omega) (by omega)
  · intro k l hal hlt hk
    obtain ⟨e, he⟩ : ∃ e, l = i * p + e := ⟨l - i * p, by omega⟩
    have hmod : l % p = e := by
      rw [he, Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hdiv : l / p = i := by
      rw [he, Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
    refine hK k l (by omega) (by omega) ?_
    rw [hdiv]; omega

/-- **`eq:edge` between the private windows `I_i` and `I_{i+1}` from the strip restrictions.** -/
theorem edge_block_of_strip (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (n u : K⟦X⟧)
    {p w M i : ℕ} (hp : 0 < p) (hw : w + 1 ≤ p) (hm : m = M * p + w) (hi : i + 2 ≤ M)
    (H1 : StripRows P p M) (H2 : StripPeriodicFrom P p M p)
    (hK : StripColsPriv (P * mulMat m n) p w M) (hrow0 : ∀ l, ext P 0 l = 0) (hn : constantCoeff n ≠ 0) :
    blk (motionExpr P u p) (i * p + (w + 1) + p) (i * p + (w + 1)) (p - (w + 1)) =
      blk P (i * p + (w + 1) + p) (i * p + (w + 1) + p) (p - (w + 1)) * Tmat u (p - (w + 1)) *
          (1 - blk P (i * p + (w + 1)) (i * p + (w + 1)) (p - (w + 1))) +
        Zmat P u p (p - (w + 1)) * blk P (i * p + (w + 1)) (i * p + (w + 1)) (p - (w + 1)) -
        blk P (i * p + (w + 1) + p) (i * p + (w + 1) + p) (p - (w + 1)) *
          Zmat P u p (p - (w + 1)) := by
  have hip3 : (i + 1 + 1) * p = i * p + p + p := by ring
  have hM1 : (i + 2) * p ≤ M * p := Nat.mul_le_mul_right p hi
  have hip2 : (i + 2) * p = i * p + p + p := by ring
  exact edge_block_of_comp P n u (compCuts_of_strip P n hp hw hm hi H1 hK) hn
    (drive_start P u hp H1 (by omega) hrow0) (by omega)
    (motionRowsLocal_of_strip P u hp hw H1 H2 (by omega) hi hrow0)

end SkewRestorationClock.Operators
