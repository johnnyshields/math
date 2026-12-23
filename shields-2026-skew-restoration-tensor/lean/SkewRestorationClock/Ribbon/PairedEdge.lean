/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PairedEdge.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.EmptyOverlap
import SkewRestorationClock.Ribbon.Paired

/-!
# From the paired common values to the data of `lem:stationary`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:energy`, `lem:stationary`) from `lem:paired`.

* `opp_of_common`: on windows of the index set, if the paired sum `P^+ + P^-` is common to the
  source and the mate and the source blocks are stationary in each reading, the two mate changes
  are opposite (`hopp` of `Ribbon.stationary_all`).
* `energy_zero_of_common`: the energy expression of an edge, summed over the two readings, equals
  its value on the source (the common value of `eq:energy`), which is zero for stationary source
  blocks; this is the energy field of `EdgeData` and `DriverData`.
* `edgeData_of_common`: `EdgeData` for a mate edge, from opposite changes, the Toeplitz
  multipliers, and the common value of the energy.

The common value itself (the blocks of `∂_f P^+ + ∂_f P^-` are common because `P^+ + P^-` is an
identity in the letters, `Ribbon.common_P_sum` and `Operators.partial_proj`, and the block formula
`Operators.edge_block`) is the hypothesis `hcommon`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open Matrix

variable {K : Type*} [Field K] [IsFormallyReal K] {n : ℕ}

/-- The energy expression of an edge `B → B'` of one reading with multiplier `Z`
(left side of `Operators.energy_identity`). -/
noncomputable def energyExpr (T B B' Z : Matrix (Fin n) (Fin n) K) : K :=
  2 * Matrix.trace (T * (B' * T * (1 - B) + Z * B - B' * Z)) -
    Matrix.trace (T * (B * T * (1 - B))) - Matrix.trace (T * (B' * T * (1 - B')))

omit [IsFormallyReal K] in
/-- **The mate changes are opposite.**  Let `e j` be the window `j` of the index set, and the
block of `P` at the window `j` the submatrix `P[e j, e j]`.  If `P^+ + P^-` is common to the
source `F` and the mate `H`, and each source block is stationary, the two mate changes are
opposite. -/
theorem opp_of_common {m ℓ : ℕ} (PFp PFm PHp PHm : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (hsum : PFp + PFm = PHp + PHm) (e : ℕ → Fin ℓ → Fin (m + 1)) (i : ℕ)
    (hFp : PFp.submatrix (e (i + 1)) (e (i + 1)) = PFp.submatrix (e i) (e i))
    (hFm : PFm.submatrix (e (i + 1)) (e (i + 1)) = PFm.submatrix (e i) (e i)) :
    PHm.submatrix (e (i + 1)) (e (i + 1)) - PHm.submatrix (e i) (e i) =
      -(PHp.submatrix (e (i + 1)) (e (i + 1)) - PHp.submatrix (e i) (e i)) := by
  have h : ∀ j, PHp.submatrix (e j) (e j) + PHm.submatrix (e j) (e j) =
      PFp.submatrix (e j) (e j) + PFm.submatrix (e j) (e j) := by
    intro j
    ext a b
    have := congrFun (congrFun hsum (e j a)) (e j b)
    simp only [Matrix.add_apply, Matrix.submatrix_apply] at this ⊢
    linear_combination (-1 : K) * this
  have h1 := h i
  have h2 := h (i + 1)
  rw [hFp, hFm] at h2
  ext a b
  have h3 := congrFun (congrFun h1 a) b
  have h4 := congrFun (congrFun h2 a) b
  simp only [Matrix.add_apply] at h3 h4
  simp only [Matrix.sub_apply, Matrix.neg_apply]
  linear_combination h4 - h3

omit [IsFormallyReal K] in
/-- **The common value of `eq:energy` vanishes on the mate.**  If the summed energy expression
is common to the source and the mate, the source blocks are stationary and the source multipliers
commute with `T`, the mate's summed energy expression vanishes. -/
theorem energy_zero_of_common (T Bp Bp' Zp Bm Bm' Zm Sp Sm Zsp Zsm : Matrix (Fin n) (Fin n) K)
    (hZsp : T * Zsp = Zsp * T) (hZsm : T * Zsm = Zsm * T)
    (hcommon : energyExpr T Bp Bp' Zp + energyExpr T Bm Bm' Zm =
      energyExpr T Sp Sp Zsp + energyExpr T Sm Sm Zsm) :
    energyExpr T Bp Bp' Zp + energyExpr T Bm Bm' Zm = 0 := by
  have e1 := Operators.energy_identity T Zsp Sp Sp hZsp
  have e2 := Operators.energy_identity T Zsm Sm Sm hZsm
  simp only [sub_self, Matrix.trace_zero, mul_zero, add_zero] at e1 e2
  rw [hcommon]
  unfold energyExpr
  rw [e1, e2]; ring

omit [IsFormallyReal K] in
/-- **`EdgeData` from the paired common values.** -/
theorem edgeData_of_common {v : ℕ} (c : K) (Bp Bp' Bm Bm' Sp Sm Zsp Zsm : Matrix (Fin n) (Fin n) K)
    (Zp Zm : Matrix (Fin n) (Fin n) K) (cp cm : K) (hc : cp - cm = c)
    (hopp : Bm' - Bm = -(Bp' - Bp))
    (hZpl : ∀ a b : Fin n, a < b → Zp a b = 0) (hZpd : ∀ b : Fin n, Zp b b = cp)
    (hZml : ∀ a b : Fin n, a < b → Zm a b = 0) (hZmd : ∀ b : Fin n, Zm b b = cm)
    (hTZp : shiftMat n v * Zp = Zp * shiftMat n v) (hTZm : shiftMat n v * Zm = Zm * shiftMat n v)
    (hZsp : shiftMat n v * Zsp = Zsp * shiftMat n v)
    (hZsm : shiftMat n v * Zsm = Zsm * shiftMat n v)
    (hcommon : energyExpr (shiftMat n v) Bp Bp' Zp + energyExpr (shiftMat n v) Bm Bm' Zm =
      energyExpr (shiftMat n v) Sp Sp Zsp + energyExpr (shiftMat n v) Sm Sm Zsm) :
    EdgeData n v Bp Bp' Bm Bm' c :=
  ⟨hopp, ⟨Zp, Zm, cp, cm, hc, hZpl, hZpd, hZml, hZmd, hTZp, hTZm,
    energy_zero_of_common (shiftMat n v) Bp Bp' Zp Bm Bm' Zm Sp Sm Zsp Zsm hZsp hZsm hcommon⟩⟩

end SkewRestorationClock.Ribbon
