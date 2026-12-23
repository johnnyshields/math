/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeHeads

/-!
# From the three-band equation to the paired Riccati equation

`a18local:three-band` states, for the differences `D_i = L_i − R_i` and their native references
`\\bar D_i`,
`D_m T D_t + D_m M_s − M_s D_t = \\bar D_m T \\bar D_t + \\bar D_m \\bar M_s − \\bar M_s \\bar D_t`
with `M_s = M_{D_s e_a}`, `\\bar M_s = M_{\\bar D_s e_a}`.  Writing `D_i = \\bar D_i + 2 X_i` and
`M_s = \\bar M_s + 2 C_s`, this is, after halving, the paired equation `R(X_m, X_t)`, with
connection terms `C_s` that vanish on the tested vectors.  This module does the algebra.
-/

open scoped Matrix

namespace SkewRestorationBash

/-- The three-band equation in terms of the differences from the native references. -/
theorem three_band_to_riccati {R : Type*} [CommRing R] {d : ℕ}
    (T Dbm Dbt Ab Xm Xt Cs : Matrix (Fin d) (Fin d) R)
    (h : (Dbm + 2 • Xm) * T * (Dbt + 2 • Xt) + (Dbm + 2 • Xm) * (Ab + 2 • Cs) -
        (Ab + 2 • Cs) * (Dbt + 2 • Xt) =
      Dbm * T * Dbt + Dbm * Ab - Ab * Dbt) :
    2 • (pairedRiccati (T * Dbt + Ab) (Dbm * T - Ab) T Xm Xt +
      (Dbm * Cs + 2 • (Xm * Cs) - Cs * Dbt - 2 • (Cs * Xt))) = 0 := by
  unfold pairedRiccati
  have h' := sub_eq_zero.mpr h
  rw [← h']
  simp only [two_nsmul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc]
  abel

/-- With the moving connection of the earlier grid annihilating the tested vectors (`C_s = 0`) and
no 2-torsion, the three-band equation is the paired equation `R(X_m, X_t) = 0` with
`K = T \bar D_t + \bar M_s` and `K' = \bar D_m T - \bar M_s`: the adjacent equation of a run,
and, for the first grid of the run, its entrance equation. -/
theorem three_band_edge {R : Type*} [CommRing R] {d : ℕ}
    (h2 : ∀ M : Matrix (Fin d) (Fin d) R, 2 • M = 0 → M = 0)
    (T Dbm Dbt Ab Xm Xt : Matrix (Fin d) (Fin d) R)
    (h : (Dbm + 2 • Xm) * T * (Dbt + 2 • Xt) + (Dbm + 2 • Xm) * Ab - Ab * (Dbt + 2 • Xt) =
      Dbm * T * Dbt + Dbm * Ab - Ab * Dbt) :
    pairedRiccati (T * Dbt + Ab) (Dbm * T - Ab) T Xm Xt = 0 := by
  have hc := three_band_to_riccati T Dbm Dbt Ab Xm Xt 0 (by simpa using h)
  apply h2
  simpa using hc

end SkewRestorationBash
