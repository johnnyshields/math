/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonFourier.Grid.ColumnDiff
import SkewRibbonFourier.Grid.Joins

/-!
# The common inner factor by the paper's route

Formalizes `shields-2026-skew-ribbon-fourier.tex`, sections `sec:columns` and `sec:joins`
(`lem:column-comparison`, `prop:column-period`, `lem:grid`, `thm:common-inner`).

`common_inner_fourier_unconditional` is `thm:common-inner` with its nonpalindromic clauses, proved
by the argument of the paper: the Fourier orientation (`orientation_of_G_eq`), the column
comparison (`column_diff_constant`), the column period (`column_period`), the stable chain of
divisors (`exists_stable_chain`) and the grid lemma (`lem_grid`) assemble in `Joins`.
No hypothesis enters beyond the ribbons.  Sorry-free.
-/

namespace SkewRibbonFourier

namespace Grid

/-- `thm:common-inner`, with `δ, ζ, ε` nonpalindromic, by the route of the paper. -/
theorem common_inner_fourier_unconditional : CommonInnerNonpalStatement :=
  common_inner_fourier fun _ _ _ _ _ _ hg _ hk0 hkm hRk hmin =>
    column_diff_constant hg hk0 hkm hRk hmin

/-- `prop:column-period`, `eq:cutoff`: for a grid datum with `H ≠ F`, the columns at the nonzero
residues modulo `d` have cyclic period `p = gcd(m, S)` in the row index, and every least
simultaneous period `L` divides `p` and satisfies `R_i = 0` for `1 ≤ i ≤ m - L`, `L ∤ i`. -/
theorem prop_column_period {N d m : ℕ} {F H : Finset ℕ} {bt : ZMod N → ℤ}
    (hg : GridData N d m F H bt) (hne : H ≠ F) :
    ColPeriodic d m F (m.gcd ((Sset N d m F H).gcd id)) ∧
      ∀ L, IsLeast {t | 0 < t ∧ ColPeriodic d m F t} L →
        L ∣ m.gcd ((Sset N d m F H).gcd id) ∧
          ∀ i, 1 ≤ i → i ≤ m - L → ¬ L ∣ i → Rcoef d F H i = 0 :=
  column_period (fun _ hk0 hkm hRk hmin => column_diff_constant hg hk0 hkm hRk hmin)
    (fun _ hi => Sset_supported hg hi) (Sset_nonempty hg hne)
    (fun _ hi => Sset_symm hg hi) (fun _ hi => Sset_no_fixed hg hi)

end Grid

end SkewRibbonFourier
