/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.TripleStep
import SkewRibbonCuts.Finest
import SkewRibbonCuts.Lift

/-!
# Equal restrictions at different starts

The prefix comparison preceding `ex:clips` in `sec:sampling` of
`shields-2026-skew-ribbon-cuts.tex`. Fixing one arm leaves an exchange on a smaller
total. The two outside clips correspond to offsets zero and the fixed middle weight.
-/
namespace SkewRibbonCuts
open SkewRibbonCoarsenings Exchange

lemma window_partition (d n : ℕ) (F : Finset ℕ) (T : ℕ) :
    IsPartitionThrough (windowFam d n F) T := fun t _ =>
  ⟨fun a _ => windowFam.refl t a,fun _ _ _ _ h => h.symm,fun _ _ _ _ _ _ h g => h.trans g⟩

lemma window_coherent (d n : ℕ) (F : Finset ℕ) (T : ℕ) :
    CoherentThrough (windowFam d n F) T := by
  intro s _ t _ h a _ b _ hab k hk i hi
  rw [add_assoc,add_assoc]
  exact hab _ (by omega)

/-- A fixed arm can be put before, after or between the two moving clips. -/
theorem exchange_clips {n t d : ℕ} {P Q F : Finset ℕ} {M : Multiset ℕ}
    (h : PositionHyp n P Q) (ht : t < n) (hs : M.sum < t)
    (hb : BalancedThrough n P Q (windowFam d n F) (t - 1)) (x : Pairs P Q M) :
    ∀ r ≤ t - M.sum, windowFam d n F t (x.val.1.sum + r)
      ((exchange P Q M x).val.1.sum + r) := by
  intro r hr
  have hlo := sum_le (mem_pairs.mpr x.property)
  have hhi := sum_le (mem_pairs.mpr (exchange P Q M x).property)
  have hpath := finest_le_of_balanced h.hP h.hQ h.hG (by omega : t-1 < n)
    (window_partition d n F _) (window_coherent d n F _) hb M.sum (by omega) _ hlo _ hhi
    (exchange_component x)
  exact window_coherent d n F t _ hs.le t le_rfl hs.le _ hlo _ hhi hpath r hr

end SkewRibbonCuts
