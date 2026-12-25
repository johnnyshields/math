/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.PrivateSpanArrays
import SkewExistenceAyb.History.Window

/-!
# `subsec:lag-row`: the window at `D = s` on the normalized arrays

The induction through `eq:charged-window` with the private legs settled by the arrays.  Only the
charges of the grid legs remain to be tested.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- The post coefficient of the leg `I` at cost `u`, zero through `γ`. -/
noncomputable def postOnly (X : ℕ → ℕ → HField) (R s γ u I : ℕ) : HField :=
  if γ < u then postCoeff X R s u I else 0

private theorem sum_postOnly {R s γ v I : ℕ} (g : ℕ → HField) :
    ∑ u ∈ Ioc γ v, postOnly X R s γ u I * g u = ∑ u ∈ Ioc γ v, postCoeff X R s u I * g u :=
  sum_congr rfl fun u hu => by rw [postOnly, ite_eq_left (mem_Ioc.1 hu).1]

/-- **The charged window on the arrays.**  `rows` and `low` are those of
`privateSpan_of_arrays` through the window; `before` says a counted leg below the first counted
cost meets only posts with a grid mate; `grid_legs` is the test still to be proved.  All counted
charges then vanish through the window. -/
theorem window_zero_of_arrays (H : ArrayFacts N m n (ent h.xM) X Y)
    {R s γ e κ g : ℕ} [NeZero s] (large : 5 ≤ R) (γs : γ < s) (es : e < s) (gs : g ∣ s)
    (gκ : g ∣ κ) (sum_le : κ + g ≤ s) (γκ : γ < κ)
    (NR : N = R * s + γ) (nN : n + e = N)
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (rows : ∀ I J, ¬s ∣ I → I < s + κ → R * s + γ < I + J → I + J < R * s + (κ + g) → X I J = 0)
    (low : ∀ I J, ¬s ∣ I → I ≤ N → R * s + γ < I + J → I + J ≤ R * s + κ → X I J ≠ 0 →
      s ∣ J ∨ (I + J = R * s + κ ∧ g ∣ I))
    (f : ℕ → ZMod s → HField)
    (cycle : ∀ j < κ + g, ∀ x : ℤ, min 0 ((j : ℤ) - e) ≤ x → x ≤ max (N : ℤ) (n + j) →
      cycleY Y n j x = f j x)
    (S : Finset ℕ) (S_le : ∀ I ∈ S, I ≤ N) (hg : g = (S.gcd id).gcd s)
    (counted : ∀ I ∈ S, ∃ J ∈ S, I + J = R * s + κ ∧ postOnly X R s γ κ I ≠ 0 ∧
      postOnly X R s γ κ J ≠ 0)
    (before : ∀ I ∈ S, ∀ u < κ, postOnly X R s γ u I ≠ 0 → (I : ZMod s) = u)
    (grid_legs : ∀ β < g,
      (∀ I ∈ S, ∀ v < κ + β, ∀ x,
        ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0) →
      ∀ I ∈ S, s ∣ I → ∀ x, cycleCharge (postCoeff X R s) f γ (κ + β) I x = 0) :
    ∀ I ∈ S, ∀ v < κ + g, ∀ x,
      ∑ u ∈ Ioc γ v, postCoeff X R s u I * (f (v - u) x - f (v - u) (x + I - u)) = 0 := by
  have result := window_zero (postOnly X R s γ) f S (R := R) (γ := γ) (κ := κ) hg
    (fun u uγ I => ite_eq_right (by omega)) counted before (fun β βg per I hI priv x => ?_)
    (fun β βg prev I hI grid_I x => ?_)
  · intro I hI v vg x
    rw [← sum_postOnly (γ := γ)]
    exact result I hI v vg x
  · rw [sum_postOnly (γ := γ)]
    have P := privateSpan_of_arrays H large γs es gs gκ sum_le γκ βg NR nN grid
      (fun I J pI Il above upto => rows I J pI Il above (by omega)) low f per
      (fun j jv x lo hi => cycle j (by omega) x lo hi)
    exact P.private_charge_zero priv (NR ▸ S_le I hI) x
  · rw [sum_postOnly (γ := γ)]
    refine grid_legs β βg (fun J hJ v vκ y => ?_) I hI grid_I x
    rw [← sum_postOnly (γ := γ)]
    exact prev J hJ v vκ y

end SkewExistenceAyb.History
