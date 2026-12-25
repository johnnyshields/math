/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Box
import SkewExistenceAyb.FullDiagonal.FullPeriod

/-!
# The projected period of `subsec:no-drop`

`shields-2026-skew-existence-ayb.tex`, `subsec:no-drop`, `eq:projected-gcd`, at a lag `Q ≥ 2p`.
The lists on the box of the first total satisfy `TopLists` with `N = m`, so the full period of
`sec:top` applies to them with no change of normalization.
-/

namespace SkewExistenceAyb.Induction

open SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal

/-- The exponents of `eq:projected-gcd`: those of the nonzero entries of `W` in the box of side
`m`, of cost strictly between `0` and `p`, with both exponents above `p`. -/
def projectedExponents (W : ℕ → ℕ → HField) (m p : ℕ) : Set ℤ :=
  {e | ∃ I J : ℕ, I ≤ m ∧ J ≤ m ∧ m < I + J ∧ I + J < m + p ∧ p < I ∧ p < J ∧ W I J ≠ 0 ∧
    (e = I ∨ e = J)}

/-- **The projected period** `eq:projected-gcd` at `Q ≥ 2p`.  The gcd `E` of `p` and the projected
exponents satisfies `d ∣ E ∣ p` and `2E ≤ Q`; the projected carrier is on the `E`-grid below cost
`p`, so it vanishes at costs below `E`; and every `y^v`, `0 < v < E`, has period `E` on its fitted
range, off `E ℤ` when `v = m - n`. -/
theorem noDrop_projected_period {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {m n Q p d : ℕ} {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) Q G (boxX X' m φ) (boxY Y' m φ (m - n)))
    (hQ : 2 * p ≤ Q) :
    ∃ E : ℕ, 0 < E ∧
      AddSubgroup.closure (insert (p : ℤ) (projectedExponents (substXY φ X') m p)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      d ∣ E ∧ E ∣ p ∧ 2 * E ≤ Q ∧
      (∀ I J, I ≤ m → J ≤ m → m < I + J → I + J < m + p → substXY φ X' I J ≠ 0 →
        E ∣ I ∧ E ∣ J) ∧
      (∀ I J, I ≤ m → J ≤ m → m < I + J → I + J < m + E → substXY φ X' I J = 0) ∧
      ∀ v : ℕ, 0 < v → v < E → ∀ i : ℤ, (v = m - n → ¬(E : ℤ) ∣ i) → 0 ≤ i → i + E ≤ m →
        i + E ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + E) = boxY Y' m φ (m - n) v i := by
  have hp : 0 < p := by exact_mod_cast T.p_pos
  have hqp : (Q : ℤ) ≠ p := by omega
  have entry : ∀ I J : ℕ, I ≤ m → J ≤ m → m < I + J →
      boxX X' m φ (I + J - m) ((m : ℤ) - I) = substXY φ X' I J := fun I J hI hJ h => by
    rw [boxX, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - I)).toNat = I by omega,
      show ((m : ℤ) - I + ((I + J - m : ℕ) : ℤ)).toNat = J by omega]
  -- the support of the lists puts both exponents above `p`
  have large : ∀ I J : ℕ, I ≤ m → J ≤ m → m < I + J → substXY φ X' I J ≠ 0 → p < I ∧ p < J := by
    intro I J hI hJ h hx
    rw [← entry I J hI hJ h] at hx
    have := T.x_supp _ _ hx
    omega
  have counted : countedExponents (boxX X' m φ) (m : ℤ) p Q =
      projectedExponents (substXY φ X') m p := by
    ext e
    constructor
    · rintro ⟨u, i, hu0, hup, hx, -, he⟩
      have hbox : 0 ≤ i ∧ i ≤ m ∧ i + u ≤ m := by
        by_contra c
        exact hx (ite_eq_right c)
      obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = m - i := ⟨((m : ℤ) - i).toNat, by omega⟩
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = i + u := ⟨(i + u).toNat, by omega⟩
      have hne : substXY φ X' I J ≠ 0 := by
        rw [← entry I J (by omega) (by omega) (by omega),
          show I + J - m = u by omega, show (m : ℤ) - I = i by omega]
        exact hx
      have := large I J (by omega) (by omega) (by omega) hne
      exact ⟨I, J, by omega, by omega, by omega, by omega, this.1, this.2, hne, by omega⟩
    · rintro ⟨I, J, hI, hJ, h, hc, -, -, hne, he⟩
      refine ⟨I + J - m, (m : ℤ) - I, by omega, by omega, ?_, fun c => absurd c hqp, by omega⟩
      rwa [entry I J hI hJ h]
  obtain ⟨E, hE0, hE, hdE, hEp, h2E, per⟩ := full_period T hqp
  rw [counted] at hE
  lift E to ℕ using hE0.le
  have hE0' : 0 < E := by exact_mod_cast hE0
  have hEp' : E ∣ p := by exact_mod_cast hEp
  have hEm : E ∣ m := hEp'.trans (by exact_mod_cast T.p_dvd_N)
  have grid : ∀ I J, I ≤ m → J ≤ m → m < I + J → I + J < m + p → substXY φ X' I J ≠ 0 →
      E ∣ I ∧ E ∣ J := by
    intro I J hI hJ h hc hne
    have big := large I J hI hJ h hne
    have mem : ∀ e : ℕ, (e = I ∨ e = J) → E ∣ e := fun e he => by
      have : (e : ℤ) ∈ AddSubgroup.zmultiples (E : ℤ) :=
        hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _
          ⟨I, J, hI, hJ, h, hc, big.1, big.2, hne, by omega⟩)
      exact_mod_cast Int.mem_zmultiples_iff.1 this
    exact ⟨mem I (Or.inl rfl), mem J (Or.inr rfl)⟩
  refine ⟨E, hE0', hE, by exact_mod_cast hdE, hEp', by omega, grid, ?_, ?_⟩
  · intro I J hI hJ h hc
    by_contra hne
    have hEle : E ≤ p := Nat.le_of_dvd hp hEp'
    have g := grid I J hI hJ h (by omega) hne
    have := Nat.le_of_dvd (by omega : 0 < I + J - m) (Nat.dvd_sub (g.1.add g.2) hEm)
    omega
  · intro v hv0 hvE i hi hi0 hiN hiH
    exact per v hv0 (by exact_mod_cast hvE) i (fun h => hi (by exact_mod_cast h)) hi0 hiN hiH

end SkewExistenceAyb.Induction
