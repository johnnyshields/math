/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.FullDiagonal.Caps
import SkewExistenceAyb.OneShort.NoDropProjectedLevels

/-!
# The projected period of `subsec:no-drop` at the lag `Q = p`

`shields-2026-skew-existence-ayb.tex`, `subsec:no-drop`: `eq:projected-gcd` and the stable
divisor, over the lists on the box of the first total.  `eq:projected-gcd` omits the cap entries,
those with an exponent equal to `p`.  With no principal pair its value is `p`.
-/

namespace SkewExistenceAyb.Induction

open SkewExistenceAyb.Top SkewExistenceAyb.FullDiagonal

/-- **The projected and the stable divisors at `Q = p`.**  `E` is the gcd of `eq:projected-gcd`;
below cost `E` only the cap pair survives, and every `y^v`, `0 < v < E`, has period `E` on its
fitted range.  The stable divisor `g` has `d ∣ g ∣ E`, the same periods, and when `g < p` the cap
entries of cost below `g`, hence the whole projected carrier there, vanish. -/
theorem noDrop_projected_firstSite_with_chain {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {m n p d : ℕ} {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) p G (boxX X' m φ) (boxY Y' m φ (m - n))) :
    ∃ E g : ℕ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧ E ∣ p ∧
      AddSubgroup.closure (insert (p : ℤ) (projectedExponents (substXY φ X') m p)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      StablePeriodChain (fun v t => if v = 0 then -G t else
        boxY Y' m φ (m - n) v (t % p)) (m - n : ℕ) d g ∧
      (∀ u : ℕ, 0 < u → u < E → ∀ i : ℤ, boxX X' m φ u i ≠ 0 → i = p - u ∨ i = m - p) ∧
      (∀ v : ℕ, 0 < v → v < E → ∀ i : ℤ, (v = m - n → ¬(E : ℤ) ∣ i) → 0 ≤ i → i + E ≤ m →
        i + E ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + E) = boxY Y' m φ (m - n) v i) ∧
      (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = m - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ m →
        i + g ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + g) = boxY Y' m φ (m - n) v i) ∧
      (g < p → ∀ u : ℕ, 0 < u → u < g → ∀ i : ℤ, boxX X' m φ u i = 0) := by
  have hp : 0 < p := by exact_mod_cast T.p_pos
  have hfive := T.five
  -- a counted exponent comes from an entry with both exponents above `p`
  have counted : countedExponents (boxX X' m φ) (m : ℤ) p p ⊆
      projectedExponents (substXY φ X') m p := by
    rintro e ⟨u, i, hu0, hup, hx, hne, he⟩
    obtain ⟨hne1, hne2⟩ := hne rfl
    have hs := T.x_supp u i hx
    have hbox : 0 ≤ i ∧ i ≤ m ∧ i + u ≤ m := by
      by_contra c
      exact hx (ite_eq_right c)
    obtain ⟨I, hI⟩ : ∃ I : ℕ, (I : ℤ) = m - i := ⟨((m : ℤ) - i).toNat, by omega⟩
    obtain ⟨J, hJ⟩ : ∃ J : ℕ, (J : ℤ) = i + u := ⟨(i + u).toNat, by omega⟩
    refine ⟨I, J, by omega, by omega, by omega, by omega, by omega, by omega, ?_, by omega⟩
    rwa [boxX, ite_eq_left hbox, show ((m : ℤ) - i).toNat = I by omega,
      show (i + u).toNat = J by omega] at hx
  -- and every such entry is counted
  have projected : ∀ e ∈ projectedExponents (substXY φ X') m p,
      e ∈ countedExponents (boxX X' m φ) (m : ℤ) p p := by
    rintro e ⟨I, J, hI, hJ, h, hc, hpI, hpJ, hne, he⟩
    refine ⟨I + J - m, (m : ℤ) - I, by omega, by omega, ?_, fun _ => by omega, by omega⟩
    rwa [boxX, ite_eq_left (by omega), show ((m : ℤ) - ((m : ℤ) - I)).toNat = I by omega,
      show ((m : ℤ) - I + ((I + J - m : ℕ) : ℤ)).toNat = J by omega]
  have same := Set.Subset.antisymm counted projected
  -- the measured divisor, in both alternatives
  obtain ⟨E, hE0, hE, hdE, hEp, per⟩ : ∃ E : ℤ, 0 < E ∧
      AddSubgroup.closure (insert (p : ℤ) (countedExponents (boxX X' m φ) (m : ℤ) p p)) =
        AddSubgroup.zmultiples E ∧ (d : ℤ) ∣ E ∧ E ∣ (p : ℤ) ∧
      ∀ v : ℕ, 0 < v → (v : ℤ) < E → ∀ i, ((v : ℤ) = (m - n : ℕ) → ¬E ∣ i) → 0 ≤ i →
        i + E ≤ m → i + E ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + E) = boxY Y' m φ (m - n) v i := by
    by_cases hA : CaseA (boxX X' m φ) (m : ℤ) p p
    · have empty : countedExponents (boxX X' m φ) (m : ℤ) p p = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e ⟨u, i, hu0, hup, hx, hne, _⟩ => ?_
        obtain ⟨h1, h2⟩ := hne rfl
        rcases T.cap_only hA hu0 hup hx with c | c <;> omega
      refine ⟨p, T.p_pos, ?_, T.d_dvd, dvd_rfl, fun v hv0 hv i hi hi0 hiN hiH =>
        (T.caseA_period hA v hv0 hv).1 i hi hi0 hiN hiH⟩
      rw [empty, insert_empty_eq, ← AddSubgroup.zmultiples_eq_closure]
    · obtain ⟨E, hE0, hE, hdE, hEp, -, per⟩ := full_period_anchor T rfl hA
      exact ⟨E, hE0, hE, hdE, hEp, per⟩
  have mem : ∀ e ∈ countedExponents (boxX X' m φ) (m : ℤ) p p, E ∣ e := fun e he =>
    Int.mem_zmultiples_iff.1 (hE ▸ AddSubgroup.subset_closure (Set.mem_insert_of_mem _ he))
  have hcap : ∀ w : ℕ, 0 < w → (w : ℤ) < E → ∀ i, boxX X' m φ w i ≠ 0 →
      i = p - w ∨ i = m - p := by
    intro w hw0 hw i hi
    by_contra hcon
    have hEp' : E ≤ p := Int.le_of_dvd T.p_pos hEp
    have hne : (p : ℤ) = p → (m : ℤ) - i ≠ p ∧ i + w ≠ p := fun _ =>
      ⟨fun c => hcon (Or.inr (by omega)), fun c => hcon (Or.inl (by omega))⟩
    have c1 : (m : ℤ) - i ∈ countedExponents (boxX X' m φ) (m : ℤ) p p :=
      ⟨w, i, hw0, by omega, hi, hne, Or.inl rfl⟩
    have c2 : i + w ∈ countedExponents (boxX X' m φ) (m : ℤ) p p :=
      ⟨w, i, hw0, by omega, hi, hne, Or.inr rfl⟩
    have hw' : E ∣ (w : ℤ) := by
      have := ((mem _ c1).add (mem _ c2)).sub (hEp.trans T.p_dvd_N)
      rwa [show (m : ℤ) - i + (i + w) - m = w by ring] at this
    have := Int.le_of_dvd (by omega) hw'
    omega
  obtain ⟨g, hg0, hdg, hgE, gper, hchain, caps⟩ :=
    stable_of_period_with_chain T.toTopData T.G_least hE0 hdE hEp per
    (fun _ => hcap)
    fun hqp hdp u h0 h => (T.low_grades hqp hdp u h0 (by have := T.H_lt; omega)).2.2.2.2
  lift E to ℕ using hE0.le
  lift g to ℕ using hg0.le
  rw [same] at hE
  refine ⟨E, g, by exact_mod_cast hg0, by exact_mod_cast hdg, by exact_mod_cast hgE,
    by exact_mod_cast hEp, hE, hchain, fun u h0 h => hcap u h0 (by exact_mod_cast h),
    fun v h0 h i hi => per v h0 (by exact_mod_cast h) i fun c => hi (by exact_mod_cast c),
    fun v h0 h i hi => gper v h0 (by exact_mod_cast h) i fun c => hi (by exact_mod_cast c),
    fun hgp u h0 h i => ?_⟩
  by_contra hne
  have hgE' : (g : ℤ) ≤ E := Int.le_of_dvd hE0 hgE
  have c := caps rfl (by exact_mod_cast hgp) u h0 (by exact_mod_cast h)
  rcases hcap u h0 (by omega) i hne with rfl | rfl
  exacts [hne c.1, hne c.2]

/-- The projected and stable divisors, projected from their actual least-shift chain. -/
theorem noDrop_projected_firstSite {X' Y' : ℕ → ℕ → HField} {φ : PowerSeries HField}
    {m n p d : ℕ} {G : ℤ → HField}
    (T : TopLists (m : ℤ) p d ((m - n : ℕ) : ℤ) p G (boxX X' m φ) (boxY Y' m φ (m - n))) :
    ∃ E g : ℕ, 0 < g ∧ d ∣ g ∧ g ∣ E ∧ E ∣ p ∧
      AddSubgroup.closure (insert (p : ℤ) (projectedExponents (substXY φ X') m p)) =
        AddSubgroup.zmultiples (E : ℤ) ∧
      (∀ u : ℕ, 0 < u → u < E → ∀ i : ℤ, boxX X' m φ u i ≠ 0 → i = p - u ∨ i = m - p) ∧
      (∀ v : ℕ, 0 < v → v < E → ∀ i : ℤ, (v = m - n → ¬(E : ℤ) ∣ i) → 0 ≤ i → i + E ≤ m →
        i + E ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + E) = boxY Y' m φ (m - n) v i) ∧
      (∀ v : ℕ, 0 < v → v < g → ∀ i : ℤ, (v = m - n → ¬(g : ℤ) ∣ i) → 0 ≤ i → i + g ≤ m →
        i + g ≤ m + (m - n : ℕ) - v →
        boxY Y' m φ (m - n) v (i + g) = boxY Y' m φ (m - n) v i) ∧
      (g < p → ∀ u : ℕ, 0 < u → u < g → ∀ i : ℤ, boxX X' m φ u i = 0) := by
  obtain ⟨E, g, g0, dg, gE, Ep, gen, _, caps, per, gper, van⟩ :=
    noDrop_projected_firstSite_with_chain T
  exact ⟨E, g, g0, dg, gE, Ep, gen, caps, per, gper, van⟩

end SkewExistenceAyb.Induction
