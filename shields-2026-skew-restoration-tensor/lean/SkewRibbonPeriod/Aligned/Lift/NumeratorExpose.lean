-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorExpose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorExpose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorExpose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorPrime

/-!
# The chain numerators with their profiles exposed

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): the three
shapes of a chain numerator, each a sign times the Schur function of the explicit skip profile of
the proper matrix, with its proper corner prime to the selected prime.

`first_numerator_data`, `mid_numerator_data` and `last_numerator_data` restate the three cases of
`chain_numerators_prime`, with the profile `Pr` and its list equations in the conclusion.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **The first numerator.** -/
theorem first_numerator_data {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q)
    (L : List (ℕ × ℕ)) (hdisj : Chain.Disjoint L)
    (hQL : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2)
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L)
    {s' e' : Fin n} (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e')
    (hmem : ((s' : ℕ) + 1, (e' : ℕ) - s' + 1) ∈ L)
    (hz : ∀ z ∈ L, z = ((s' : ℕ) + 1, (e' : ℕ) - s' + 1) ∨ (s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) ≤ z.1) :
    ∃ (Pr : Profile e') (ε : ℤˣ),
      (∀ i : Fin (e' + 1), Pr.xi i =
        xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) ∧
      (∀ i : Fin (e' + 1), Pr.zeta i =
        zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) ∧
      Chain.win (Chain.moved L (jtFun P)) 0 0 ((s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) - 1 - 0) =
        ((ε : ℤ) : Lambda) * Pr.schur ∧
      ¬ Q ∣ betaDet (fun i : Fin e' => Pr.xi i.succ) (fun i : Fin e' => Pr.zeta i.castSucc) := by
  have hle' := hb'.le
  have he' := e'.2
  have hdiv' : Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 1) s' ((e' : ℕ) - s' + 1) := by
    simpa using hQL _ hmem
  obtain ⟨ε, hε⟩ := Chain.win_moved_first L hdisj (jtFun P) (o := 0) hmem
    (by simp only; omega) hz
  obtain ⟨Pr, h1, h2, hPr⟩ := first_numerator_profile P hb'
  refine ⟨Pr, ε, h1, h2, ?_, ?_⟩
  · rw [hε, hPr]
    congr 1
    refine det_of_congr (by simp only; omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
      (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
    unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
  · rw [betaDet_skip P Pr ((s' : ℕ) + 1) 0 ((e' : ℕ) + 1) 0 _
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
      h1 h2]
    refine corner_first P hb' hQ ?_ (not_dvd_block_corner P hb' hQ hdiv')
    refine not_dvd_reg P hQ _ hcomp (a := 0) (m := s') (by omega)
      (fun i j hj _ => absurd hj (by omega)) (by simpa using hb'.top) fun z hzL => ?_
    have hz1 := (hdisj.1 z hzL).1
    rcases hz z hzL with h | h
    · subst h; (try simp only); omega
    · (try simp only at h ⊢); omega

/-- **A middle numerator.** -/
theorem mid_numerator_data {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q)
    (L : List (ℕ × ℕ)) (hdisj : Chain.Disjoint L)
    (hQL : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2)
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L)
    {s e s' e' : Fin n} (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    (hx : ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) (hy : ((s' : ℕ) + 1, (e' : ℕ) - s' + 1) ∈ L)
    (hz : ∀ z ∈ L, z = ((s : ℕ) + 1, (e : ℕ) - s + 1) ∨
          z = ((s' : ℕ) + 1, (e' : ℕ) - s' + 1) ∨ z.1 + z.2 ≤ (s : ℕ) + 1 ∨
          (s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) ≤ z.1) :
    ∃ (Pr : Profile (e' - s - 1)) (ε : ℤˣ),
      (∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
        xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1))) ∧
      (∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
        zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1))) ∧
      Chain.win (Chain.moved L (jtFun P)) ((s : ℕ) + 1) ((s : ℕ) + 1)
          ((s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) - 1 - ((s : ℕ) + 1)) =
        ((ε : ℤ) : Lambda) * Pr.schur ∧
      ¬ Q ∣ betaDet (fun i : Fin (e' - s - 1) => Pr.xi i.succ)
        (fun i : Fin (e' - s - 1) => Pr.zeta i.castSucc) := by
  have hle := hb.le
  have hle' := hb'.le
  have he' := e'.2
  have hdiv : Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
    simpa using hQL _ hx
  have hdiv' : Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 1) s' ((e' : ℕ) - s' + 1) := by
    simpa using hQL _ hy
  obtain ⟨ε, hε⟩ := Chain.win_moved_mid L hdisj (jtFun P) hx hy (by simp only; omega) hz
  obtain ⟨Pr, h1, h2, hPr⟩ := mid_numerator_profile P hb hb' (by omega)
  refine ⟨Pr, ε, h1, h2, ?_, ?_⟩
  · rw [hε, hPr]
    congr 1
    refine det_of_congr (by simp only; omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
      (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
    unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
  · rw [betaDet_skip P Pr ((s' : ℕ) + 1) ((s : ℕ) + 1) e s _
      (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
      h1 h2]
    refine corner_mid P hb hb' (by omega) hQ (not_dvd_block_corner P hb hQ hdiv) ?_
      (not_dvd_block_corner P hb' hQ hdiv')
    refine not_dvd_reg P hQ L hcomp (a := (e : ℕ) + 1) (m := (s' : ℕ) - e - 1) (by omega)
      hb.bot (by rw [show (e : ℕ) + 1 + ((s' : ℕ) - e - 1) = s' by omega]; exact hb'.top)
      fun z hzL => ?_
    have hz1 := (hdisj.1 z hzL).1
    rcases hz z hzL with h | h | h | h
    · subst h; (try simp only); omega
    · subst h; (try simp only); omega
    · (try simp only at h ⊢); omega
    · (try simp only at h ⊢); omega

/-- **The last numerator.** -/
theorem last_numerator_data {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q)
    (L : List (ℕ × ℕ)) (hdisj : Chain.Disjoint L)
    (hQL : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2)
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L)
    {s e : Fin n} (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hx : ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L)
    (hz : ∀ z ∈ L, z = ((s : ℕ) + 1, (e : ℕ) - s + 1) ∨ z.1 + z.2 ≤ (s : ℕ) + 1) :
    ∃ (Pr : Profile (n - s - 1)) (ε : ℤˣ),
      (∀ i : Fin (n - s - 1 + 1), Pr.xi i =
        xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1))) ∧
      (∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
        zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1))) ∧
      Chain.win (Chain.moved L (jtFun P)) ((s : ℕ) + 1) ((s : ℕ) + 1) (n + 1 - ((s : ℕ) + 1)) =
        ((ε : ℤ) : Lambda) * Pr.schur ∧
      ¬ Q ∣ betaDet (fun i : Fin (n - s - 1) => Pr.xi i.succ)
        (fun i : Fin (n - s - 1) => Pr.zeta i.castSucc) := by
  have hle := hb.le
  have he := e.2
  have hdiv : Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
    simpa using hQL _ hx
  obtain ⟨ε, hε⟩ := Chain.win_moved_last L hdisj (jtFun P) (E := n + 1) hx
    (by simp only; omega) hz
  obtain ⟨Pr, h1, h2, hPr⟩ := last_numerator_profile P hb
  refine ⟨Pr, ε, h1, h2, ?_, ?_⟩
  · rw [hε, hPr]
    congr 1
    refine det_of_congr (by simp only; omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
      (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
    unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
  · rw [betaDet_skip P Pr (n + 1) ((s : ℕ) + 1) e s _ (by unfold Chain.skip; split_ifs <;> omega)
      (by unfold Chain.skip; split_ifs <;> omega) h1 h2]
    refine corner_last P hb hQ (not_dvd_block_corner P hb hQ hdiv) ?_
    refine not_dvd_reg P hQ L hcomp (a := (e : ℕ) + 1) (m := n - e - 1) (by omega)
      hb.bot (by rw [show (e : ℕ) + 1 + (n - e - 1) = n by omega]
                 exact fun i j _ hi => absurd hi (by have := i.2; omega)) fun z hzL => ?_
    have hz1 := (hdisj.1 z hzL).1
    rcases hz z hzL with h | h
    · subst h; (try simp only); omega
    · (try simp only at h ⊢); omega

end SkewRibbonPeriod
