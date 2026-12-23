-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorPrime.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorPrime.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorPrime.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorCorner

/-!
# Every numerator of the ordered chain has proper corner prime to the selected prime

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Its proper
corner is a nonzero coefficient-field unit" for each link numerator of the ordered conormal chain.

For an ordered, disjoint, complete list of the blocks of the proper matrix divisible by a prime
`Q`, every numerator of the chain is `ε s_{Pr}` for a profile `Pr` whose complementary minor
(the derivative of `s_{Pr}` at its top label, up to sign) is prime to `Q`
(`chain_numerators_prime`): the regular windows between occurrences contain no block divisible by
`Q`, and the block corners are prime to it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- The numerator conclusion: a signed profile function whose complementary minor is prime to `Q`. -/
def PrimeCornerProfile (Q N : Lambda) : Prop :=
  ∃ (m : ℕ) (Pr : Profile m) (ε : ℤˣ), N = ((ε : ℤ) : Lambda) * Pr.schur ∧
    ¬ Q ∣ betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc)

theorem numerators_after_prime {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q)
    (L : List (ℕ × ℕ)) (hL : BlockList P L) (hdisj : Chain.Disjoint L)
    (hQL : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2)
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) :
    ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ L → (∀ z ∈ L, z ∈ l ∨ z = x ∨ z.1 + z.2 ≤ x.1) →
      l.Pairwise (fun a b => a.1 < b.1) → (∀ y ∈ l, x.1 + x.2 ≤ y.1) → (∀ y ∈ l, y ∈ L) →
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) x.1 (n + 1 - x.1) l,
        PrimeCornerProfile Q N := by
  intro l
  induction l with
  | nil =>
    intro x hx hz _ _ _ N hN
    simp only [Chain.chainList, List.mem_singleton] at hN
    subst hN
    obtain ⟨s, e, hb, rfl⟩ := hL x hx
    have hle := hb.le
    have he := e.2
    have hdiv : Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
      simpa using hQL _ hx
    obtain ⟨ε, hε⟩ := Chain.win_moved_last L hdisj (jtFun P) (E := n + 1) hx
      (by simp only; omega) (fun z hzL => by
        rcases hz z hzL with h | h | h
        · simp at h
        · exact Or.inl h
        · exact Or.inr h)
    obtain ⟨Pr, h1, h2, hPr⟩ := last_numerator_profile P hb
    refine ⟨_, Pr, ε, ?_, ?_⟩
    · rw [hε, hPr]
      congr 1
      refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
          (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
      unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
    · rw [betaDet_skip P Pr (n + 1) ((s : ℕ) + 1) e s _ (by unfold Chain.skip; split_ifs <;> omega)
        (by unfold Chain.skip; split_ifs <;> omega) h1 h2]
      refine corner_last P hb hQ (not_dvd_block_corner P hb hQ hdiv) ?_
      refine not_dvd_reg P hQ L hcomp (a := (e : ℕ) + 1) (m := n - e - 1) (by omega)
        hb.bot (by rw [show (e : ℕ) + 1 + (n - e - 1) = n by omega]
                   exact fun i j _ hi => absurd hi (by have := i.2; omega)) fun z hzL => ?_
      have hz1 := (hdisj.1 z hzL).1
      rcases hz z hzL with h | h | h
      · simp at h
      · subst h; simp only; omega
      · omega
  | cons y l ih =>
    intro x hx hz hpw hafter hsub N hN
    obtain ⟨hy, hpw'⟩ := List.pairwise_cons.mp hpw
    have hyL := hsub y List.mem_cons_self
    have hxy := hafter y List.mem_cons_self
    simp only [Chain.chainList, List.mem_cons] at hN
    have hyz : ∀ z ∈ l, y.1 + y.2 ≤ z.1 := fun z hzl => by
      have hzL := hsub z (List.mem_cons_of_mem _ hzl)
      have hlt := hy z hzl
      rcases hdisj.sep hyL hzL with h | h | h
      · subst h; omega
      · exact h
      · have := (hdisj.1 y hyL).2; omega
    rcases hN with rfl | hN
    · obtain ⟨s, e, hb, rfl⟩ := hL x hx
      obtain ⟨s', e', hb', rfl⟩ := hL y hyL
      have hle := hb.le
      have hle' := hb'.le
      have he' := e'.2
      simp only at hxy
      have hdiv : Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
        simpa using hQL _ hx
      have hdiv' : Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 1) s' ((e' : ℕ) - s' + 1) := by
        simpa using hQL _ hyL
      have hzmid : ∀ z ∈ L, z = ((s : ℕ) + 1, (e : ℕ) - s + 1) ∨
          z = ((s' : ℕ) + 1, (e' : ℕ) - s' + 1) ∨ z.1 + z.2 ≤ (s : ℕ) + 1 ∨
          (s' : ℕ) + 1 + ((e' : ℕ) - s' + 1) ≤ z.1 := fun z hzL => by
        rcases hz z hzL with h | h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (hyz z h)))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
      obtain ⟨ε, hε⟩ := Chain.win_moved_mid L hdisj (jtFun P) hx hyL (by simp only; omega) hzmid
      obtain ⟨Pr, h1, h2, hPr⟩ := mid_numerator_profile P hb hb' (by omega)
      refine ⟨_, Pr, ε, ?_, ?_⟩
      · rw [hε, hPr]
        congr 1
        refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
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
        rcases hzmid z hzL with h | h | h | h
        · subst h; simp only; omega
        · subst h; simp only; omega
        · omega
        · omega
    · have hxn : x.1 + (n + 1 - x.1) - y.1 = n + 1 - y.1 := by
        obtain ⟨s, e, hb, rfl⟩ := hL x hx
        have := e.2
        simp only
        omega
      rw [hxn] at hN
      refine ih y hyL (fun z hzL => ?_) hpw' hyz (fun z hzl => hsub z (List.mem_cons_of_mem _ hzl))
        N hN
      rcases hz z hzL with h | h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · subst h; exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))

/-- **Every chain numerator is a signed profile function with proper corner prime to `Q`.** -/
theorem chain_numerators_prime {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q)
    (L : List (ℕ × ℕ)) (hL : BlockList P L) (hdisj : Chain.Disjoint L)
    (hord : L.Pairwise fun x y => x.1 < y.1) (hne : L ≠ [])
    (hQL : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2)
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L) :
    ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L, PrimeCornerProfile Q N := by
  intro N hN
  cases L with
  | nil => exact absurd rfl hne
  | cons y l =>
    obtain ⟨hy, hpw'⟩ := List.pairwise_cons.mp hord
    have hyL : y ∈ y :: l := List.mem_cons_self
    have hyz : ∀ z ∈ l, y.1 + y.2 ≤ z.1 := fun z hzl => by
      have hzL := List.mem_cons_of_mem y hzl
      have hlt := hy z hzl
      rcases hdisj.sep hyL hzL with h | h | h
      · subst h; omega
      · exact h
      · have := (hdisj.1 y hyL).2; omega
    simp only [Chain.chainList, List.mem_cons] at hN
    rcases hN with rfl | hN
    · obtain ⟨s', e', hb', rfl⟩ := hL y hyL
      have hle' := hb'.le
      have he' := e'.2
      have hdiv' : Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 1) s' ((e' : ℕ) - s' + 1) := by
        simpa using hQL _ hyL
      obtain ⟨ε, hε⟩ := Chain.win_moved_first _ hdisj (jtFun P) (o := 0) hyL
        (by simp only; omega) (fun z hzL => by
          rcases List.mem_cons.mp hzL with h | h
          · exact Or.inl h
          · exact Or.inr (hyz z h))
      obtain ⟨Pr, h1, h2, hPr⟩ := first_numerator_profile P hb'
      refine ⟨_, Pr, ε, ?_, ?_⟩
      · rw [hε, hPr]
        congr 1
        refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
          (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
        unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
      · rw [betaDet_skip P Pr ((s' : ℕ) + 1) 0 ((e' : ℕ) + 1) 0 _
          (by unfold Chain.skip; split_ifs <;> omega) (by unfold Chain.skip; split_ifs <;> omega)
          h1 h2]
        refine corner_first P hb' hQ ?_ (not_dvd_block_corner P hb' hQ hdiv')
        refine not_dvd_reg P hQ _ hcomp (a := 0) (m := s') (by omega)
          (fun i j hj _ => absurd hj (by omega)) (by simpa using hb'.top) fun z hzL => ?_
        have hz1 := (hdisj.1 z hzL).1
        rcases List.mem_cons.mp hzL with h | h
        · subst h; simp only; omega
        · have := hyz z h; simp only at this; omega
    · rw [show 0 + (n + 1) - y.1 = n + 1 - y.1 by omega] at hN
      refine numerators_after_prime P hQ (y :: l) hL hdisj hQL hcomp l y hyL (fun z hzL => ?_) hpw'
        hyz (fun z hzl => List.mem_cons_of_mem _ hzl) N hN
      rcases List.mem_cons.mp hzL with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

end SkewRibbonPeriod
