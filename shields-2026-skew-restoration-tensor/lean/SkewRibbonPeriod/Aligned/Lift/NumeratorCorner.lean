-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/NumeratorCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.ChainSetup

/-!
# The proper corner of every chain numerator is prime to the selected prime

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "Each link has
an actual connected numerator … its proper corner is the product of the regular-component
determinants and the corner of the block it ends at; the blocks divisible by the prime are exactly
its occurrences."

The proper corner of a numerator profile is the determinant of the skip window of the proper matrix
of the parent, with its first row and last column removed.  It is block triangular along the
separated cuts at the ends of the occurrences: the corner of the first block, the regular windows
between occurrences, and the corner of the second block.  The regular windows lie between two
cuts and contain no occurrence, so the selected prime divides none of them (`not_dvd_reg`), and
the block corners are prime to it (`not_dvd_block_corner`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- **A window between two separated cuts holding no occurrence is prime to the prime.** -/
theorem not_dvd_reg {n : ℕ} (P : Profile n) {Q : Lambda} (hQ : Prime Q) (L : List (ℕ × ℕ))
    (hcomp : ∀ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e →
      Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) →
      ((s : ℕ) + 1, (e : ℕ) - s + 1) ∈ L)
    {a m : ℕ} (hn : a + m ≤ n) (hsa : SeparatedAt (properI P) (properC P) a)
    (hsb : SeparatedAt (properI P) (properC P) (a + m))
    (hno : ∀ x ∈ L, x.1 < a + 1 ∨ a + m < x.1 + x.2 - 1) : ¬ Q ∣ properWin P a m := by
  intro hd
  obtain ⟨L', hb, -, -, hne, -⟩ := exists_blockList_window P hQ m a hn hsa hsb
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne hd)
  obtain ⟨s, e, hbk, hxe, h1, h2, h3⟩ := hb x hx
  subst hxe
  have h3' : Q ∣ Chain.win (jtFun P) ((s : ℕ) + 1) s ((e : ℕ) - s + 1) := by
    simpa using h3
  have hmem := hcomp s e hbk h3'
  have hle := hbk.le
  have := hno _ hmem
  simp only at this
  omega

/-- The proper corner of a skip profile is the skip window of the matrix. -/
theorem betaDet_skip {n m : ℕ} (P : Profile n) (Pr : Profile m) (dr o dc ac : ℕ) (c : ℤ)
    (hr : Chain.skip dr o m ≤ n) (hc : Chain.skip dc ac m ≤ n)
    (h1 : ∀ i : Fin (m + 1), Pr.xi i = xN P (Chain.skip dr o i) - c)
    (h2 : ∀ i : Fin (m + 1), Pr.zeta i = zN P (Chain.skip dc ac i) - c) :
    betaDet (fun i : Fin m => Pr.xi i.succ) (fun i : Fin m => Pr.zeta i.castSucc) =
      Chain.win (fun a b => jtFun P (Chain.skip dr o (a + 1)) (Chain.skip dc ac b)) 0 0 m := by
  unfold betaDet Chain.win
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp only [Matrix.of_apply, zero_add]
  rw [h1, h2, jtFun_eq_xN P _ _]
  · congr 1; simp only [Fin.val_succ, Fin.val_castSucc]; ring
  · exact le_trans ((Chain.skip_strictMono dr o).monotone (by omega : (i : ℕ) + 1 ≤ m)) hr
  · exact le_trans ((Chain.skip_strictMono dc ac).monotone (by omega : (j : ℕ) ≤ m)) hc


theorem win_congr_entries {R : Type*} [CommRing R] (f f' : ℕ → ℕ → R) (r c r' c' k : ℕ)
    (h : ∀ i j, i < k → j < k → f (r + i) (c + j) = f' (r' + i) (c' + j)) :
    Chain.win f r c k = Chain.win f' r' c' k := by
  unfold Chain.win
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  exact h i j i.2 j.2

/-- **The corner of the first numerator.**  Rows `[0, e' + 2) \ {s' + 1}`, columns `[0, e' + 1)`:
the corner is the regular window below the first cut times the corner of the first block. -/
theorem corner_first {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') {Q : Lambda} (hQ : Prime Q)
    (hreg : ¬ Q ∣ properWin P 0 s')
    (hbc : ¬ Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 2) s' ((e' : ℕ) - s')) :
    ¬ Q ∣ Chain.win (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) 0 (a + 1))
      (Chain.skip ((e' : ℕ) + 1) 0 b)) 0 0 e' := by
  have hle := hb'.le
  have key := Chain.win_split (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) 0 (a + 1))
      (Chain.skip ((e' : ℕ) + 1) 0 b)) 0 0 s' ((e' : ℕ) - s') (fun i j hi hid hj => by
    simp only [zero_add]
    refine jtFun_zero_of_sep P hb'.top ?_ ?_
    · unfold Chain.skip; split_ifs <;> omega
    · unfold Chain.skip; split_ifs <;> omega)
  rw [show (s' : ℕ) + ((e' : ℕ) - s') = e' by omega] at key
  rw [key]
  intro hd
  rcases hQ.dvd_or_dvd hd with h | h
  · refine hreg ?_
    rw [← show Chain.win (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) 0 (a + 1))
      (Chain.skip ((e' : ℕ) + 1) 0 b)) 0 0 s' = properWin P 0 s' from
      win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
        simp only [zero_add]
        congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
    exact h
  · refine hbc ?_
    rw [← show Chain.win (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) 0 (a + 1))
      (Chain.skip ((e' : ℕ) + 1) 0 b)) (0 + s') (0 + s') ((e' : ℕ) - s') =
        Chain.win (jtFun P) ((s' : ℕ) + 2) s' ((e' : ℕ) - s') from
      win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
        simp only [zero_add]
        congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
    exact h

/-- **The corner of a middle numerator.**  Between occurrences `s..e` and `s'..e'`: the corner of
the first block, the regular window between, and the corner of the second block. -/
theorem corner_mid {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s')
    {Q : Lambda} (hQ : Prime Q)
    (hc1 : ¬ Q ∣ Chain.win (jtFun P) ((s : ℕ) + 2) s ((e : ℕ) - s))
    (hreg : ¬ Q ∣ properWin P ((e : ℕ) + 1) ((s' : ℕ) - e - 1))
    (hc2 : ¬ Q ∣ Chain.win (jtFun P) ((s' : ℕ) + 2) s' ((e' : ℕ) - s')) :
    ¬ Q ∣ Chain.win (fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b)) 0 0 ((e' : ℕ) - s - 1) := by
  have hle := hb.le
  have hle' := hb'.le
  set g : ℕ → ℕ → Lambda := fun a b => jtFun P (Chain.skip ((s' : ℕ) + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b) with hg
  have key1 := Chain.win_split g 0 0 ((e : ℕ) - s) (((s' : ℕ) - e - 1) + ((e' : ℕ) - s'))
    (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb.bot ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [show (e : ℕ) - s + (((s' : ℕ) - e - 1) + ((e' : ℕ) - s')) = (e' : ℕ) - s - 1 by omega] at key1
  have key2 := Chain.win_split g (0 + ((e : ℕ) - s)) (0 + ((e : ℕ) - s)) ((s' : ℕ) - e - 1)
    ((e' : ℕ) - s') (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb'.top ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [key1, key2]
  intro hd
  rcases hQ.dvd_or_dvd hd with h | h
  · refine hc1 ?_
    rw [← show Chain.win g 0 0 ((e : ℕ) - s) =
        Chain.win (jtFun P) ((s : ℕ) + 2) s ((e : ℕ) - s) from
      win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
        simp only [zero_add, hg]
        congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
    exact h
  · rcases hQ.dvd_or_dvd h with h | h
    · refine hreg ?_
      rw [← show Chain.win g (0 + ((e : ℕ) - s)) (0 + ((e : ℕ) - s)) ((s' : ℕ) - e - 1) =
          properWin P ((e : ℕ) + 1) ((s' : ℕ) - e - 1) from
        win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
          simp only [zero_add, hg, properWin]
          congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
      exact h
    · refine hc2 ?_
      rw [← show Chain.win g (0 + ((e : ℕ) - s) + ((s' : ℕ) - e - 1))
          (0 + ((e : ℕ) - s) + ((s' : ℕ) - e - 1)) ((e' : ℕ) - s') =
          Chain.win (jtFun P) ((s' : ℕ) + 2) s' ((e' : ℕ) - s') from
        win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
          simp only [zero_add, hg]
          congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
      exact h

/-- **The corner of the last numerator.**  After the last occurrence `s..e`: the corner of the
block times the regular window below it. -/
theorem corner_last {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {Q : Lambda} (hQ : Prime Q)
    (hc1 : ¬ Q ∣ Chain.win (jtFun P) ((s : ℕ) + 2) s ((e : ℕ) - s))
    (hreg : ¬ Q ∣ properWin P ((e : ℕ) + 1) (n - e - 1)) :
    ¬ Q ∣ Chain.win (fun a b => jtFun P (Chain.skip (n + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b)) 0 0 (n - s - 1) := by
  have hle := hb.le
  have he := e.2
  set g : ℕ → ℕ → Lambda := fun a b => jtFun P (Chain.skip (n + 1) ((s : ℕ) + 1) (a + 1))
      (Chain.skip (e : ℕ) s b) with hg
  have key1 := Chain.win_split g 0 0 ((e : ℕ) - s) (n - e - 1) (fun i j hi hid hj => by
      simp only [zero_add, hg]
      refine jtFun_zero_of_sep P hb.bot ?_ ?_
      · unfold Chain.skip; split_ifs <;> omega
      · unfold Chain.skip; split_ifs <;> omega)
  rw [show (e : ℕ) - s + (n - e - 1) = n - s - 1 by omega] at key1
  rw [key1]
  intro hd
  rcases hQ.dvd_or_dvd hd with h | h
  · refine hc1 ?_
    rw [← show Chain.win g 0 0 ((e : ℕ) - s) =
        Chain.win (jtFun P) ((s : ℕ) + 2) s ((e : ℕ) - s) from
      win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
        simp only [zero_add, hg]
        congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
    exact h
  · refine hreg ?_
    rw [← show Chain.win g (0 + ((e : ℕ) - s)) (0 + ((e : ℕ) - s)) (n - e - 1) =
        properWin P ((e : ℕ) + 1) (n - e - 1) from
      win_congr_entries _ _ _ _ _ _ _ fun i j hi hj => by
        simp only [zero_add, hg, properWin]
        congr 1 <;> unfold Chain.skip <;> split_ifs <;> omega]
    exact h

end SkewRibbonPeriod
