-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Lift/EndNumeratorCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Lift/EndNumeratorCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Lift/EndNumeratorCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Lift.NumeratorCuts
import SkewRibbonPeriod.Aligned.Lift.Lists

/-!
# The singleton cuts of the endpoint numerators

Formalizes `shields-2026-skew-ribbon-period.tex`, `app:aligned` (`lem:conormal-caps`): "These are
singleton cuts in the full source lists, including every common beta", for the numerators at the
two ends of the ordered conormal chain.

The first numerator keeps the rows `[0, e'+1] \ {s'+1}` and columns `[0, e']` of the proper matrix
of the whole parent, up to the first occurrence `(s', e')`.  Its bottom cut is that of the lower
block (`labelCount_lower`); its top cut is that of the parent, because every row and column it
omits is counted at the top level (`first_numerator_cuts`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response

/-- **The first numerator has the two singleton cuts.**  The parent has them, and
`ξ_{s'+1} + q ≤ ξ_0`. -/
theorem first_numerator_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n)
    {s' e' : Fin n} (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e')
    (hdiv' : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s' + 1) s' (e' - s' + 1))
    (hP1 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1)
    (hP2 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (P.xi 0 - η.period) = 1)
    (hxs : xN P ((s' : ℕ) + 1) + η.period ≤ P.xi 0) (Pr : Profile e')
    (h1 : ∀ i : Fin (e' + 1), Pr.xi i =
      xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e'))
    (h2 : ∀ i : Fin (e' + 1), Pr.zeta i =
      zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (Pr.xi 0 - η.period) = 1 := by
  have hle' := hb'.le
  have he' := e'.2
  have hd0 : (η.period : ℤ) = ((η.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hG'q := block_label_ge hη hZ P hb' hdiv'
  obtain ⟨hcG', -⟩ := block_cuts_count hη hZ hcut P hb' hdiv'
  have elast : Chain.skip ((e' : ℕ) + 1) 0 (e' : ℕ) = e' := by
    unfold Chain.skip; split_ifs <;> omega
  have hA : (Finset.range ((e' : ℕ) + 1)).image (Chain.skip ((s' : ℕ) + 1) 0) =
      (Finset.Icc 0 ((e' : ℕ) + 1)).erase (s' + 1) := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have hB : (Finset.range ((e' : ℕ) + 1)).image (Chain.skip ((e' : ℕ) + 1) 0) =
      (Finset.Icc 0 (e' : ℕ)).erase (e' + 1) := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have ht := height_skip_count P Pr ((s' : ℕ) + 1) 0 ((e' : ℕ) + 1) 0 (zN P e')
    (fun i => by rw [h1, elast]) (fun i => by rw [h2, elast])
  rw [hA, hB] at ht
  have hx0 : Pr.xi 0 = xN P 0 - zN P e' := by
    have e0 : Chain.skip ((s' : ℕ) + 1) 0 0 = 0 := by unfold Chain.skip; split_ifs <;> omega
    rw [h1, elast]
    simp only [Fin.val_zero, e0]
  have hxP : xN P 0 = P.xi 0 := by simp [xN]
  constructor
  · have hL : η.period - 1 + zN P e' < xN P ((s' : ℕ) + 1) := by
      rw [hd0]; push_cast at hG'q ⊢; omega
    rw [ht, labelCount_lower P (s' := s') (e' := e') (a₀ := 0) (b₀ := 0) (dc := (e' : ℕ) + 1)
      hb'.top (by omega) (by omega) (by omega) (Or.inr (by omega)) hle' hL]
    exact hcG'
  · -- the top level: everything omitted is counted
    set L := xN P 0 - η.period with hLdef
    have hzL : zN P e' ≤ xN P ((s' : ℕ) + 1) := by rw [hd0] at hG'q; push_cast at hG'q; omega
    have hsL : xN P ((s' : ℕ) + 1) ≤ L := by rw [hLdef, hxP]; omega
    have hpar : labelCount P (Finset.Icc 0 n) (Finset.Icc 0 n) L = 1 := by
      rw [hLdef, hxP, ← parent_height_count]; exact hP2
    have hsplit : labelCount P (Finset.Icc 0 n) (Finset.Icc 0 n) L =
        labelCount P ((Finset.Icc 0 ((e' : ℕ) + 1)).erase (s' + 1)) (Finset.Icc 0 (e' : ℕ)) L +
          labelCount P (insert ((s' : ℕ) + 1) (Finset.Icc ((e' : ℕ) + 2) n))
            (Finset.Icc ((e' : ℕ) + 1) n) L := by
      rw [← labelCount_union]
      · congr 1
        · ext a
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          omega
        · ext a
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert] at ha hb
        omega
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_Icc] at ha hb
        omega
    have hrest : labelCount P (insert ((s' : ℕ) + 1) (Finset.Icc ((e' : ℕ) + 2) n))
        (Finset.Icc ((e' : ℕ) + 1) n) L = 0 := by
      rw [labelCount_below]
      · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_Icc]; omega), Nat.card_Icc, Nat.card_Icc]
        push_cast [Nat.cast_sub (show (e' : ℕ) + 1 ≤ n + 1 by omega)]
        omega
      · intro a ha
        rw [Finset.mem_insert, Finset.mem_Icc] at ha
        rcases ha with rfl | ⟨h1', h2'⟩
        · exact hsL
        · have := xN_lt_zN_of_sep P hb'.bot (a := a) (b := e') (by omega) (by omega) h2'
          omega
      · intro b hb
        rw [Finset.mem_Icc] at hb
        have : zN P b ≤ zN P e' := by
          rcases Nat.eq_or_lt_of_le hb.1 with h | h
          · subst h; exact (zN_lt P (show (e' : ℕ) < (e' : ℕ) + 1 by omega) hb.2).le
          · exact (zN_lt P (show (e' : ℕ) < b by omega) hb.2).le
        omega
    rw [hsplit, hrest, add_zero] at hpar
    rw [Finset.erase_eq_of_notMem (s := Finset.Icc 0 (e' : ℕ)) (a := (e' : ℕ) + 1)
      (by simp)] at ht
    rw [ht, hx0]
    rw [show xN P 0 - zN P e' - η.period + zN P e' = L by rw [hLdef]; ring]
    exact hpar

/-- **The last numerator has the two singleton cuts.**  The parent has the bottom cut. -/
theorem last_numerator_cuts {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {Z : Diagram} (hZ : IsConnectedSkew Z) (hcut : CutsOf η Z) {n : ℕ} (P : Profile n)
    {s e : Fin n} (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hdiv : cellSchur (η.compose Z) ∣ Chain.win (jtFun P) (s + 1) s (e - s + 1))
    (hP1 : height (Finset.univ.image P.xi) (Finset.univ.image P.zeta) (η.period - 1) = 1)
    (Pr : Profile (n - s - 1))
    (h1 : ∀ i : Fin (n - s - 1 + 1), Pr.xi i =
      xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1)))
    (h2 : ∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
      zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1))) :
    height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (η.period - 1) = 1 ∧
      height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) (Pr.xi 0 - η.period) = 1 := by
  have hle := hb.le
  have he := e.2
  have hd0 : (η.period : ℤ) = ((η.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hGq := block_label_ge hη hZ P hb hdiv
  obtain ⟨-, hcG⟩ := block_cuts_count hη hZ hcut P hb hdiv
  have hzn : zN P n = 0 := by
    unfold zN; rw [dif_pos (by omega)]; exact P.zeta_last
  have hze : 0 ≤ zN P e := by
    unfold zN; rw [dif_pos (by omega)]; exact P.zeta_nonneg _
  have elast : Chain.skip (e : ℕ) s (n - s - 1) = n := by
    unfold Chain.skip; split_ifs <;> omega
  have hA : (Finset.range (n - s - 1 + 1)).image (Chain.skip (n + 1) ((s : ℕ) + 1)) =
      (Finset.Icc ((s : ℕ) + 1) (n + 1)).erase (n + 1) := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have hB : (Finset.range (n - s - 1 + 1)).image (Chain.skip (e : ℕ) (s : ℕ)) =
      (Finset.Icc (s : ℕ) n).erase e := by
    ext a
    rw [mem_image_skip (by omega) (by omega), Finset.mem_erase, Finset.mem_Icc]
    omega
  have ht := height_skip_count P Pr (n + 1) ((s : ℕ) + 1) (e : ℕ) (s : ℕ) (zN P n)
    (fun i => by rw [h1, elast]) (fun i => by rw [h2, elast])
  rw [hA, hB, hzn] at ht
  have hx0 : Pr.xi 0 = xN P ((s : ℕ) + 1) := by
    have e0 : Chain.skip (n + 1) ((s : ℕ) + 1) 0 = (s : ℕ) + 1 := by
      unfold Chain.skip; split_ifs <;> omega
    rw [h1, elast, hzn]
    simp only [Fin.val_zero, e0, sub_zero]
  have hGq' : ((η.period.toNat : ℕ) : ℤ) ≤ xN P ((s : ℕ) + 1) := by omega
  constructor
  · -- the bottom cut, from the parent
    have hpar : labelCount P (Finset.Icc 0 n) (Finset.Icc 0 n) (η.period - 1) = 1 := by
      rw [← parent_height_count]; exact hP1
    set L := η.period - 1 with hLdef
    have hLs : L < xN P ((s : ℕ) + 1) := by rw [hLdef, hd0]; omega
    have hsepS := hb.top
    have hsplit : labelCount P (Finset.Icc 0 n) (Finset.Icc 0 n) L =
        (labelCount P ∅ {(e : ℕ)} L + labelCount P (Finset.Icc 0 (s : ℕ))
          (Finset.range (s : ℕ)) L) +
          labelCount P ((Finset.Icc ((s : ℕ) + 1) (n + 1)).erase (n + 1))
            ((Finset.Icc (s : ℕ) n).erase e) L := by
      rw [← labelCount_union, ← labelCount_union]
      · congr 1
        · ext a
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_erase, Finset.notMem_empty,
            false_or]
          omega
        · ext a
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
            Finset.mem_range]
          omega
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.notMem_empty,
          false_or] at ha hb
        omega
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_range] at ha hb
        omega
      · simp
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_singleton, Finset.mem_range] at ha hb
        omega
    have hrem : labelCount P (Finset.Icc 0 (s : ℕ)) (Finset.range (s : ℕ)) L = 0 := by
      refine labelCount_above P L (fun a ha => ?_) (fun b hb => ?_)
      · rw [Finset.mem_Icc] at ha
        have := xN_lt P (show a < (s : ℕ) + 1 by omega) (show (s : ℕ) + 1 ≤ n by omega)
        omega
      · rw [Finset.mem_range] at hb
        have := xN_lt_zN_of_sep P hsepS (a := (s : ℕ) + 1) (b := b) hb le_rfl (by omega)
        omega
    have hnum : height (Finset.univ.image Pr.xi) (Finset.univ.image Pr.zeta) L =
        labelCount P ((Finset.Icc ((s : ℕ) + 1) (n + 1)).erase (n + 1))
          ((Finset.Icc (s : ℕ) n).erase e) L := by
      rw [ht, add_zero]
    by_cases hzeL : zN P e ≤ L
    · exfalso
      have h1' : labelCount P ∅ {(e : ℕ)} L = 1 := by
        rw [labelCount_below P L (by simp) (by simpa using hzeL)]; simp
      have hpos := height_pos_of_profile Pr (j := L) (by rw [hLdef]; omega)
        (by rw [hx0]; exact hLs)
      rw [hnum] at hpos
      rw [hsplit, h1', hrem] at hpar
      omega
    · have h0' : labelCount P ∅ {(e : ℕ)} L = 0 :=
        labelCount_above P L (by simp) (by simpa using not_le.1 hzeL)
      rw [hsplit, h0', hrem, zero_add, zero_add] at hpar
      rw [hnum]; exact hpar
  · have hL : zN P e ≤ xN P ((s : ℕ) + 1) - η.period := by
      rw [hd0]; push_cast at hGq ⊢; omega
    have := ht (Pr.xi 0 - η.period)
    rw [this, hx0, add_zero]
    rw [labelCount_upper P (s := s) (e := e) (c := n) (d := n + 1) hb.bot (by omega) hle
      (by omega) (by omega) (by omega) (Or.inr rfl) hL]
    exact hcG

end SkewRibbonPeriod
