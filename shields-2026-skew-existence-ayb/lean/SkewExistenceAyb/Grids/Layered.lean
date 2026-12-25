/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Padding

/-!
# Words in layers, and transport of a multiplier in the age variable

The tools behind the operations on lists of `subsec:sort`.

* `exists_layered_word`: a connected word whose block of age `t` consists of rises, items with a
  companion one, and falls, in a full and a short block, from the positivity of the heights.
* `coequal_of_ages`: a multiplier in the age variable which carries the age series of the signals
  of `A` into the supports of `B` is the ratio of `A → B`.
* `data_independent`: independent data on `D` from independent signals of `A`.
-/

open private exists_coord sig_eq_zero from SkewExistenceAyb.Induction.Quotient

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

/-- The support bit at offset `s` of a layered block of age `t` with `n` items of values `u`. -/
def layerBit (J n : ℕ) (u : ℕ → ℕ → ℤ) (l : Label) (t s : ℕ) : ℤ :=
  if s < J then 1 else if s < J + n then (if l = .Y then u t (s - J) else 1) else 0

theorem layerBit_binary {J n : ℕ} {u : ℕ → ℕ → ℤ} (hu : ∀ t i, u t i = 0 ∨ u t i = 1)
    (l : Label) (t s : ℕ) : layerBit J n u l t s = 0 ∨ layerBit J n u l t s = 1 := by
  unfold layerBit
  split_ifs
  exacts [Or.inr rfl, hu _ _, Or.inr rfl, Or.inl rfl]

theorem layerBit_inc (J n : ℕ) (u : ℕ → ℕ → ℤ) (t s : ℕ) :
    layerBit J n u .Y t s + layerBit J n u .X t s - 1 = blockInc J n (u t) s := by
  unfold layerBit blockInc
  simp only [reduceCtorEq, ite_true, ite_false]
  split_ifs <;> omega

/-- **Layered words.**  The full block has `J` rises, `nF` items and `fF` falls, the short block
`J` rises, `nS` items and `fS` falls; `Eh t`, `Hh t` are the heights before and after the full
block of age `t`. -/
theorem exists_layered_word (J nF nS fF fS M : ℕ) (J0 : 0 < J) (fF0 : 0 < fF)
    (u v : ℕ → ℕ → ℤ) (hu : ∀ t i, u t i = 0 ∨ u t i = 1) (hv : ∀ t i, v t i = 0 ∨ v t i = 1)
    (Eh Hh : ℕ → ℤ) (E0 : Eh 0 = 0)
    (hH : ∀ t ≤ M, Hh t = Eh t + J + ∑ i ∈ range nF, u t i - fF)
    (hE : ∀ t < M, Eh (t + 1) = Hh t + J + ∑ i ∈ range nS, v t i - fS)
    (Hpos : ∀ t < M, 0 < Hh t) (HM : Hh M = 0) (Epos : ∀ t ≤ M, 0 < t → 0 < Eh t)
    {F S q : ℕ} (hF : F = J + nF + fF) (hS : S = J + nS + fS) (hq : q = F + S) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = q * M + (F - 1) ∧
      (∀ l t s, s < F → q * t + s ≤ span A → bit A l (q * t + s) = layerBit J nF u l t s) ∧
      (∀ l t s, F + s < q → q * t + (F + s) ≤ span A →
        bit A l (q * t + (F + s)) = layerBit J nS v l t s) := by
  set m' := q * M + (F - 1) with hm'
  have F0 : 0 < F := by omega
  have q0 : 0 < q := by omega
  have decomp : ∀ t s, s < q → (q * t + s) / q = t ∧ (q * t + s) % q = s := fun t s hs =>
    ⟨by rw [Nat.mul_add_div q0, Nat.div_eq_of_lt hs, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]⟩
  set g : Label → ℕ → ℤ := fun l k =>
    if k % q < F then layerBit J nF u l (k / q) (k % q)
    else layerBit J nS v l (k / q) (k % q - F) with hg
  have gF : ∀ l t s, s < F → g l (q * t + s) = layerBit J nF u l t s := by
    intro l t s hs
    have := decomp t s (by omega)
    simp only [hg, this.1, this.2, ite_eq_left hs]
  have gS : ∀ l t s, F + s < q → g l (q * t + (F + s)) = layerBit J nS v l t s := by
    intro l t s hs
    have := decomp t (F + s) hs
    simp only [hg, this.1, this.2, ite_eq_right (show ¬F + s < F by omega),
      Nat.add_sub_cancel_left]
  set X' : ℕ → ℤ := fun k => 1 - g .X k with hX'
  set Y' : ℕ → ℤ := fun k => g .Y k with hY'
  set inc : ℕ → ℤ := fun k => g .Y k + g .X k - 1 with hinc
  have ht : ∀ k, wordHeight X' Y' k = ∑ i ∈ range (k + 1), inc i := fun k => by
    refine sum_congr rfl fun i _ => ?_
    simp only [hX', hY', hinc]; ring
  have blockF : ∀ t s, s < F → inc (q * t + s) = blockInc J nF (u t) s := by
    intro t s hs
    simp only [hinc, gF _ t s hs]
    exact layerBit_inc J nF u t s
  have blockS : ∀ t s, F + s < q → inc (q * t + (F + s)) = blockInc J nS (v t) s := by
    intro t s hs
    simp only [hinc, gS _ t s hs]
    exact layerBit_inc J nS v t s
  have sumF : ∀ t ≤ M, ∑ s ∈ range F, inc (q * t + s) = Hh t - Eh t := by
    intro t tM
    rw [sum_congr rfl fun s hs => blockF t s (mem_range.1 hs), hF, sum_blockInc_falls, hH t tM]
    ring
  have sumS : ∀ t < M, ∑ s ∈ range S, inc (q * t + (F + s)) = Eh (t + 1) - Hh t := by
    intro t tM
    rw [sum_congr rfl fun s hs => blockS t s (by have := mem_range.1 hs; omega), hS,
      sum_blockInc_falls, hE t tM]
    ring
  have prefixSum : ∀ t ≤ M, ∑ i ∈ range (q * t), inc i = Eh t := by
    intro t
    induction t with
    | zero => intro _; simp [E0]
    | succ t ih =>
      intro tM
      rw [mul_add, mul_one, sum_range_add, ih (by omega)]
      rw [show ∑ i ∈ range q, inc (q * t + i) = ∑ i ∈ range (F + S), inc (q * t + i) by rw [← hq],
        sum_range_add, sumF t (by omega), sumS t (by omega)]
      ring
  have nonneg : ∀ (w : ℕ → ℕ → ℤ), (∀ t i, w t i = 0 ∨ w t i = 1) → ∀ t i, 0 ≤ w t i := by
    intro w hw t i
    rcases hw t i with h | h <;> omega
  have ages : ∀ t s, q * t + s ≤ m' → s < q → t ≤ M ∧ (F ≤ s → t < M) := by
    intro t s h hs
    have h1 : t ≤ M := by
      by_contra c
      have := Nat.mul_le_mul_left q (show M + 1 ≤ t by omega)
      rw [mul_add, mul_one] at this
      omega
    refine ⟨h1, fun hFs => lt_of_le_of_ne h1 fun c => ?_⟩
    subst c
    omega
  have heights : ∀ k < m', 0 < wordHeight X' Y' k := by
    intro k hk
    rw [ht]
    have hk' : q * (k / q) + k % q = k := Nat.div_add_mod _ _
    have sq : k % q < q := Nat.mod_lt _ q0
    set t := k / q
    set s := k % q
    obtain ⟨tM, tM'⟩ := ages t s (by omega) sq
    rw [← hk', add_assoc, sum_range_add, prefixSum t tM]
    have a0 : 0 ≤ Eh t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, E0]
      · exact (Epos t tM h).le
    by_cases hs : s < F
    · rw [sum_congr rfl fun i hi => blockF t i (by have := mem_range.1 hi; omega)]
      refine block_pos (n := nF) (f := fF) (e := Hh t) (nonneg u hu t) J0 a0 ?_ (hH t tM)
        (by omega) ?_
      · rcases tM.lt_or_eq with h | h
        · exact (Hpos t h).le
        · rw [h, HM]
      · rcases tM.lt_or_eq with h | h
        · exact Or.inl (Hpos t h)
        · refine Or.inr ?_
          rw [h] at hk'
          omega
    · have tlt := tM' (by omega)
      obtain ⟨w, hw⟩ : ∃ w, s = F + w := ⟨s - F, by omega⟩
      have eq : ∑ i ∈ range (s + 1), inc (q * t + i)
          = (Hh t - Eh t) + ∑ i ∈ range (w + 1), inc (q * t + (F + i)) := by
        rw [hw, add_assoc, sum_range_add, sumF t tM]
      rw [eq, ← add_assoc, add_sub_cancel,
        sum_congr rfl fun i hi => blockS t i (by have := mem_range.1 hi; omega)]
      have e0 : 0 < Eh (t + 1) := Epos (t + 1) tlt (Nat.succ_pos t)
      exact block_pos (n := nS) (f := fS) (e := Eh (t + 1)) (nonneg v hv t) J0 (Hpos t tlt).le
        e0.le (hE t tlt) (by omega) (Or.inl e0)
  have bin : ∀ (l : Label) (k : ℕ), g l k = 0 ∨ g l k = 1 := by
    intro l k
    simp only [hg]
    split_ifs
    exacts [layerBit_binary hu _ _ _, layerBit_binary hv _ _ _]
  have g0 : ∀ l, g l 0 = 1 := by
    intro l
    have := gF l 0 0 F0
    rw [mul_zero, zero_add] at this
    rw [this]
    exact ite_eq_left J0
  have gm : ∀ l, g l m' = 0 := by
    intro l
    rw [hm', gF l M (F - 1) (by omega), layerBit, ite_eq_right (show ¬F - 1 < J by omega),
      ite_eq_right (show ¬F - 1 < J + nF by omega)]
  have closed : ClosedWord m' X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k _ _ => ?_, heights, ?_⟩
    · simp only [hX', hY', g0]; norm_num
    · simp only [hX', hY', gm]; norm_num
    · have h1 := bin .X k
      have h2 := bin .Y k
      simp only [hX', hY']
      omega
    · rw [ht, show m' + 1 = q * M + F by omega, sum_range_add, prefixSum M le_rfl,
        sumF M le_rfl, HM]
      ring
  obtain ⟨A, hA, sA, wA, -⟩ := exists_connectedSkew_of_closedWord closed
  have bA : ∀ l k, k ≤ m' → bit A l k = g l k := by
    intro l k hk
    obtain ⟨e1, e2⟩ := wA k hk
    cases l <;> simp only [bit, SkewRestorationClock.Words.support]
    · rw [e1]; simp only [hX']; ring
    · rw [e2]
  refine ⟨A, hA, sA, fun l t s hs h => ?_, fun l t s hs h => ?_⟩
  · exact (bA l _ (sA ▸ h)).trans (gF l t s hs)
  · exact (bA l _ (sA ▸ h)).trans (gS l t s hs)

/-- **Transport in the age variable.**  `A`, `B` of span `q M + w'` have all bits zero at the
offset `w'`; `R0` has unit head and carries the age series of the signals of `A` on each slot into
the support of `B`.  Then `A`, `B` are coequal and the ratio is `R0 (z ^ q)`. -/
theorem coequal_of_ages {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {q M w' : ℕ} (q0 : 0 < q) (hw : w' < q) (sA : span A = q * M + w') (sB : span B = q * M + w')
    (R0 : PowerSeries HField) (R00 : constantCoeff R0 = 1)
    (last : ∀ l, ∀ t ≤ M, bit A l (q * t + w') = 0)
    (low : ∀ l s, s < q → ∀ t, q * t + s < span A → bit B l (q * t + s) = 0 →
      coeff t (R0 * mk fun j => sig hA l (q * j + s)) = 0) :
    cellSchur A = cellSchur B ∧
      ∀ k ≤ span A, coeff k (ratio hA hB) = coeff k (expand q q0.ne' R0) := by
  set S := expand q q0.ne' R0 with hS
  have S0 : constantCoeff S = 1 := by rw [hS, constantCoeff_expand, R00]
  have val : ∀ (l : Label) (t s : ℕ), s < q →
      coeff (q * t + s) (S * mk (sig hA l))
        = ∑ n ∈ range (t + 1), coeff n R0 * sig hA l (q * (t - n) + s) := by
    intro l t s hs
    have kq : (q * t + s) / q = t := by
      rw [Nat.mul_add_div q0, Nat.div_eq_of_lt hs, add_zero]
    rw [hS, coeff_expand_mul_sum, kq]
    refine sum_congr rfl fun n hn => ?_
    rw [mem_range] at hn
    have h2 : q * (t - n) + q * n = q * t := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
    rw [show q * t + s - n * q = q * (t - n) + s by rw [mul_comm n q]; omega, coeff_mk]
  have series : ∀ (l : Label) (t s : ℕ),
      coeff t (R0 * mk fun j => sig hA l (q * j + s))
        = ∑ n ∈ range (t + 1), coeff n R0 * sig hA l (q * (t - n) + s) := by
    intro l t s
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
  have S' : ∀ (l : Label) (k : ℕ), k < span A → bit B l k = 0 →
      coeff k (S * mk (sig hA l)) = 0 := by
    intro l k hk h0
    have hk' : q * (k / q) + k % q = k := Nat.div_add_mod _ _
    have sq : k % q < q := Nat.mod_lt _ q0
    rw [← hk', val l _ _ sq, ← series]
    exact low l _ sq _ (by omega) (by rwa [hk'])
  have top : ∀ l, coeff (span A) (S * mk (sig hA l)) = sig hA l (span A) := by
    intro l
    rw [sA, val l M w' hw, sum_eq_single_of_mem 0 (mem_range.2 (Nat.succ_pos _))]
    · rw [coeff_zero_eq_constantCoeff_apply, R00, one_mul, Nat.sub_zero]
    intro n hn n0
    rw [mem_range] at hn
    have lt : q * (M - n) + w' < span A := by
      have h1 : q * (M - n) + q * n = q * M := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
      have : 0 < q * n := Nat.mul_pos q0 (Nat.pos_of_ne_zero n0)
      omega
    have z : sig hA l (q * (M - n) + w') = 0 :=
      sig_eq_zero hA lt (show bit A _ _ = 0 from last l _ (by omega))
    rw [z, mul_zero]
  exact coequal_of_signals hA hB (sA.trans sB.symm) S S0 S' top

/-- **Independence of transported data.**  Values `a` on the positions of `D` are independent on
its native coordinates if, together with finitely many further values `γ`, they generate the
signals of `A` at distinct interior occupied positions, one for each value. -/
theorem data_independent {A D : Diagram} (hA : IsConnectedSkew A) (a : Label → ℕ → HField)
    {K : Type} [Finite K] (γ : K → HField)
    (g : (inPos D ⊕ outPos D) ⊕ K → Label × ℕ) (ginj : Function.Injective g)
    (good : ∀ i, 0 < (g i).2 ∧ (g i).2 < span A ∧ bit A (g i).1 (g i).2 = 1)
    (mem : ∀ i, sig hA (g i).1 (g i).2 ∈ Algebra.adjoin ℚ (Set.range
      (Sum.elim (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) γ))) :
    AlgebraicIndependent ℚ
      (Sum.elim (fun j : inPos D => a .Y j.1) (fun j : outPos D => a .X j.1)) := by
  classical
  have := Fintype.ofFinite K
  have ex := fun i => exists_coord hA (good i).1 (good i).2.1 (good i).2.2
  choose h hh hp using ex
  have hinj : Function.Injective h := fun i j e =>
    ginj ((hp i).symm.trans ((congrArg _ e).trans (hp j)))
  have zind : AlgebraicIndependent ℚ fun i => sig hA (g i).1 (g i).2 := by
    have := (coords_algebraicIndependent hA).comp h hinj
    convert this using 1
    exact funext fun i => (hh i).symm
  exact (algebraicIndependent_of_mem_adjoin _ _ zind mem le_rfl).comp Sum.inl Sum.inl_injective

end SkewExistenceAyb.Grids
