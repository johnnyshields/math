/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Coframe
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# Composite signals are strip signals times a unit

The input `U_A` of this development is the signal of the companion paper's strip of `A`, so its
strip lemma applies: the inputs of two composites through one mark differ, below the period starts,
by a unit in `z ^ p`.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Domino PowerSeries Finset

variable {A R : Diagram}

/-- **`U_A` is the strip signal** through the span. -/
theorem uA_eq_coeff_diagU (hA : IsConnectedSkew A) {k : ℕ} (hk : k ≤ span A) :
    uA hA k = coeff k (diagU A) := by
  set v : ℕ → HField := fun k => if k ≤ span A then coeff k (diagU A) else 0 with hv
  have input : IsInput A v := by
    refine { support := fun k hk => ?_, head := ?_, test := fun k hk hkN => ?_ }
    · simp only [hv]
      split_ifs with h
      swap
      · rfl
      have k0 : 1 ≤ k := by
        refine Nat.pos_of_ne_zero fun c => hk (mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩)
        rw [c, wordY_zero]
      refine diagU_eq_zero_of_wordY hA k0 h ?_
      rcases ((closedWord_wordX_wordY hA).binary_le h).2 with c | c
      · exact c
      exact absurd (mem_filter.2 ⟨mem_range.2 (by omega), c⟩) hk
    · simp [hv, coeff_zero_diagU]
    · obtain ⟨hk, h1⟩ := mem_filter.1 hk
      rw [mem_range] at hk
      have hkA : k < span A := by omega
      have H0 : coeff k (jtSeries * diagU A) = 0 := by
        have := closedWord_wordX_wordY hA
        have hS := isStripSignal_smul_unitU
          (Prof.isPaddedInverse_properPaddedInverse (cellProfile A).2)
          (Prof.properPadded_zero_notMem (cellProfile A).2) (a := (1 : LambdaField)) one_ne_zero
        rw [map_one, one_mul] at hS
        have hspan : Prof.span (cellProfile A).2 = span A := span_cellProfile hA
        have kP : k < Prof.span (cellProfile A).2 + 1 := by omega
        refine hS.vanish ⟨k, kP⟩ ?_
        rw [mem_properRow_iff]
        refine ⟨?_, fun c => by
          have := congrArg Fin.val c
          simp only [Fin.val_last] at this
          omega⟩
        rw [← wordX_cellProfile hA k]
        exact h1
      rw [← H0, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      unfold heat
      rw [← sum_range_reflect (fun j => coeff j jtSeries * coeff (k - j) (diagU A)) (k + 1)]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      have e1 : k + 1 - 1 - j = k - j := by omega
      have e2 : k - (k - j) = j := by omega
      have c : coeff (k - j) jtSeries = hK (k - j) := by
        rw [jtSeries, coeff_mk, SkewGluing.hh_natCast]
        rfl
      simp only [hv, ite_eq_left (show j ≤ span A by omega), e1, e2, c]
  rw [← eq_uA hA input]
  simp only [hv, ite_eq_left hk]

/-- **Composite signals are strip signals times a unit in `z ^ p`**: for a legal mark `ω` of period
`p`, an outer `A` of span `M` and a row strip `R` of span `N > M`, `U_{ω ∘ A}` and `U_{ω ∘ R} l(z^p)`
agree below `M p`, with `l (0) = 1`. -/
theorem uA_compose_eq_strip {ω : MarkedInner} {p M N : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M)
    (hspR : span R = N) (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∃ l : PowerSeries HField, coeff 0 l = 1 ∧ ∀ n < M * p,
      uA (hω.isConnectedSkew_compose hA) n
        = coeff n (mk (uA (hω.isConnectedSkew_compose hR)) * gridExpand p l) := by
  obtain ⟨l, _, _, hl, -, h1, -⟩ := lem_strip hω hper hf hA hR hspA hspR hMN hRrow
  refine ⟨l, hl, fun n hn => ?_⟩
  have sA := span_compose_nat hω hper hA
  have sR := span_compose_nat hω hper hR
  have hMNp : M * p ≤ N * p := Nat.mul_le_mul_right p hMN.le
  rw [hspA] at sA
  rw [hspR] at sR
  rw [uA_eq_coeff_diagU _ (by omega), h1 n hn, coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  rw [coeff_mk, uA_eq_coeff_diagU (hω.isConnectedSkew_compose hR) (by omega)]

end SkewExistenceAyb.Grids
