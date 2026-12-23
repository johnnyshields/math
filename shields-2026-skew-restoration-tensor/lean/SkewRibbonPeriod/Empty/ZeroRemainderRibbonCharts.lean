-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/ZeroRemainderRibbonCharts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/ZeroRemainderRibbonCharts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/ZeroRemainderRibbonCharts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.RootOuter
import SkewGluing.MixedFold.Root
import SkewRibbonPeriod.Empty.SeamOrient
import SkewRibbonPeriod.Empty.ZeroRemainderHeights
import SkewRibbonPeriod.Reduction.DescentCharge
import SkewRibbonPeriod.Core.LastWindow
import SkewGluing.OrdinaryFold.Empty

/-!
# Charts on the selected-grid ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `prop:zero-remainder`): "The complete row coding therefore makes its
selected-grid ribbon an actual positive coprime line-inner composition.  The empty side's grid
composition retains its original outer.  The selected ribbon class has area `L < n` … Its coprime
comparison and the full smaller-area/line fiber argument of `lem:empty-seams` force the two
selected natives into the same line orientation."

A ribbon `R` whose bit word is `A`-periodic, of span `J A + k`:

* `ribbon_chart_ord`: with the bit `0` at every multiple of `A` and at `k`, `R` carries a proper
  legal chart of period `A`, width `k`, case (a), on a row outer (`SlotWords.exists_root_outer`).
* `ribbon_chart_mix`: with the bit `0` at every multiple of `A` and `1` at `k`, `R` carries a
  proper legal chart of period `A` and case (d) (`MixFoldFold.exists_chart`).
* `ribbon_chart_empty`: a ribbon of span `M B` whose bit word is `B`-periodic off the multiples of
  `B` carries a proper legal empty chart of period `B` (`EmptyWords.exists_root`).

`lineInner_of_coprime`: a chart on a ribbon and a chart of coprime period on a Schur mate, or on
a mate up to `ι`, force a line inner on the first (`coprime_charts_axis`, conditional on the cited
ribbon classification).  `ribbon_row_of_coprime`: in the ordinary case the ribbon is a row (a
column inner would make it a column, against the bit `0` at `A`); `false_of_coprime_mix`: the
mixed case is impossible, a line inner being ordinary.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- An `A`-periodic word on `[1, L)` repeats its residue off the multiples of `A`. -/
theorem periodic_mod {G : ℕ → ℤ} {A L : ℕ} (hA : 0 < A)
    (hper : ∀ j, 1 ≤ j → j + A < L → j % A ≠ 0 → G (j + A) = G j) :
    ∀ x, 1 ≤ x → x < L → x % A ≠ 0 → G x = G (x % A) := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro h1 h2 h0
    rcases Nat.lt_or_ge x A with hx | hx
    · rw [Nat.mod_eq_of_lt hx]
    · have hxA : 1 ≤ x - A := by
        by_contra hc
        have : x = A := by omega
        rw [this, Nat.mod_self] at h0; exact h0 rfl
      have e : x - A + A = x := by omega
      have hm : (x - A) % A = x % A := by
        rw [← Nat.add_mod_right (x - A) A, e]
      conv_lhs => rw [← e]
      rw [hper (x - A) hxA (by omega) (by rw [hm]; exact h0), ih (x - A) (by omega) hxA (by omega)
        (by rw [hm]; exact h0), hm]

/-- A word vanishing at the multiples `j A`, `1 ≤ j ≤ J`, vanishes at every multiple of `A` in
`[1, J A + k)`, `k < A`. -/
theorem zero_of_mod {G : ℕ → ℤ} {A J k : ℕ} (hkA : k < A)
    (hzero : ∀ j, 1 ≤ j → j ≤ J → G (j * A) = 0) :
    ∀ x, 1 ≤ x → x < J * A + k → x % A = 0 → G x = 0 := by
  intro x h1 h2 h0
  have hA : 0 < A := by omega
  have e : x / A * A = x := by
    have := Nat.div_add_mod x A; rw [h0, add_zero, Nat.mul_comm] at this; exact this
  have hj1 : 1 ≤ x / A := by
    rcases Nat.eq_zero_or_pos (x / A) with h | h
    · rw [h, zero_mul] at e; omega
    · exact h
  have hjJ : x / A ≤ J := by
    by_contra hc
    have : (J + 1) * A ≤ x / A * A := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [← e]; exact hzero _ hj1 hjJ

theorem heightWord_self (G : ℕ → ℤ) (n : ℕ) : heightWord G G n = 1 := by
  unfold heightWord; simp

/-- The word data of a ribbon. -/
theorem wordData_ribbon {R : Diagram} (hR : IsConnectedSkew R) :
    OrdinaryDrift.WordData (fun x : ℕ => wordA R x) (fun x : ℕ => wordA R x) (span R) := by
  refine ⟨fun x h1 h2 => ?_, fun x _ => by rw [heightWord_self]; omega, heightWord_self _ _⟩
  have := (words_bits hR (k := (x : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)).1
  exact ⟨this, this⟩

/-- **The ordinary chart on a selected-grid ribbon.** -/
theorem ribbon_chart_ord {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {A J k : ℕ} (hJ : 2 ≤ J) (hk1 : 1 ≤ k) (hkA : k < A) (hspan : span R = J * A + k)
    (hper : ∀ j : ℕ, 1 ≤ j → j + A < span R → wordA R ((j + A : ℕ) : ℤ) = wordA R j)
    (hzero : ∀ j : ℕ, 1 ≤ j → j ≤ J → wordA R ((j * A : ℕ) : ℤ) = 0) (hk : wordA R k = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf R ∧ χ.period = (A : ℤ) ∧ χ.ω.W.Nonempty ∧
      IsRowDiagram χ.D ∧ (LineInner χ.ω → IsRowDiagram R) := by
  set G : ℕ → ℤ := fun x => wordA R x with hG
  set G0 : ℕ → ℤ := fun x => if x = 0 then 0 else G x with hG0
  have hA : 0 < A := by omega
  have pm := periodic_mod (G := G) hA (L := span R) fun j h1 h2 _ => hper j h1 h2
  have zm := zero_of_mod (G := G) hkA hzero
  have hbit : ∀ x, x < A → G0 x = 0 ∨ G0 x = 1 := by
    intro x hx
    by_cases h0 : x = 0
    · simp [hG0, h0]
    · simp only [hG0, h0, ite_false]
      exact (words_bits hR (k := (x : ℤ)) (by omega) (by rw [hspan]; push_cast; nlinarith)).1
  have hsw : OrdinaryFold.SlotWords G G G0 G0 (span R) A J k 0 k := by
    refine ⟨hspan, hJ, hk1, hkA, hk1, hk1, le_rfl, wordData_ribbon hR, hbit, hbit, rfl, ?_,
      fun x h1 h2 h0 => ?_, fun x h1 h2 h0 => ?_, fun h => absurd h (by omega), hk, ?_,
      fun h => absurd h (lt_irrefl _), heightWord_self _ _, heightWord_self _ _,
      heightWord_self _ _, heightWord_self _ _, fun r hr => ?_, ?_, by simp [hG0],
      fun h => absurd h (by omega)⟩
    · simp only [hG0, hG, show k ≠ 0 by omega, ite_true, ite_false, hk]
    · have h0' : x % A ≠ 0 := by omega
      simp only [hG0, h0', ite_false]
      exact pm x h1 h2 h0'
    · by_cases hx : x % A = 0
      · simp only [hG0, hx, ite_true]
        exact zm x h1 (by omega) hx
      · simp only [hG0, hx, ite_false]
        exact pm x h1 h2 hx
    · show G (span R - k + 0) = 0
      rw [hspan, show J * A + k - k + 0 = J * A by omega]
      exact hzero J (by omega) le_rfl
    · rw [heightWord_self, if_neg (by omega)]; omega
    · simp only [hG0, hG, show k ≠ 0 by omega, ite_false, hk]
  obtain ⟨χ, h1, h2, h3, -, h5, h6, h7⟩ := hsw.exists_root_outer hR rfl (fun _ _ _ => rfl)
    (fun x h1 h2 => (words_eq_of_ribbon hR hI (k := (x : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)).symm)
  have hDr : IsRowDiagram χ.D := by
    rw [h7]
    refine isRowDiagram_fromBits_zero fun j hj1 hj2 => ?_
    unfold OrdinaryFold.outerWord
    have hjk : j * A + k < span R := by
      rw [hspan]; have : j * A < J * A := Nat.mul_lt_mul_of_pos_right hj2 hA; omega
    have hkk : G (j * A + k) = 0 := by
      rw [pm _ (by omega) hjk (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkA]; omega),
        Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkA]
      exact hk
    exact ⟨by rw [add_zero]; exact hzero j hj1 hj2.le, hkk⟩
  refine ⟨χ, h1, h2, h3, h5, hDr, fun hl => ?_⟩
  obtain ⟨hD, hDc, hEc, hω⟩ := h1
  obtain ⟨t0, ht0⟩ := h2
  rcases hl with hEr | hEcol
  · rw [ht0]; exact isRowDiagram_translate t0 (isRowDiagram_parent ⟨hD, hDc, hEc, hω⟩ hEr hDr)
  exfalso
  -- a column inner: the last window reads a unit bit at `J A`, where `R` has `0`
  have hpA : χ.ω.period = (A : ℤ) := h3
  have hY : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hsp := span_compose hD hω
  change ((span χ.parent : ℕ) : ℤ) = _ at hsp
  have hspR : span χ.parent = span R := by rw [ht0, span_translate]
  have hJ' : (span χ.D : ℤ) = J := by
    rw [hspR, hspan, hpA, h6] at hsp
    push_cast at hsp
    have : (A : ℤ) * span χ.D = A * J := by linarith
    exact mul_left_cancel₀ (by omega) this
  have hlast := wordA_compose_last hω hD (k := (A : ℤ)) (by rw [h6]; push_cast; omega)
    (by rw [hpA, h6]; push_cast; omega)
  rw [hJ', hpA] at hlast
  have hEsp : (span χ.ω.E : ℤ) = A + k := by rw [hω.1.span_eq, hpA, h6]
  have hcol := (words_column hω.1.1 hEcol (k := (A : ℤ)) (by omega) (by omega)).1
  have e : ((J : ℤ) - 1) * A + A = ((J * A : ℕ) : ℤ) := by push_cast; ring
  rw [e, hcol] at hlast
  have hz := hzero J (by omega) le_rfl
  have hlt : ((J * A : ℕ) : ℤ) < span χ.parent := by rw [hspR, hspan]; push_cast; omega
  have h1JA : (1 : ℤ) ≤ ((J * A : ℕ) : ℤ) := by
    have : 1 ≤ J * A := Nat.mul_pos (by omega) hA
    exact_mod_cast this
  rw [ht0, wordA_translate hY t0 h1JA hlt] at hz
  change wordA χ.parent _ = 1 at hlast
  omega

/-- The heights of a ribbon, on its integer words. -/
theorem mixFold_ht_ribbon {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅) {n : ℕ}
    (hn : n < span R) : mixFold_ht (wordA R) (wordB R) n = 1 := by
  induction n with
  | zero => exact mixFold_ht_zero _ _
  | succ n ih =>
    rw [mixFold_ht_succ, ih (by omega)]
    have := words_eq_of_ribbon hR hI (k := ((n + 1 : ℕ) : ℤ)) (by push_cast; omega) (by omega)
    push_cast at this
    rw [this]; ring

/-- **The mixed chart on a selected-grid ribbon.**  With the bit `0` at every multiple of `A`,
`1` at every `j A + k`, and `A`-periodic bits elsewhere, `R` carries a proper legal chart of
period `A` and case (d). -/
theorem ribbon_chart_mix {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {A J k : ℕ} (hJ : 2 ≤ J) (hk1 : 1 ≤ k) (hkA : k < A) (hspan : span R = J * A + k)
    (hper : ∀ x : ℕ, 1 ≤ x → x + A < span R → x % A ≠ 0 → x % A ≠ k →
      wordA R ((x + A : ℕ) : ℤ) = wordA R x)
    (hzero : ∀ j : ℕ, 1 ≤ j → j ≤ J → wordA R ((j * A : ℕ) : ℤ) = 0)
    (hone : ∀ j : ℕ, j < J → wordA R ((j * A + k : ℕ) : ℤ) = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf R ∧ χ.period = (A : ℤ) ∧ χ.ω.case = .d := by
  have hA : 0 < A := by omega
  have h2A : 2 * A ≤ J * A := Nat.mul_le_mul_right A hJ
  have hB : ∀ x : ℤ, 1 ≤ x → x < span R → wordB R x = wordA R x := fun x h1 h2 =>
    (words_eq_of_ribbon hR hI h1 h2).symm
  -- the whole word is `A`-periodic
  have hall : ∀ x : ℕ, 1 ≤ x → x + A < span R → wordA R ((x + A : ℕ) : ℤ) = wordA R x := by
    intro x h1 h2
    have hx := Nat.div_add_mod x A
    set j := x / A
    by_cases h0 : x % A = 0
    · rw [h0, add_zero] at hx
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h | h
        · rw [h, mul_zero] at hx; omega
        · exact h
      have hjJ : j + 1 ≤ J := by
        have : (j + 1) * A < (J + 1) * A := by
          rw [Nat.add_mul, Nat.add_mul, one_mul]; rw [Nat.mul_comm (j : ℕ) A]; omega
        have := Nat.lt_of_mul_lt_mul_right this; omega
      have e1 : x = j * A := by rw [Nat.mul_comm]; exact hx.symm
      have e2 : x + A = (j + 1) * A := by rw [e1]; ring
      rw [e2, e1, hzero (j + 1) (by omega) hjJ, hzero j hj1 (by omega)]
    by_cases hkk : x % A = k
    · rw [hkk] at hx
      have hjJ : j + 1 < J := by
        have : (j + 1) * A < J * A := by
          rw [Nat.add_mul, one_mul, Nat.mul_comm (j : ℕ) A]; omega
        exact Nat.lt_of_mul_lt_mul_right this
      have e1 : x = j * A + k := by rw [Nat.mul_comm]; exact hx.symm
      have e2 : x + A = (j + 1) * A + k := by rw [e1]; ring
      rw [e2, e1, hone (j + 1) hjJ, hone j (by omega)]
    exact hper x h1 h2 h0 hkk
  have hallZ : ∀ x : ℤ, 1 ≤ x → x + A < span R → wordA R (x + A) = wordA R x := by
    intro x h1 h2
    obtain ⟨xn, rfl⟩ : ∃ xn : ℕ, x = xn := ⟨x.toNat, by omega⟩
    have := hall xn (by exact_mod_cast h1) (by exact_mod_cast h2)
    push_cast at this; exact this
  have hkN : k < span R := by omega
  have hAN : A + k < span R := by omega
  have hmf : MixFoldFold (wordA R) (wordB R) (span R) A J k 0 k := by
    refine ⟨hspan, by omega, hkA, hJ, le_rfl, by exact_mod_cast hk1, le_rfl, ?_, ?_,
      fun h => absurd h (by norm_num), ?_, ?_, fun h => absurd h (lt_irrefl _), ?_, ?_,
      mixFold_ht_ribbon hR hI hkN, mixFold_ht_ribbon hR hI (by omega),
      mixFold_ht_ribbon hR hI (by omega), ?_, fun h => absurd h (by norm_num),
      fun h => absurd h (lt_irrefl _)⟩
    · intro x hx _
      rw [Finset.mem_Icc] at hx
      have hx2 : x + A < span R := by
        have := hx.2; push_cast [show 1 ≤ span R by omega] at this; omega
      rw [hB x hx.1 (by omega), hB (x + A) (by omega) hx2, hallZ x hx.1 hx2]
    · intro x h1 h2 h3 h4
      obtain ⟨xn, rfl⟩ : ∃ xn : ℕ, x = xn := ⟨x.toNat, by omega⟩
      have h2' : xn + A < span R := by
        push_cast [show 1 ≤ span R by omega] at h2; omega
      have := hper xn (by exact_mod_cast h1) h2'
        (fun h => h3 (by exact_mod_cast (congrArg (fun n : ℕ => (n : ℤ)) h)))
        (fun h => h4 (by exact_mod_cast (congrArg (fun n : ℕ => (n : ℤ)) h)))
      push_cast at this; exact this.symm
    · have := hone 0 (by omega); simpa using this
    · have := hzero J (by omega) le_rfl; push_cast at this; rw [add_zero]; exact this
    · rw [hB _ (by exact_mod_cast hk1) (by exact_mod_cast hkN)]
      have := hone 0 (by omega); simpa using this
    · rw [hB _ (by omega) (by exact_mod_cast (show A < span R by omega))]
      have := hzero 1 le_rfl (by omega); simpa using this
    · rw [mixFold_ht_ribbon hR hI (by omega), mixFold_ht_ribbon hR hI hkN]
      have a1 := hzero 1 le_rfl (by omega)
      have a2 := hone 1 (by omega)
      push_cast at a1 a2
      rw [one_mul] at a1 a2
      rw [add_zero, a1, a2]; norm_num
  obtain ⟨χ, h1, h2, h3, h4, -⟩ := hmf.exists_chart hR
  refine ⟨χ, h1, h2, ?_, h4⟩
  have := h1.2.2.2.period_pos
  change χ.ω.period = _
  omega

/-- **The empty chart on a selected-grid ribbon.** -/
theorem ribbon_chart_empty {R : Diagram} (hR : IsConnectedSkew R) (hI : interior R = ∅)
    {B M : ℕ} (hM : 2 ≤ M) (hB : 2 ≤ B) (hspan : span R = M * B)
    (hper : ∀ j : ℕ, 1 ≤ j → j + B < span R → j % B ≠ 0 →
      wordA R ((j + B : ℕ) : ℤ) = wordA R j) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf R ∧ χ.period = (B : ℤ) := by
  set G : ℕ → ℤ := fun x => wordA R x with hG
  set G0 : ℕ → ℤ := fun x => if x = 0 then 0 else G x with hG0
  have hB0 : 0 < B := by omega
  have pm := periodic_mod (G := G) hB0 (L := span R) hper
  have hew : OrdinaryFold.EmptyWords G G G0 G0 (span R) B M := by
    refine ⟨hspan, hM, hB, wordData_ribbon hR, fun x h1 h2 h0 => ?_, fun x h1 h2 h0 => ?_, rfl,
      rfl, heightWord_self _ _, heightWord_self _ _⟩ <;>
    · simp only [hG0, h0, ite_false]; exact pm x h1 h2 h0
  obtain ⟨χ, h1, h2, h3, -⟩ := hew.exists_root hR rfl (fun _ _ _ => rfl)
    (fun x h1 h2 => (words_eq_of_ribbon hR hI (k := (x : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)).symm)
  exact ⟨χ, h1, h2, h3⟩

end SkewRibbonPeriod
