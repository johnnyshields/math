/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bCounts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bSingleOcc
import SkewRestorationClock.Compensation.Comp2B20Inputs

/-!
# The counts of starts at the heads of the `N = 20` mate with a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), «The end inclusions for ribbon outers» (`lem:unique-end`).

The head of `b20Mate` at the first internal window `3` (columns `{0, 1}`, rows `{0, 2}`) and the
initial head (column `{1}`, row `{2}`) each open exactly one positive block, at the local position
`1`, with the color of `h_1`; the terminal head (column `{0}`, row `{0}`) has no positive block.
`b20_counts` is the resulting count data of `firstHeadBetween_single_occ`: the owning color
`E₀ = h_1`, `hPc`, `hdrop` (`0 + 1 = 1`), `hoth` (`0 = 0`), `hTc`, `hzero0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

private theorem b20c_mem_col (x : Fin (Prof.span b20Mate + 1)) :
    x ∈ b20C' ↔ (x : ℕ) ∈ profCols b20Mate := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

private theorem b20c_mem_row (x : Fin (Prof.span b20Mate + 1)) :
    x ∈ b20I' ↔ (x : ℕ) ∈ profRows b20Mate := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

section Heads

variable {e : b20C' ≃ b20I'}
  (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
    (d : Fin (Prof.span b20Mate + 1)) →
    ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
  (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
    ((e c : Fin (Prof.span b20Mate + 1)) : ℕ))

theorem b20HP_start {s : Lambda} (hs : Irreducible s) (x : ℕ) :
    (b20HP he hweak).start s x = 1 ↔ x = 1 ∧ Associated s (hh 1) := by
  refine start_window_three (b20HP he hweak) (fun j => ?_) (fun j => ?_) hs x
  · show j ∈ Finset.univ.filter (fun j => winEmb 3 2 b20F_hws j ∈ b20C') ↔ _
    rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ _), true_and, b20c_mem_col]
    exact b20Mate_startHyps.c3 j j.2
  · show j ∈ Finset.univ.filter (fun j => winEmb 3 2 b20F_hws j ∈ b20I') ↔ _
    rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ _), true_and, b20c_mem_row]
    exact b20Mate_startHyps.r3 j j.2

theorem b20H0P_start {s : Lambda} (hs : Irreducible s) (x : ℕ) :
    (b20H0P he hweak).start s x = 1 ↔ x = 1 ∧ Associated s (hh 1) := by
  refine start_window_zero (b20H0P he hweak) (fun j => ?_) (fun j => ?_) hs x
  · show j ∈ Finset.univ.filter (fun j => winEmb 0 2 b20F_hw0 j ∈ b20C') ↔ _
    rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ _), true_and, b20c_mem_col]
    exact b20Mate_startHyps.c0 j j.2
  · show j ∈ Finset.univ.filter (fun j => winEmb 0 2 b20F_hw0 j ∈ b20I') ↔ _
    rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ _), true_and, b20c_mem_row]
    exact b20Mate_startHyps.r0 j j.2

/-- **The terminal head has no positive block**: no color starts in it. -/
theorem b20HT_start (s : Lambda) (x : ℕ) : (b20HT he hweak).start s x = 0 := by
  rcases headBoard_start_cases (b20HT he hweak) s x with h0 | h1
  · exact h0
  · exfalso
    obtain ⟨k, P, -, -⟩ := (headBoard_start_eq_one_iff (b20HT he hweak) s x).mp h1
    have hC : ∀ c : (b20HT he hweak).C, ((c : Fin 3) : ℕ) = 0 := by
      intro c
      have hc := c.2
      change (c : Fin 3) ∈ Finset.univ.filter (fun j => winEmb 18 2 b20F_hws18 j ∈ b20C') at hc
      rw [Finset.mem_filter, b20c_mem_col] at hc
      have hv := c.1.2
      have : 18 + ((c : Fin 3) : ℕ) ∈ profCols b20Mate := hc.2
      rw [b20Mate_cols] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    have hI : ∀ i : (b20HT he hweak).I, ((i : Fin 3) : ℕ) = 0 := by
      intro i
      have hc := i.2
      change (i : Fin 3) ∈ Finset.univ.filter (fun j => winEmb 18 2 b20F_hws18 j ∈ b20I') at hc
      rw [Finset.mem_filter, b20c_mem_row] at hc
      have hv := i.1.2
      have : 18 + ((i : Fin 3) : ℕ) ∈ profRows b20Mate := hc.2
      rw [b20Mate_rows] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    have hpos := P.hpos
    have h1 := hC (P.φ 0).1
    have h2 := hI ((b20HT he hweak).e (P.φ 0).1)
    change ((((P.φ 0).1 : (b20HT he hweak).C) : Fin 3) : ℕ) <
      ((((b20HT he hweak).e (P.φ 0).1 : (b20HT he hweak).I) : Fin 3) : ℕ) at hpos
    omega

theorem hh_one_eq : hh 1 = MvPolynomial.X (1 : ℕ+) := by
  simp [hh, hPos]

/-- **The count data at the heads of `b20Mate`.**  The owning color is `h_1`. -/
theorem b20_counts :
    ∃ E₀ : PoleExp, (E₀.b : ℕ) = 1 ∧ (b20HP he hweak).start E₀.s 1 = 1 ∧
      ∑ x ∈ range (2 + 1), (b20HT he hweak).start E₀.s x + 1 =
        ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E₀.s x ∧
      (∀ E : PoleExp, (E.b : ℕ) = 1 → ¬ Associated E.s E₀.s →
        ∑ x ∈ range (2 + 1), (b20HT he hweak).start E.s x =
          ∑ x ∈ range (2 + 1), (b20H0P he hweak).start E.s x) ∧
      (∀ E : PoleExp, (E.b : ℕ) = 1 → (b20HT he hweak).start E.s 1 = 0) ∧
      (∀ E : PoleExp, (E.b : ℕ) = 1 →
        (b20HP he hweak).start E.s 0 = (b20H0P he hweak).start E.s 0) := by
  have hE₀s : (poleExp 1 0).s = hh 1 := by
    rw [poleExp_s, hh_one_eq]; simp
  have hE₀assoc : Associated (poleExp 1 0).s (hh 1) := by rw [hE₀s]
  refine ⟨poleExp 1 0, rfl, ?_, ?_, ?_, fun E _ => b20HT_start he hweak E.s 1, ?_⟩
  · exact (b20HP_start he hweak (poleExp 1 0).hirr 1).mpr ⟨rfl, hE₀assoc⟩
  · have h1 : (b20H0P he hweak).start (poleExp 1 0).s 1 = 1 :=
      (b20H0P_start he hweak (poleExp 1 0).hirr 1).mpr ⟨rfl, hE₀assoc⟩
    have h0 : (b20H0P he hweak).start (poleExp 1 0).s 0 = 0 := by
      rcases headBoard_start_cases (b20H0P he hweak) (poleExp 1 0).s 0 with h | h
      · exact h
      · exact absurd ((b20H0P_start he hweak (poleExp 1 0).hirr 0).mp h).1 (by norm_num)
    have h2 : (b20H0P he hweak).start (poleExp 1 0).s 2 = 0 := by
      rcases headBoard_start_cases (b20H0P he hweak) (poleExp 1 0).s 2 with h | h
      · exact h
      · exact absurd ((b20H0P_start he hweak (poleExp 1 0).hirr 2).mp h).1 (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, b20HT_start he hweak, h0, h1, h2]
    ring
  · intro E _ hA
    have hz : ∀ x, (b20H0P he hweak).start E.s x = 0 := by
      intro x
      rcases headBoard_start_cases (b20H0P he hweak) E.s x with h | h
      · exact h
      · exact absurd (((b20H0P_start he hweak E.hirr x).mp h).2.trans hE₀assoc.symm) hA
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, b20HT_start he hweak, hz]
  · intro E _
    have hP : (b20HP he hweak).start E.s 0 = 0 := by
      rcases headBoard_start_cases (b20HP he hweak) E.s 0 with h | h
      · exact h
      · exact absurd ((b20HP_start he hweak E.hirr 0).mp h).1 (by norm_num)
    have hQ : (b20H0P he hweak).start E.s 0 = 0 := by
      rcases headBoard_start_cases (b20H0P he hweak) E.s 0 with h | h
      · exact h
      · exact absurd ((b20H0P_start he hweak E.hirr 0).mp h).1 (by norm_num)
    rw [hP, hQ]

end Heads

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) b20L' jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate) (antiT b20L') jtSeries)

/-- **The first internal head of `b20Mate` lies between its caps**, with the counts of starts proved
at the actual heads (`b20_counts`) and `eq:free-first` from `b20_hfree`; the arguments are the output of
`lem:enter` and the first-row signature identities. -/
theorem b20Mate_firstHeadBetween_counts
    {e : b20C' ≃ b20I'}
    (he : ∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweak : ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ))
    {eM : b20I'.map Fin.revPerm.toEmbedding ≃ b20C'.map Fin.revPerm.toEmbedding}
    (heM : ∀ c d : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
      ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span b20Mate + 1)) : ℕ))
    (hweakM : ∀ c : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ))
    (Y Yt : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hAp : ∀ j, PB 0 0 (2 + 1) 0 j = 0) (hAm : ∀ j, PM 0 0 (2 + 1) 0 j = 0)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) + (1 : LambdaField) • Y)
    (hm : PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
        (-1 : LambdaField) • Y)
    (hT : PB 18 18 (2 + 1) = PB 0 0 (2 + 1) +
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 18 18 (2 + 1) 0) + Yt)
    (hYtup : ∀ x y : Fin (2 + 1), (x : ℕ) + 1 < (y : ℕ) → Yt x y = 0)
    (hcorner : PB 3 3 (2 + 1) 0 (Fin.last 2) = PB 18 18 (2 + 1) 0 (Fin.last 2))
    (hpolar : ∀ u' x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat 2 u' * Y * mulMat 2 x * Y) =
        Matrix.trace ((mulMat 2 x * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) u') +
            mulMat 2 u' * mulMat 2 (act (PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) x)) * Y) -
          fapp (PB 3 3 (2 + 1) 0 - PM 3 3 (2 + 1) 0) (x * act Y u'))
    (hcomm : ∀ u' x : LambdaField⟦X⟧,
      ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y x) -
          mulMat 2 (act Y x) * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 u' =
        ((PB 3 3 (2 + 1) - PM 3 3 (2 + 1)) * mulMat 2 (act Y u') -
          mulMat 2 (act Y u') * (PB 3 3 (2 + 1) - PM 3 3 (2 + 1))) *ᵥ coeffVec 2 x)
    (hrowP : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HP he hweak).L 0 y = 0)
    (hrowM : ∀ y : Fin (2 + 1), 1 < (y : ℕ) → (b20HM heM hweakM).L 0 y = 0)
    (hrd : PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1)
    (hpivc : ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
      -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩))
    (hy1 : (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0) :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws  := by
  obtain ⟨E₀, hE₀, hPc, hdrop, hoth, hTc, hzero0⟩ := b20_counts he hweak
  exact b20Mate_firstHeadBetween_occ he hweak heM hweakM Y Yt hAp hAm hY0 hp hm hT hYtup hcorner
    hpolar hcomm hrowP hrowM hrd hpiv0 hpivc hy1 E₀ hE₀ hPc hdrop hoth hTc hzero0

end SkewRestorationClock.Cell
