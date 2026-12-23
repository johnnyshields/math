-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreEmpty.lean (dependency closure of the cell admission)
import SkewGluing.OrdinaryFold.Empty
import SkewRibbonPeriod.Core.CoreOuterA
import SkewRibbonPeriod.Core.LastWindow
import SkewClassInflation.InflateChart

/-!
# The core words of an empty composite are in the empty form

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), width zero.

For a legal empty mark of period `p` and an outer `D` of span `M ≥ 2`, the core words of
`D ∘_ω E` are generic off the multiples of `p`, with generic bits the core bits of `E`, and the
singleton diagonals `p - 1` and `N - p`.  Hence the core is an empty composition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold SkewGluing.OrdinaryDrift SkewGluing.MarkedInner
  MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

theorem core_emptyWords (hl : ω.IsLegalEmpty) (hE2 : 2 ≤ ω.E.card) (hD : IsConnectedSkew D)
    (hD2 : 2 ≤ span D) :
    ∃ A0 B0 : ℕ → ℤ, EmptyWords (coreA (ω.compose D)) (coreB (ω.compose D)) A0 B0
      (span (ω.compose D)) ω.period.toNat (span D) := by
  set F := ω.compose D with hF
  have hP : IsConnectedSkew F := hl.1.isConnectedSkew_compose hD
  have hE : IsConnectedSkew ω.E := hl.1.1.1
  have hpc := hl.1.period_toNat_cast
  have hp2 : 2 ≤ ω.period := SkewClassInflation.InflateChart.period_ge_two hl hE2
  have hw := hl.width_zero
  have hpn : 2 ≤ ω.period.toNat := by omega
  have hwz : ω.width = 0 := by have := hw; unfold MarkedInner.widthZ at this; omega
  have hspN : (span F : ℤ) = span D * ω.period := by
    have := hl.span_compose_eq hD
    rw [span_eq_of_isConnectedSkew hD]
    omega
  have hN : span F = span D * ω.period.toNat := by
    have : (span F : ℤ) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
      rw [hspN]; push_cast; rw [hpc]
    exact_mod_cast this
  have hspE : span ω.E = ω.period.toNat := by
    have := hl.1.1.span_eq
    have : (span ω.E : ℤ) = ω.period.toNat := by rw [hpc]; omega
    exact_mod_cast this
  obtain ⟨pA, pB⟩ := hl.periodExcept hD
  have hbd := isBitData_core hP
  have hbdE := isBitData_of_isConnectedSkew hE
  rw [hspE] at hbdE
  have hp0 : 0 < ω.period.toNat := by omega
  have hfirstA : ∀ k : ℕ, 1 ≤ k → k < ω.period.toNat → wordA F (k : ℤ) = wordA ω.E (k : ℤ) :=
    fun k h1 h2 => hl.1.wordA_compose_first hD (k := k) (by exact_mod_cast h1) (by omega)
  have hfirstB : ∀ k : ℕ, 1 ≤ k → k < ω.period.toNat → wordB F (k : ℤ) = wordB ω.E (k : ℤ) :=
    fun k h1 h2 => hl.1.wordB_compose_first hD (k := k) (by exact_mod_cast h1) (by omega)
  have hS0 : ∀ x : ℕ, x % ω.period.toNat ≠ 0 → ((x % ω.period.toNat : ℕ) : ℤ) ∉ ({0} : Finset ℤ) := by
    intro x hx hh
    apply hx
    have := Finset.mem_singleton.1 hh
    exact_mod_cast this
  have hgenA : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ 0 →
      wordA F (x : ℤ) = wordA ω.E ((x % ω.period.toNat : ℕ) : ℤ) := by
    intro x h1 h2 h0
    have := (reduce_period pA hp0 x h1 h2 (hS0 x h0)).1 h0
    rw [this]
    exact hfirstA _ (Nat.one_le_iff_ne_zero.mpr h0) (Nat.mod_lt _ hp0)
  have hgenB : ∀ x : ℕ, 1 ≤ x → x < span F → x % ω.period.toNat ≠ 0 →
      wordB F (x : ℤ) = wordB ω.E ((x % ω.period.toNat : ℕ) : ℤ) := by
    intro x h1 h2 h0
    have := (reduce_period pB hp0 x h1 h2 (hS0 x h0)).1 h0
    rw [this]
    exact hfirstB _ (Nat.one_le_iff_ne_zero.mpr h0) (Nat.mod_lt _ hp0)
  let A0 : ℕ → ℤ := fun j => if j = 0 then 0 else coreA ω.E j
  let B0 : ℕ → ℤ := fun j => if j = 0 then 0 else coreB ω.E j
  have hHcore : ∀ n : ℕ, heightWord (coreA F) (coreB F) n =
      heightWord (ordFold_wA F) (ordFold_wB F) n := fun n => heightWord_core F n
  have hHE : heightWord (fun k : ℕ => wordA ω.E (k : ℤ)) (fun k : ℕ => wordB ω.E (k : ℤ))
      (ω.period.toNat - 1) = 1 := by
    have := hbdE.2.2.2
    exact this
  refine ⟨A0, B0, ?_⟩
  refine
    { N_eq := hN
      M_ge := hD2
      g_ge := hpn
      words := ⟨hbd.2.1, hbd.2.2.1, hbd.2.2.2⟩
      genA := ?_
      genB := ?_
      delta := ?_
      rho := by simp [A0, B0]
      pinch_g := ?_
      pinch_Ng := ?_ }
  · intro x h1 h2 h0
    show max (wordA F (x : ℤ) - wordB F (x : ℤ)) 0 = A0 (x % ω.period.toNat)
    simp only [A0, h0, if_false]
    rw [hgenA x h1 h2 h0, hgenB x h1 h2 h0]
    rfl
  · intro x h1 h2 h0
    show max (wordB F (x : ℤ) - wordA F (x : ℤ)) 0 = B0 (x % ω.period.toNat)
    simp only [B0, h0, if_false]
    rw [hgenA x h1 h2 h0, hgenB x h1 h2 h0]
    rfl
  · have hpm : ω.period.toNat = (ω.period.toNat - 1) + 1 := by omega
    have key : ∑ j ∈ Finset.range ω.period.toNat, (A0 j - B0 j) = 0 := by
      rw [hpm, Finset.sum_range_succ']
      have hh := hHE
      unfold heightWord at hh
      have e : ∀ m ∈ Finset.range (ω.period.toNat - 1), A0 (m + 1) - B0 (m + 1) =
          wordA ω.E ((m + 1 : ℕ) : ℤ) - wordB ω.E ((m + 1 : ℕ) : ℤ) := by
        intro m _
        simp only [A0, B0, Nat.succ_ne_zero, if_false]
        show max (wordA ω.E _ - wordB ω.E _) 0 - max (wordB ω.E _ - wordA ω.E _) 0 = _
        omega
      rw [Finset.sum_congr rfl e]
      simp only [A0, B0, if_true]
      simp only at hh
      omega
    rw [Finset.sum_sub_distrib] at key
    linarith
  · rw [hHcore]
    have hc : heightWord (ordFold_wA F) (ordFold_wB F) (ω.period.toNat - 1) =
        heightWord (fun k : ℕ => wordA ω.E (k : ℤ)) (fun k : ℕ => wordB ω.E (k : ℤ))
          (ω.period.toNat - 1) := by
      unfold heightWord
      have hcg : ∀ m ∈ Finset.range (ω.period.toNat - 1),
          (ordFold_wA F (m + 1) - ordFold_wB F (m + 1)) =
          (wordA ω.E ((m + 1 : ℕ) : ℤ) - wordB ω.E ((m + 1 : ℕ) : ℤ)) := by
        intro m hm
        have hm' := Finset.mem_range.1 hm
        simp only [ordFold_wA, ordFold_wB]
        rw [hfirstA (m + 1) (by omega) (by omega), hfirstB (m + 1) (by omega) (by omega)]
      rw [Finset.sum_congr rfl hcg]
    rw [hc]; exact hHE
  · -- the last window
    rw [hHcore]
    have hM1 : 1 ≤ span D := by omega
    have hsmin := hl.1.minContent_compose hD
    have hDsp := span_eq_of_isConnectedSkew hD
    have hlast := diag_compose_last hl.1 hD (j := 0)
      (by have h4 : (ω.width : ℤ) = 0 := by exact_mod_cast hwz
          omega)
      (by have h4 : (ω.width : ℤ) = 0 := by exact_mod_cast hwz
          omega)
    have hEe := (D_ends hE).1
    have hspFp : 0 < span F := by rw [hN]; exact Nat.mul_pos (by omega) hp0
    have hlt : span F - ω.period.toNat < span F := by omega
    have hh := ordFold_heightWord_wA_wB hP (span F - ω.period.toNat) hlt
    rw [hh]
    unfold height
    have hc : minContent F + ((span F - ω.period.toNat : ℕ) : ℤ) =
        minContent ω.E + maxContent D * ω.period + 0 := by
      have e1 : ((span F - ω.period.toNat : ℕ) : ℤ) = (span D - 1 : ℤ) * ω.period := by
        have : ω.period.toNat ≤ span F := by
          rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega)
        push_cast [Nat.cast_sub this]
        rw [hspN, hpc]; ring
      rw [e1, hsmin]; nlinarith
    rw [hc, hlast.1, hlast.2]
    have hE0 : diagLo ω.E (minContent ω.E + 0) = diagHi ω.E (minContent ω.E + 0) := by
      simpa using hEe
    omega

end SkewRibbonPeriod
